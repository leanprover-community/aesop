/-
Copyright (c) 2024 Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Généreux, Jannis Limperg
-/
module

public import Aesop.Forward.Match
public import Aesop.EMap

public section

open Lean Lean.Meta


set_option linter.missingDocs true

namespace Aesop

private def ppMap [ForIn Id ρ (α × β)] [ToMessageData α]
    [ToMessageData β] (indent : Bool) (m : ρ) : MessageData :=
  m!"\n".joinSep <| Id.run do
    let mut entries := #[]
    for (a, b) in m do
      entries := entries.push <|
        if indent then
          m!"{a} =>{indentD $ toMessageData b}"
        else
          m!"{a} => {b}"
    return entries.toList

private def ppPHashSet [BEq α] [Hashable α] [ToMessageData α] (s : PHashSet α) :
    MessageData :=
  toMessageData s.toList

/-- A hypothesis that has not yet been matched against a premise, or a rule
pattern substitution. -/
inductive RawHyp where
  /-- The hypothesis. -/
  | fvarId (fvarId : FVarId)
  /-- The rule pattern substitution. -/
  | patSubst (subst : Substitution)
  deriving Inhabited, BEq, Hashable

instance : ToMessageData RawHyp where
  toMessageData
    | .fvarId fvarId => m!"{Expr.fvar fvarId}"
    | .patSubst s => m!"{s}"

/-- A hypothesis that was matched against a premise, or a rule pattern
substitution. -/
structure Hyp where
  /-- The hypothesis, or `none` if this is a rule pattern substitution. -/
  fvarId? : Option FVarId
  /-- The substitution that results from matching the hypothesis against a
  premise or that was derived from the pattern. -/
  subst : Substitution
  deriving Inhabited

namespace Hyp

instance : BEq Hyp where
  beq h₁ h₂ :=
    match h₁.fvarId?, h₂.fvarId? with
    | some h₁, some h₂ => h₁ == h₂
    | none, none => h₁.subst == h₂.subst
    | _, _ => false

instance : Hashable Hyp where
  hash h :=
    match h.fvarId? with
    | some h => hash h
    | none => hash h.subst

/-- Returns `true` if `h` is the hyp `fvarId` or is a pattern substitution
containing `fvarId`. -/
def containsHyp (fvarId : FVarId) (h : Hyp) : Bool :=
  h.fvarId? == some fvarId || h.subst.containsHyp fvarId

/-- Does this `Hyp` represent a pattern substitution? -/
def isPatSubst (h : Hyp) : Bool :=
  h.fvarId?.isSome

end Hyp

set_option linter.missingDocs false in
/-- Partial matches associated with a particular slot instantiation. An entry
`s ↦ e ↦ (ms, hs)` indicates that for the instantiation `e` of slot `s`, we have
partial matches `ms` and hypotheses `hs`. -/
structure InstMap where
  map : PHashMap SlotIndex (EMap (PHashSet Match × PHashSet Hyp))
  deriving Inhabited

namespace InstMap

instance : EmptyCollection InstMap := ⟨⟨.empty⟩⟩

instance : ToMessageData InstMap where
  toMessageData m := private
    ppMap (indent := true) $
      m.map.map λ instMap =>
        ppMap (indent := false) $
          instMap.map λ _ (ms, hs) =>
            let hs : Array MessageData :=
              hs.fold (init := #[]) λ hs (h : Hyp) =>
                match h.fvarId? with
                | none => hs.push m!"{h.subst}"
                | some fvarId => hs.push m!"{Expr.fvar fvarId}"
            m!"{(ppPHashSet ms, hs)}"

/-- Returns the set of matches and hypotheses associated with a slot `slot`
with instantiation `inst`. -/
@[inline]
def find? (imap : InstMap) (slot : SlotIndex) (inst : Expr) :
    MetaM (Option (PHashSet Match × PHashSet Hyp)) :=
  imap.map.find? slot |>.bindM λ slotMap => slotMap.find? inst

/-- Returns the set of matches and hypotheses associated with a slot `slot`
with instantiation `inst`, or `(∅, ∅)` if `slot` and `inst` do not have any
associated matches. -/
@[inline]
def findD (imap : InstMap) (slot : SlotIndex) (inst : Expr) :
    MetaM (PHashSet Match × PHashSet Hyp) :=
  return (← imap.find? slot inst).getD (∅, ∅)

/-- Applies a transformation to the data associated with `slot` and `inst`.
If there is no such data, the transformation is applied to `(∅, ∅)`. Returns the
new instantiation map and the result of `f`. -/
def modify (imap : InstMap) (slot : SlotIndex) (inst : Expr)
    (f : PHashSet Match → PHashSet Hyp → PHashSet Match × PHashSet Hyp × α) :
    MetaM (InstMap × α) := do
  if let some map := imap.map.find? slot then
    let (map, a?) ← map.alter inst fun (ms, hs) =>
      let (ms, hs, a) := f ms hs
      if ms.isEmpty && hs.isEmpty then
        (none, a)
      else
        ((ms, hs), a)
    match a? with
    | some a => return (⟨imap.map.insert slot map⟩, a)
    | none =>
      let (ms, hs, a) := f ∅ ∅
      if ms.isEmpty && hs.isEmpty then
        return (imap, a)
      let map ← map.insertNew inst (ms, hs)
      return (⟨imap.map.insert slot map⟩, a)
  else
    let (ms, hs, a) := f ∅ ∅
    if ms.isEmpty && hs.isEmpty then
      return (imap, a)
    let map ← EMap.singleton inst (ms, hs)
    return (⟨imap.map.insert slot map⟩, a)

/-- Inserts a hyp associated with slot `slot` and instantiation `inst`.
The hyp must be a valid assignment for the slot's premise. Returns `true` if
the hyp was not previously associated with `slot` and `inst`. -/
def insertHyp (imap : InstMap) (slot : SlotIndex) (inst : Expr) (hyp : Hyp) :
    MetaM (InstMap × Bool) :=
  imap.modify slot inst λ ms hs =>
    if hs.contains hyp then
      (ms, hs, false)
    else
      (ms, hs.insert hyp, true)

/-- Inserts a match associated with slot `slot` and instantiation `inst`.
The match's level must be `slot`. Returns `true` if the match was not previously
associated with `slot` and `inst`. -/
def insertMatchCore (imap : InstMap) (slot : SlotIndex) (inst : Expr)
    (m : Match) : MetaM (InstMap × Bool) :=
  imap.modify slot inst λ ms hs =>
    if ms.contains m then
      (ms, hs, false)
    else
      (ms.insert m, hs, true)

/-- Inserts a match. The match `m` is associated with the slot given by its
level (i.e., the maximal slot for which `m` contains a hypothesis) and the
instantiation of `var` given by the map's substitution. Returns `true` if the
match was not previously associated with this slot and instantiation. -/
def insertMatch (imap : InstMap) (var : PremiseIndex) (m : Match) :
    BaseM (InstMap × Bool) := do
  let some inst := m.subst.find? var
    | panic! s!"variable {var} is not assigned in substitution"
  imap.insertMatchCore m.level inst m

/-- Modify the maps for slot `slot` and all later slots. -/
def modifyMapsForSlotsFrom (imap : InstMap) (slot : SlotIndex)
    (f : PHashSet Match → PHashSet Hyp → (PHashSet Match × PHashSet Hyp)) :
    InstMap := Id.run do
  let mut imaps := imap.map
  -- TODO Could remove this fold by passing the number of slots to this function.
  let nextSlots : Array SlotIndex :=
    imap.map.foldl (init := #[]) λ acc slot' _ =>
      if slot ≤ slot' then acc.push slot' else acc
  for i in nextSlots do
    let maps := imap.map.find! i |>.map λ _ (ms, hs) => f ms hs
    imaps := imaps.insert i maps
  return { map := imaps }

/-- Remove `hyp` from `slot` and all later slots. For each mapping
`s ↦ e ↦ (ms, hs)` in `imap`, if `s ≥ slot`, then `hyp` is removed from `hs` and
any matches containing `hyp` are removed from `ms`. -/
def eraseHyp (imap : InstMap) (hyp : FVarId) (slot : SlotIndex) :
    InstMap :=
  imap.modifyMapsForSlotsFrom slot λ ms hs =>
    let ms := PersistentHashSet.filter (! ·.containsHyp hyp) ms
    let hs := hs.erase { fvarId? := hyp, subst := default }
    (ms, hs)

/-- Remove the pattern substitution `subst` from `slot` and all later slots.
For each mapping `s ↦ e ↦ (ms, hs)` in `imap`, if `s ≥ slot`, then `subst` is
removed from `hs` and any matches containing `subst` are removed from `ms`. -/
def erasePatSubst (imap : InstMap) (subst : Substitution) (slot : SlotIndex) :
    InstMap :=
  imap.modifyMapsForSlotsFrom slot λ ms hs =>
    let ms := PersistentHashSet.filter (! ·.containsPatSubst subst) ms
    let hs := hs.erase { fvarId? := none, subst }
    (ms, hs)

private def pHashSetSize [BEq α] [Hashable α] (s : PHashSet α) : Nat :=
  s.fold (init := 0) fun n _  => n + 1

/-- Extract stats from an `InstMap`. -/
def stats (imap : InstMap) : Array ForwardInstantiationStats := Id.run do
  let mut stats := #[]
  for (_, m) in imap.map do
    for (_, (ms, hs)) in m do
      stats := stats.push { «matches» := pHashSetSize ms, hyps := pHashSetSize hs }
  return stats

end InstMap

set_option linter.missingDocs false in
/-- Map from variables to the matches and hypotheses of slots whose types
contain the variables. -/
structure VariableMap where
  map : PHashMap PremiseIndex InstMap
  deriving Inhabited

namespace VariableMap

instance : EmptyCollection VariableMap :=
  ⟨⟨.empty⟩⟩

instance : ToMessageData VariableMap where
  toMessageData m := private ppMap (indent := true) m.map

/-- Get the `InstMap` associated with a variable. -/
def find? (vmap : VariableMap) (var : PremiseIndex) : Option InstMap :=
  vmap.map.find? var

/-- Get the `InstMap` associated with a variable, or an empty `InstMap`. -/
def find (vmap : VariableMap) (var : PremiseIndex) : InstMap :=
  vmap.find? var |>.getD ∅

/-- Modify the `InstMap` associated to variable `var`. If no such `InstMap`
exists, the function `f` is applied to the empty `InstMap` and the result is
associated with `var`. Returns the new variable map and the result of `f`. -/
def modifyM [Monad m] (vmap : VariableMap) (var : PremiseIndex)
    (f : InstMap → m (InstMap × α)) : m (VariableMap × α) := do
  match vmap.map.find? var with
  | none =>
    let (m, a) ← f ∅
    return (⟨vmap.map.insert var m⟩, a)
  | some m =>
    let (m, a) ← f m
    return (⟨vmap.map.insert var m⟩, a)

@[inherit_doc modifyM]
def modify (vmap : VariableMap) (var : PremiseIndex) (f : InstMap → InstMap × α) :
    VariableMap × α :=
  modifyM (m := Id) vmap var f

/-- Add a hypothesis `hyp`. Precondition: `hyp` matches the premise of slot
`slot` with substitution `hyp.subst` (and hence `hyp.subst` contains a mapping
for each variable in `slot.common`). Returns `true` if the variable map
changed. -/
def addHyp (vmap : VariableMap) (slot : Slot) (hyp : Hyp) : BaseM (VariableMap × Bool) :=
  withAesopTraceNode .forwardDebug (fun _ => return m!"VariableMap.addHyp {slot.index}") do
  slot.common.foldM (init := (vmap, false)) λ (vmap, changed) var => do
    if let some inst := hyp.subst.find? var then
      let (vmap, changed') ← vmap.modifyM var (·.insertHyp slot.index inst hyp)
      return (vmap, changed || changed')
    else
      panic! s!"substitution contains no instantiation for variable {var}"

/-- Add a match `m`. Precondition: `nextSlot` is the slot with index
`m.level + 1`. Returns `true` if the variable map changed. -/
def addMatch (vmap : VariableMap) (nextSlot : Slot) (m : Match) :
    BaseM (VariableMap × Bool) :=
  withAesopTraceNode .forwardDebug (fun _ => return m!"VariableMap.addMatch {nextSlot.index.toNat - 1}") do
  nextSlot.common.foldM (init := (vmap, false)) λ (vmap, changed) var => do
    let (vmap, changed') ← vmap.modifyM var (·.insertMatch var m)
    return (vmap, changed || changed')

/-- Remove a hyp from `slot` and all later slots. -/
def eraseHyp (vmap : VariableMap) (hyp : FVarId) (slot : SlotIndex) :
    VariableMap :=
  ⟨vmap.map.map (·.eraseHyp hyp slot)⟩

/-- Remove the pattern substitution `subst` from `slot` and all later slots. -/
def erasePatSubst (vmap : VariableMap) (subst : Substitution) (slot : SlotIndex) :
    VariableMap :=
  ⟨vmap.map.map (·.erasePatSubst subst slot)⟩

/-- Find matches in slot `slot - 1` whose substitutions are compatible with
`subst`. Preconditions: `slot.index` is nonzero, `slot.common` is nonempty and
each variable contained in `slot.common` is also contained in `subst`. -/
def findMatches (vmap : VariableMap) (slot : Slot) (subst : Substitution) :
    BaseM (Std.HashSet Match) := do
  withAesopTraceNode .forwardDebug (fun _ => return m!"VariableMap.findMatches {slot.index}") do
  if slot.index == ⟨0⟩ then
    panic! "slot has index 0"
  let common := slot.common.toArray
  if h : 0 < common.size then
    let firstVar := common[0]
    let mut ms := PersistentHashSet.toHashSet (← prevSlotMatches firstVar)
    for var in common[1:] do
      if ms.isEmpty then
        break
      let ms' ← prevSlotMatches var
      ms := ms.filter (ms'.contains ·)
    return ms
  else
    panic! "no common variables"
where
  prevSlotMatches (var : PremiseIndex) : BaseM (PHashSet Match) := do
    if let some inst := subst.find? var then
      return (← vmap.find var |>.findD (slot.index - 1) inst).1
    else
      panic! s!"substitution contains no instantiation for variable {var}"

/-- Find hyps in `slot` whose substitutions are compatible with `subst`.
Precondition: `slot.common` is nonempty and each variable contained in it is
also contained in `subst`. -/
def findHyps (vmap : VariableMap) (slot : Slot) (subst : Substitution) :
    BaseM (Std.HashSet Hyp) := do
  withAesopTraceNode .forwardDebug (fun _ => return m!"VariableMap.findHyps {slot.index}") do
  let common := slot.common.toArray
  if h : 0 < common.size then
    let mut hyps := PersistentHashSet.toHashSet (← slotHyps common[0])
    for var in common[1:] do
      if hyps.isEmpty then
        break
      let hyps' ← slotHyps var
      hyps := hyps.filter (hyps'.contains ·)
    return hyps
  else
    panic! "no common variables"
where
  slotHyps (var : PremiseIndex) : BaseM (PHashSet Hyp) := do
    if let some inst := subst.find? var then
      return (← vmap.find var |>.findD slot.index inst).2
    else
      panic! s!"substitution contains no instantiation for variable {var}"

/-- Extract stats from a `VariableMap`. -/
def stats (vmap : VariableMap) : Array ForwardInstantiationStats :=
  vmap.map.foldl (init := #[]) fun acc _ imap => acc ++ imap.stats

end VariableMap

/-- Structure representing the state of a slot cluster. Updates are performed
lazily: the `enqueueRawHyp` method enqueues a hyp or patten subst to be added to
the state, and the `update` method must be used to actually make the
corresponding changes and potentially generate new complete matches. -/
structure ClusterState where
  /-- The cluster's slots. -/
  slots : Array Slot
  /-- The premises that appear in the rule's conclusion. These are the same for
  all cluster states of a rule, but are stored here for convenience. -/
  conclusionDeps : Array PremiseIndex
  /-- The variable map for this cluster. -/
  variableMap : VariableMap
  /-- Complete matches for this cluster. -/
  completeMatches : PHashSet Match
  /-- This flag is `true` if all `slotQueues` are potentially nonempty. Before
  that point, we do not add any hyps to the variable maps since the rule cannot
  possibly produce a complete match. -/
  haveHypForEachSlot : Bool
  /-- Hypotheses or pattern substitutions that have been added to the cluster
  state, but have not yet been added to the `variableMap`. -/
  slotQueues : Array (Array RawHyp)
  /-- There is exactly one queue for each slot. -/
  slotQueues_size : slotQueues.size = slots.size

namespace ClusterState

instance : Inhabited ClusterState where
  default := {
    slots := #[]
    conclusionDeps := default
    variableMap := default
    completeMatches := default
    haveHypForEachSlot := default
    slotQueues := #[]
    slotQueues_size := by simp
  }

instance : ToMessageData ClusterState where
  toMessageData cs :=
    m!"variables:{indentD $ toMessageData cs.variableMap}\n\
       slot queues:{indentD <| m!"\n".joinSep <| cs.slotQueues.zipIdx.toList.map fun (q, i) => m!"slot {i}: {q.toList}"}\n\
       complete matches:{indentD $ m!"\n".joinSep (PersistentHashSet.toList cs.completeMatches |>.map toMessageData)}"

/-- Get the slot with the given index. Panic if the index is invalid. -/
@[macro_inline, always_inline, expose]
def slot! (cs : ClusterState) (slot : SlotIndex) : Slot :=
  cs.slots[slot.toNat]!

/-- Get the slot with the given premise index. -/
def findSlot? (cs : ClusterState) (i : PremiseIndex) : Option Slot :=
  cs.slots.find? (·.premiseIndex == i)

/-- Match hypothesis `hyp` against the slot with index `slot` in `cs` (which
must be a valid index). -/
def matchPremise? (premises : Array MVarId) (lmvarIds : Array LMVarId)
    (cs : ClusterState) (slot : SlotIndex) (hyp : FVarId) :
    BaseM (Option Substitution) := do
  let some slot := cs.slots[slot.toNat]?
    | throwError "aesop: internal error: matchPremise?: no slot with index {slot}"
  let premiseIdx := slot.premiseIndex.toNat
  let some slotPremise := premises[premiseIdx]?
    | throwError "aesop: internal error: matchPremise?: slot with premise index {premiseIdx}, but only {premises.size} premises"
  let premiseType ← slotPremise.getType
  let hypType ← hyp.getType
  withAesopTraceNodeBefore .forward (return m!"match against premise {premiseIdx}: {hypType} ≟ {premiseType}") do
  withoutModifyingState do
    let isDefEq ←
      withConstAesopTraceNode .forwardDebug (return m!"defeq check") do
      withReducible do
        isDefEq premiseType hypType
    if isDefEq then
      let mut subst := .empty premises.size lmvarIds.size
      for var in slot.deps do
        subst ← updateSubst premises var subst
      subst := subst.insert slot.premiseIndex (.fvar hyp)
      for h : i in [:lmvarIds.size] do
        if let some l ← getLevelMVarAssignment? lmvarIds[i] then
          subst := subst.insertLevel ⟨i⟩ (← instantiateLevelMVars l)
      aesop_trace[forward] "substitution: {subst}"
      return subst
    else
      return none
where
  updateSubst (premises : Array MVarId) (var : PremiseIndex)
      (subst : Substitution) : BaseM Substitution :=
    withConstAesopTraceNode .forwardDebug (return m!"update var {var}") do
      let some varMVarId := premises[var.toNat]?
        | throwError "aesop: internal error: matchPremise?: dependency with index {var}, but only {premises.size} premises"
      let mvar := .mvar varMVarId
      let assignment ← instantiateMVars mvar
      if assignment == mvar then
        throwError "aesop: internal error: matchPremise?: while matching hyp {hyp.name}: no assignment for variable {var}"
      if ← hasAssignableMVar assignment then
        throwError "aesop: internal error: matchPremise?: assignment has mvar:{indentExpr assignment}"
      return subst.insert var assignment

/-- Context for the `AddM` monad. -/
structure AddM.Context where
  /-- Metavariables for the premises of the rule for which a hyp or match is
  being added. When adding hyps, they are unified with these metavariables. -/
  premiseMVars : Array MVarId
  /-- Metavariables for level parameters appearing in the rule's premises. -/
  premiseLMVars : Array LMVarId

/-- A monad for operations that add hyps or matches to a cluster state. The
monad's state is an array of complete matches discovered while adding
hyps/matches. -/
abbrev AddM := ReaderT AddM.Context $ StateRefT (Array Match) $ BaseM

/-- Run an `AddM` action. -/
def AddM.run (premiseMVars : Array MVarId) (premiseLMVars : Array LMVarId)
    (x : AddM α) : BaseM (α × Array Match) :=
  ReaderT.run x { premiseMVars, premiseLMVars } |>.run #[]

mutual
  /-- Add a match to the cluster state. -/
  partial def addMatch (cs : ClusterState) (m : Match) : AddM ClusterState := do
    let mut cs := cs
    let slotIdx := m.level
    if slotIdx.toNat == cs.slots.size - 1 then
      if cs.completeMatches.contains m then
        aesop_trace[forward] "complete match {m} already present"
        return cs
      else
        cs := { cs with completeMatches := cs.completeMatches.insert m }
        modify (·.push m)
        return cs
    else
      let nextSlot := cs.slot! $ slotIdx + 1
      aesop_trace[forward] "add match {m} for slot {slotIdx}"
      let (vmap, changed) ← cs.variableMap.addMatch nextSlot m  -- This is correct; VariableMap.addMatch needs the next slot.
      if ! changed then
        aesop_trace[forward] "match already present"
        return cs
      cs := { cs with variableMap := vmap }
      cs ← cs.addQueuedRawHyps nextSlot
      for hyp in ← cs.variableMap.findHyps nextSlot m.subst do
        let m := m.addHypOrPatSubst hyp.subst hyp.isPatSubst nextSlot.forwardDeps
        cs ← cs.addMatch m
      return cs

  /-- Add a hypothesis to the cluster state. `hyp.subst` must be the substitution
  that results from applying `h` to `slot`. -/
  partial def addHyp (cs : ClusterState) (slot : Slot) (h : Hyp) :
      AddM ClusterState := do
    withConstAesopTraceNode .forward (return m!"add hyp or pattern inst for slot {slot.index} with substitution {h.subst}") do
    if slot.index.toNat == 0 then
      let m :=
        Match.initial h.subst h.isPatSubst (forwardDeps := slot.forwardDeps)
          (conclusionDeps := cs.conclusionDeps)
      cs.addMatch m
    else
      let (vmap, changed) ← cs.variableMap.addHyp slot h
      if ! changed then
        aesop_trace[forward] "hyp already present"
        return cs
      let mut cs := { cs with variableMap := vmap }
      for pm in ← cs.variableMap.findMatches slot h.subst do
        let m := pm.addHypOrPatSubst h.subst h.isPatSubst slot.forwardDeps
        cs ← cs.addMatch m
      return cs

  /-- Add a hypothesis or pattern substitution to the cluster state. -/
  partial def addRawHyp (h : RawHyp) (slot : Slot) (cs : ClusterState) :
      AddM ClusterState :=
    match h with
    | .fvarId fvarId =>
      withConstAesopTraceNode .forwardDebug (return m!"add hyp {Expr.fvar fvarId} ({fvarId.name}) to slot {slot.index}") do
        let some subst ←
          cs.matchPremise? (← read).premiseMVars (← read).premiseLMVars
            slot.index fvarId
          | return cs
        cs.addHyp slot { fvarId? := fvarId, subst }
    | .patSubst subst =>
      withConstAesopTraceNode .forwardDebug (return m!"add pattern subst {subst} to slot {slot.index}") do
        cs.addHyp slot { fvarId? := none, subst }

  /-- Insert the raw hyps from `slot`'s queue into the variable map. -/
  partial def addQueuedRawHyps (slot : Slot) (cs : ClusterState) :
      AddM ClusterState :=
    withConstAesopTraceNode .forward (return m!"add queued hyps for slot {slot.index}") do
      let cs ← cs.slotQueues[slot.index.toNat]!.foldlM (init := cs) λ cs h =>
        cs.addRawHyp h slot
      return {
        cs with
        slotQueues := cs.slotQueues.set! slot.index.toNat #[]
        slotQueues_size := by simp [cs.slotQueues_size]
      }
end

/-- Add a hypothesis or pattern substitution to the queue for its slot. -/
def enqueueRawHyp (h : RawHyp) (pi : PremiseIndex) (cs : ClusterState) :
    ClusterState := Id.run do
  let some slot := cs.findSlot? pi
    | return cs
  let mut cs := {
    cs with
    slotQueues := cs.slotQueues.modify slot.index.toNat (·.push h)
    slotQueues_size := by simp [cs.slotQueues_size]
  }
  if cs.slotQueues.all (·.size > 0) then
    cs := { cs with haveHypForEachSlot := true }
  return cs

/-- Erase a `RawHyp` from the slot queue of the given slot. -/
def eraseEnqueuedRawHyp (h : RawHyp) (slot : Slot) (cs : ClusterState) :
    ClusterState := {
  cs with
  slotQueues := cs.slotQueues.modify slot.index.toNat λ q => q.erase h
  slotQueues_size := by simp [cs.slotQueues_size]
}

private def filterPHashSet [BEq α] [Hashable α] (p : α → Bool)
    (s : PHashSet α) : PHashSet α :=
  let toDelete := s.fold (init := #[]) λ toDelete a =>
    if p a then toDelete else toDelete.push a
  toDelete.foldl (init := s) λ s a => s.erase a

/-- Erase a hypothesis from the cluster state's variable map. -/
def eraseHyp (h : FVarId) (pi : PremiseIndex) (cs : ClusterState) :
    ClusterState := Id.run do
  let some slot := cs.findSlot? pi
    | return cs
  let mut cs := cs.eraseEnqueuedRawHyp (.fvarId h) slot
  if cs.haveHypForEachSlot then
    cs := {
      cs with
      variableMap := cs.variableMap.eraseHyp h slot.index
      completeMatches := filterPHashSet (! ·.containsHyp h) cs.completeMatches
      -- TODO inefficient: complete matches should only be filtered once
    }
  return cs

/-- Erase a pattern substitution from the cluster state. -/
def erasePatSubst (subst : Substitution) (pi : PremiseIndex) (cs : ClusterState) :
    ClusterState := Id.run do
  let some slot := cs.findSlot? pi
    | return cs
  let mut cs := cs.eraseEnqueuedRawHyp (.patSubst subst) slot
  if cs.haveHypForEachSlot then
    cs := {
      cs with
      variableMap := cs.variableMap.erasePatSubst subst slot.index
      completeMatches := filterPHashSet (! ·.containsPatSubst subst) cs.completeMatches
    }
  return cs

/-- Update a cluster change, adding any enqueued hypotheses. This may result in
new complete matches. -/
def update (cs : ClusterState) : AddM ClusterState := do
  if ! cs.haveHypForEachSlot then
    return cs
  cs.slots.foldlM (init := cs) fun cs slot => cs.addQueuedRawHyps slot

/-- Extract stats from a `ClusterState`. -/
def stats (cs : ClusterState) : ForwardClusterStateStats where
  slots := cs.slots.size
  instantiationStats := cs.variableMap.stats

end ClusterState

/-- The source of a pattern substitution. The same substitution can have
multiple sources. -/
inductive PatSubstSource
  /-- The pattern substitution came from the given hypothesis. -/
  | hyp (fvarId : FVarId)
  /-- The pattern substitution came from the goal's target. -/
  | target
  deriving Inhabited, Hashable, BEq

/-- Forward state for one rule. Updates are lazy: when adding a hyp or pattern
subst to the rule, it is initially only enqueued in the cluster states. The
`update` method must be called to actually make the corresponding changes,
which result in new complete matches for the rule. -/
structure RuleState where
  /-- The rule to which this state belongs. -/
  rule : ForwardRule
  /-- States for each of the rule's slot clusters. -/
  clusterStates : Array ClusterState
  /-- The sources of all pattern substitutions present in the
  `clusterStates`. Invariant: each pattern substitution in the cluster states
  is associated with a nonempty set. -/
  patSubstSources : PHashMap Substitution (PHashSet PatSubstSource)
  deriving Inhabited

instance : ToMessageData RuleState where
  toMessageData rs :=
    flip MessageData.joinSep "\n" $
      rs.clusterStates.toList.mapIdx λ i cs =>
        m!"cluster {i}:{indentD $ toMessageData cs}"

/-- The initial (empty) rule state for a given forward rule. -/
def ForwardRule.initialRuleState (r : ForwardRule) : RuleState :=
  let clusterStates := r.slotClusters.map λ slots => {
    variableMap := ∅
    completeMatches := {}
    conclusionDeps := r.conclusionDeps
    slotQueues := .replicate slots.size #[]
    slotQueues_size := by simp
    haveHypForEachSlot := false
    slots
  }
  { rule := r, clusterStates, patSubstSources := {} }

namespace RuleState

/-- Add a hypothesis or pattern substitution to the rule state. The
hypothesis's type does not necessarily need to match the given premise. If it
does not, this is detected by `update` and the hyp is not added. -/
def enqueueRawHyp (hyp : RawHyp) (pi : PremiseIndex) (rs : RuleState) : RuleState :=
  { rs with clusterStates := rs.clusterStates.map (·.enqueueRawHyp hyp pi) }

/-- Erase a pattern substitution that was obtained from the given source. -/
def erasePatSubst (subst : Substitution) (source : PatSubstSource)
    (rs : RuleState) : RuleState := Id.run do
  let some sources := rs.patSubstSources[subst]
    | panic! s!"unknown pattern substitution {subst.premises} for rule {rs.rule.name}"
  let sources := sources.erase source
  if sources.isEmpty then
    let some (pat, patPremiseIdx) := rs.rule.rulePatternInfo?
      | panic! s!"rule {rs.rule.name} does not have a pattern"
    let some csIdx := rs.clusterStates.findIdx? λ cs =>
      cs.findSlot? patPremiseIdx |>.isSome
      | panic! s!"pattern slot {patPremiseIdx} not found for rule {rs.rule.name}"
    return {
      rs with
      clusterStates := rs.clusterStates.modify csIdx λ cs =>
        cs.erasePatSubst subst patPremiseIdx
      patSubstSources := rs.patSubstSources.erase subst
    }
  else
    return { rs with patSubstSources := rs.patSubstSources.insert subst sources }

/-- Erase a hypothesis from the rule state. -/
def eraseHyp (h : FVarId) (pi : PremiseIndex) (rs : RuleState) : RuleState :=
  let clusterStates := rs.clusterStates.map (·.eraseHyp h pi)
  { rs with clusterStates }

/-- Add any enqueued hyps to the rule state, potentially generating new
complete matches in the process. -/
def update (goal : MVarId) (rs : RuleState) : BaseM (RuleState × Array ForwardRuleMatch) :=
  withAesopTraceNode .forward (fun _ => return m!"update rule state {rs.rule.name}") do
  if ! rs.clusterStates.all (·.haveHypForEachSlot) then
    aesop_trace[forward] "skipping update since some cluster states cannot yet have complete matches"
    return (rs, #[])
  if let .const _ := rs.rule.term then
    if rs.clusterStates.all (·.slotQueues.all Array.isEmpty) then
      return (rs, #[])
  goal.withContext do
  withNewMCtxDepth do
    let some ruleExpr ←
      withConstAesopTraceNode .forwardDebug (return m!"elab rule term") do
        show MetaM _ from observing? $ elabForwardRuleTerm goal rs.rule.term
      | return (rs, #[])
    let lmvars := collectLevelMVars {} ruleExpr |>.result
    if lmvars.size != rs.rule.numLevelParams then
      aesop_trace[forward] "failed to add hyp or pat inst: rule term{indentD $ toMessageData rs.rule.term}\ndoes not have expected number of level mvars {rs.rule.numLevelParams}"
      return (rs, #[])
    let ruleType ← instantiateMVars (← inferType ruleExpr)
    let (premises, _, _) ←
      withConstAesopTraceNode .forwardDebug (return m!"open rule term") do
      withReducible do
        forallMetaTelescope ruleType
    if premises.size != rs.rule.numPremises then
      aesop_trace[forward] "failed to add hyp or pat inst: rule term{indentD $ toMessageData rs.rule.term}\ndoes not have expected number of premises {rs.rule.numPremises}"
      return (rs, #[])
    let premises := premises.map (·.mvarId!)
    let mut rs := rs
    let mut clusterStates := rs.clusterStates
    let mut completeMatches := #[]
    for i in [:clusterStates.size] do
      let cs := clusterStates[i]!
      let (cs, newClusterCompleteMatches) ← withConstAesopTraceNode .forward (return m!"update cluster state {i}") do
        cs.update |>.run premises lmvars
      aesop_trace[forwardDebug] "new cluster complete matches: {newClusterCompleteMatches}"
      clusterStates := clusterStates.set! i cs
      let completeMatches' ←
        withConstAesopTraceNode .forwardDebug (return m!"construct new complete matches") do
          pure <| addCompleteMatches completeMatches clusterStates i newClusterCompleteMatches
      completeMatches := completeMatches ++ completeMatches'
    return ({ rs with clusterStates }, completeMatches)
where
  addCompleteMatches (acc : Array ForwardRuleMatch)
      (clusterStates : Array ClusterState) (clusterIdx : Nat)
      (newClusterCompleteMatches : Array Match) :
      Array ForwardRuleMatch := Id.run do
    if newClusterCompleteMatches.isEmpty || clusterStates.any (·.completeMatches.isEmpty) then
      return #[]
    let rec loop (m : CompleteMatch) (i : Nat) : StateM (Array ForwardRuleMatch) Unit := do
      if h : i < clusterStates.size then
        if i == clusterIdx then
          for cm in newClusterCompleteMatches do
            loop { m with clusterMatches := m.clusterMatches.push cm } (i + 1)
        else
          for cm in clusterStates[i].completeMatches do
            loop { m with clusterMatches := m.clusterMatches.push cm } (i + 1)
      else
        modify fun ms => ms.push <| { rule := rs.rule, «match» := m }
    return loop ∅ 0 |>.run #[] |>.2

/-- Extract stats from a `RuleState`. -/
def stats (rs : RuleState) : ForwardRuleStateStats where
  ruleName := rs.rule.name
  clusterStateStats := rs.clusterStates.map (·.stats)

end RuleState

/-- State representing the non-complete matches of a given set of forward rules
in a given local context. -/
structure ForwardState where
  /-- Map from each rule's name to its `RuleState`-/
  ruleStates : PHashMap RuleName RuleState
  /-- A map from hypotheses to the rules and premises that they matched against
  when they were initially added to the rule state. Invariant: the rule states
  in which a hypothesis `h` appear are exactly those identified by the rule
  names in `hyps[h]`. Furthermore, `h` only appears in slots with premise
  indices greater than or equal to those in `hyps[h]`. -/
  hyps : PHashMap FVarId (PArray (RuleName × PremiseIndex))
  /-- The pattern substitutions present in the rule states. Invariant:
  `patSubsts` maps the source `s` to a rule name `r` and pattern substitution `i`
  iff the rule state of `r` contains `i` with source `s`. -/
  patSubsts : PHashMap PatSubstSource (PArray (RuleName × Substitution))
 deriving Inhabited

namespace ForwardState

instance : EmptyCollection ForwardState where
  emptyCollection := by apply ForwardState.mk <;> exact .empty

instance : ToMessageData ForwardState where
  toMessageData fs :=
    flip MessageData.joinSep "\n" $
      fs.ruleStates.foldl (init := []) λ result r rs =>
        m!"{r}:{indentD $ toMessageData rs}" :: result

private def addForwardRuleMatches (acc : Array ForwardRuleMatch)
    (r : ForwardRule) (completeMatches : Array CompleteMatch) :
    MetaM (Array ForwardRuleMatch) := do
  let ruleMatches :=
    completeMatches.foldl (init := acc) λ ruleMatches «match» =>
      ruleMatches.push { rule := r, «match» }
  aesop_trace[forward] do
    for m in ruleMatches do
      aesop_trace![forward] "new complete match for {m.rule.name}:{indentD $ toMessageData m}"
  return ruleMatches

/-- Add a hypothesis to the forward state. If `fs` represents a local context
`lctx`, then `fs.addHyp h ms` represents `lctx` with `h` added. `ms` must
overapproximate the rules for which `h` may unify with a maximal premise. -/
def enqueueHyp (h : FVarId) (ms : Array (ForwardRule × PremiseIndex))
    (fs : ForwardState) : ForwardState :=
  ms.foldl (init := fs) λ fs (r, i) =>
    let rs := fs.ruleStates.find? r.name |>.getD r.initialRuleState
    let rs := rs.enqueueRawHyp (.fvarId h) i
    let ruleStates := fs.ruleStates.insert r.name rs
    let hyps := fs.hyps.insert h <|
      ms.map (λ (r, i) => (r.name, i)) |>.toPArray'
    { fs with ruleStates, hyps }

/-- Add a pattern substitution to the forward state. -/
def enqueuePatSubst (r : ForwardRule) (patSubst : Substitution)
    (source : PatSubstSource) (fs : ForwardState) : ForwardState := Id.run do
  let rs := fs.ruleStates.find? r.name |>.getD r.initialRuleState
  let some (_, patSlotPremiseIdx) := r.rulePatternInfo?
    | panic! s!"rule {r.name} does not have a rule pattern"
  let patSubstSources :=
      let patSubstSourcesVal :=
        rs.patSubstSources[patSubst].getD {} |>.insert source
      rs.patSubstSources.insert patSubst patSubstSourcesVal
  let rs := {
    rs.enqueueRawHyp (.patSubst patSubst) patSlotPremiseIdx with
    patSubstSources
  }
  let patSubstsVal := fs.patSubsts[source].getD {} |>.push (r.name, patSubst)
  { fs with
    ruleStates := fs.ruleStates.insert r.name rs
    patSubsts := fs.patSubsts.insert source patSubstsVal }

/-- Add multiple pattern substitutions to the forward state. -/
def enqueuePatSubsts (source : PatSubstSource)
    (patSubsts : Array (ForwardRule × Substitution))
    (fs : ForwardState) : ForwardState :=
  patSubsts.foldl (init := fs) λ fs (r, patSubst) =>
    fs.enqueuePatSubst r patSubst source

/-- Add a hypothesis and to the forward state, along with any rule pattern
substitutions obtained from it. -/
def enqueueHypWithPatSubsts (h : FVarId)
    (ms : Array (ForwardRule × PremiseIndex))
    (patSubsts : Array (ForwardRule × Substitution)) (fs : ForwardState) :
    ForwardState :=
  let fs := fs.enqueueHyp h ms
  fs.enqueuePatSubsts (.hyp h) patSubsts

/-- Erase pattern substitutions with the given source. -/
def erasePatSubsts (source : PatSubstSource) (fs : ForwardState) :
    ForwardState := Id.run do
  let mut ruleStates := fs.ruleStates
  for (r, inst) in fs.patSubsts[source].getD {} do
    let some rs := ruleStates.find? r
      | panic! s!"patSubsts entry for rule {r}, but no rule state"
    let rs := rs.erasePatSubst inst source
    ruleStates := ruleStates.insert r rs
  return { fs with patSubsts := fs.patSubsts.erase source, ruleStates }

/-- Remove a hypothesis from the forward state. If `fs` represents a local
context `lctx`, then `fs.eraseHyp h` represents `lctx` with `h` removed. -/
def eraseHyp (h : FVarId) (fs : ForwardState) : ForwardState := Id.run do
  let mut ruleStates := fs.ruleStates
  for (r, i) in fs.hyps[h].getD {} do
    let some rs := ruleStates.find? r
      | panic! s!"hyps entry for rule {r}, but no rule state"
    let rs := rs.eraseHyp h i
    ruleStates := ruleStates.insert r rs
  let fs := { fs with hyps := fs.hyps.erase h, ruleStates }
  fs.erasePatSubsts (.hyp h)

/-- Erase all pattern substitutions whose source is the target. -/
def eraseTargetPatSubsts (fs : ForwardState) : ForwardState :=
  fs.erasePatSubsts .target

/-- Update the pattern substitutions after the goal's target changed.
`goal` is the new goal. `newPatSubsts` are the new target's pattern
substitutions. -/
def enqueueTargetPatSubsts (newPatSubsts : Array (ForwardRule × Substitution))
    (fs : ForwardState) : ForwardState :=
  -- TODO Instead of erasing all target pattern substitutions, erase only those
  -- not present in the new target.
  let fs := fs.eraseTargetPatSubsts
  fs.enqueuePatSubsts .target newPatSubsts

/-- Update the forward state. This applies any previously enqueued changes to
all rule states, potentially generating new complete matches in the process.
If a phase is given, only rules from that phase are updated. -/
def update (goal : MVarId) (fs : ForwardState) (phase? : Option PhaseName) :
    BaseM (ForwardState × Array ForwardRuleMatch) :=
  profilingForwardState do
  let phaseStr :=
    match phase? with
    | none => "all phases"
    | some phase => s!"{phase} phase"
  withAesopTraceNode .forward (fun _ => return m!"update forward state for {phaseStr}") do
  let toUpdate : Array RuleName :=
    match phase? with
    | none => fs.ruleStates.foldl (init := #[]) fun toUpdate rule _ => toUpdate.push rule
    | some phase => fs.ruleStates.foldl (init := #[]) fun toUpdate rule _ =>
      if rule.phase == phase then toUpdate.push rule else toUpdate
  let mut ruleStates := fs.ruleStates
  let mut ms := #[]
  for rule in toUpdate do
    let some rs := fs.ruleStates[rule]
      | unreachable!
    let (rs, ms') ← rs.update goal
    ruleStates := ruleStates.insert rule rs
    ms := ms ++ ms'
  aesop_trace[forward] "new complete matches:{indentD <| m!"\n".joinSep <| ms.toList.map toMessageData}"
  return ({ fs with ruleStates }, ms)

/-- Extract stats from a `ForwardState`. -/
def stats (fs : ForwardState) : ForwardStateStats where
  ruleStateStats := fs.ruleStates.foldl (init := #[]) fun acc _ rs =>
    acc.push rs.stats

end Aesop.ForwardState
