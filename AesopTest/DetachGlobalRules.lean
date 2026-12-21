/-
Copyright (c) 2026 Damiano Testa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Damiano Testa
-/

import Aesop

/-
Global rules are stored in the `.olean` file. This test case ensures that rules
given by syntax do not refer to the text of the source file or to positions in
it, and that their names do not depend on unrelated parts of the file.
-/

open Lean Aesop Aesop.Frontend

/-- The names and the syntax of the unindexed safe rules in the default rule set
that are given by syntax, ordered by name. -/
def syntaxRules : CoreM (Array (Name × Syntax)) := do
  let (rs, _) ← getGlobalRuleSet defaultRuleSetName
  let rules : Array (Name × Syntax) :=
    rs.safeRules.unindexed.fold (init := #[]) fun acc r =>
      match r.tac with
      | .tacticStx stx => acc.push (r.name.name, stx)
      | .apply (.term t) _ => acc.push (r.name.name, t.raw)
      | _ => acc
  return rules.qsort fun r s => (r.1.cmp s.1).isLT

-- This generates some fresh names, which should not affect the rule names.
example : True ∧ True := by
  constructor <;> simp

add_aesop_rules safe (by simp only [Nat.add_zero])

example : True ∧ True := by
  constructor <;> simp

add_aesop_rules safe apply (index := [unindexed]) (Nat.le_refl 0)

theorem one_add_one : 1 + 1 = 2 := rfl

-- This is an identifier, but not the name of a declaration.
add_aesop_rules safe apply (index := [unindexed]) one_add_one.symm

run_meta do
  let rules ← syntaxRules
  let pre := `_aesop_rule ++ (← getMainModule)
  unless rules.map (·.1.getPrefix) == #[Name.num pre 0, Name.num pre 1, Name.num pre 2] do
    throwError "unexpected rule names: {rules.map (·.1)}"
  for (name, stx) in rules do
    -- The raw value of an identifier can be a part of a larger text.
    let partOfLargerText? := stx.find? fun
      | .ident _ rawVal _ _ => rawVal.bsize != rawVal.str.utf8ByteSize
      | _ => false
    -- `getHead?` returns the first part of `stx` that has a position.
    if stx.getHead?.isSome || partOfLargerText?.isSome then
      throwError "the syntax of rule {name} refers to the source file"
