/-
Copyright (c) 2026 Jannis Limperg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jannis Limperg
-/

import Aesop

open Lean Lean.Meta

set_option aesop.check.all true
set_option aesop.smallErrorMessages true

def unfoldConst («from» to : Name) : Simp.Simproc := λ e =>
  if e.isConstOf «from» then
    return .done { expr := .const to [] }
  else
    return .continue

@[irreducible] def T₁ := True

simproc unfoldT₁ (T₁) := unfoldConst ``T₁ ``True

-- Without erasure, the simproc fires and closes the goal.
example : T₁ := by
  aesop

-- Erasing the simproc disables it, rather than failing with "not registered".
/--
error: Tactic `aesop` failed, made no progress
-/
#guard_msgs in
example : T₁ := by
  aesop (erase simp [unfoldT₁]) (config := { warnOnNonterminal := false })

-- Erasing with explicit `norm simp` features also works.
/--
error: Tactic `aesop` failed, made no progress
-/
#guard_msgs in
example : T₁ := by
  aesop (erase norm simp unfoldT₁) (config := { warnOnNonterminal := false })

-- Erasing with a non-simp builder still fails.
/--
error: aesop: 'unfoldT₁' is not registered (with the given features) in any rule set.
-/
#guard_msgs in
example : T₁ := by
  aesop (erase apply unfoldT₁)

-- A simproc registered in an Aesop rule set (rather than the default simp set)
-- can be erased as well.
@[irreducible] def T₂ := True

simproc [aesop_builtin] unfoldT₂ (T₂) := unfoldConst ``T₂ ``True

/--
error: Tactic `aesop` failed, made no progress
-/
#guard_msgs in
example : T₂ := by
  aesop (erase simp [unfoldT₂]) (config := { warnOnNonterminal := false })

-- The MWE from issue #113: erasing a core simproc no longer fails.
example : True := by
  aesop (erase simp [Nat.reduceAdd])
