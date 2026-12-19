/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
import Aesop.RuleTac.GoalDiff

/-! Test goal comparison on a shared expression whose free variable goes out of scope. -/

open Lean Meta Aesop

run_meta do
  let zero := mkNatLit 0
  let expr ← withLocalDeclD `x (mkConst ``Nat) fun x => do
    let mut e := x
    for _ in [:28] do
      e := mkApp2 (mkConst ``Nat.add) e e
    -- The let reduces to zero, but its value still contains x.
    let expr := mkLet `y (mkConst ``Nat) e zero
    guard (← isGoalDiffDefeqExpr expr zero)
    return expr
  guard !(← isGoalDiffDefeqExpr expr zero)
