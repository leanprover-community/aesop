import Aesop

set_option aesop.check.all true

-- `maxNormIterations := 0` means that there is no limit.

example (n : Nat) : n + 0 = n := by
  aesop (config := { maxNormIterations := 0 })

example : True ∧ True := by
  aesop (config := { maxNormIterations := 0 })

-- A positive limit is still enforced.

axiom A : Prop
axiom B : Prop
axiom C : Prop
axiom ab : A → B
axiom bc : B → C

/--
error: aesop: exceeded maximum number of normalisation iterations (1). This means normalisation probably got stuck in an infinite loop.
-/
#guard_msgs in
example (a : A) : C := by
  aesop (add norm apply [ab, bc]) (config := { maxNormIterations := 1 })
