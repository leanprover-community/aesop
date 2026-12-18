/-
Copyright (c) 2026 Jannis Limperg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dionisio Chiuratto Agourakis
-/
import Aesop

/-!
# Terminal `simp` script generation

`aesop?` does not squeeze *terminal* `simp` calls — simps that close their goal —
following Mathlib's convention (unsqueezed terminal simps are more stable under
upstream simp-set changes). Non-terminal simps remain squeezed, as do all simps
when the default simp set is disabled or when the proof relies on local simp rules
(which plain `simp_all`/`simp at *` would not know about).
-/

-- A terminal simp is not squeezed.

/--
info: Try this:

  [apply]   simp_all
-/
#guard_msgs in
example : True ∧ True := by
  aesop?

-- A non-terminal simp remains squeezed, while the terminal one is not.

opaque α : Type
opaque β : Prop
opaque γ : Prop
axiom r₁ : α → β ∧ γ

/--
info: Try this:

  [apply]     simp_all only [and_true]
    have fwd : β ∧ γ := r₁ a
    simp_all
-/
#guard_msgs in
example (a : α) : (β ∧ γ) ∧ True := by
  aesop? (add safe [forward r₁])

-- If the terminal simp needs local (added) simp rules, plain `simp_all` cannot
-- close the goal, so the squeezed form is kept.

axiom myPred : Nat → Prop
axiom myPred_one : myPred 1

/--
info: Try this:

  [apply]   simp_all only [Nat.zero_add, myPred_one]
-/
#guard_msgs in
example : myPred (0 + 1) := by
  aesop? (add norm simp myPred_one)

-- With `useSimpAll := false`, the unsqueezed terminal form is `simp at *`.

/--
info: Try this:

  [apply]   simp at *
-/
#guard_msgs in
example : True ∧ True := by
  aesop? (config := { useSimpAll := false })

-- With `useDefaultSimpSet := false`, even terminal simps are squeezed, since an
-- unsqueezed `simp` would silently use the default simp set.

/--
info: Try this:

  [apply]     apply And.intro
    · simp_all only
    · simp_all only
-/
#guard_msgs in
example : True ∧ True := by
  aesop? (config := { useDefaultSimpSet := false })

-- The simp config is preserved in the unsqueezed form.

/--
info: Try this:

  [apply]   simp_all (config := { decide := false })
-/
#guard_msgs in
example (a : Nat) : a + 0 = a ∧ True := by
  aesop? (simp_config := { decide := false })
