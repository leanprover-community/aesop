/-
Copyright (c) 2026 Jannis Limperg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dionisio Chiuratto Agourakis
-/

import Aesop

/-!
# Slotless forward and destruct rules

Forward rules with no slots are rarely useful and are often tagged by mistake,
so the forward builder warns about them (option `aesop.warn.constantForward`).
Destruct rules with no slots can never clear a hypothesis, so the destruct
builder rejects them outright.
-/

/--
warning: aesop: forward builder: rule 'constForward' has no slots.
Forward rules without slots are rarely useful and are often tagged by mistake.
Use `set_option aesop.warn.constantForward false` to disable this warning.
-/
#guard_msgs in
@[aesop safe forward]
axiom constForward : True

/--
error: aesop: destruct builder: rule 'constDestruct' has no slots.
Destruct rules without slots can never clear a hypothesis and are almost certainly a mistake.
-/
#guard_msgs in
@[aesop safe destruct]
axiom constDestruct : True

-- The warning can be disabled.
set_option aesop.warn.constantForward false in
@[aesop safe forward]
axiom constForwardSilent : True

-- Forward rules with slots are unaffected.
@[aesop safe forward]
axiom slottedForward {P Q : Prop} : P → Q
