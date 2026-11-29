module

public import Linglib.Logic.Modal.Basic
public import Linglib.Logic.Trivalent.Proposition

/-!
# Repetitive *again*

This file defines the meaning of the repetitive presupposition trigger *again*. Following the
simplification of von Stechow's entry that Beavers and Koontz-Garboden use, *again* takes a
predicate `P` of eventualities, asserts `P` of an eventuality and presupposes that `P` held of an
earlier one. The eventualities may be events ordered by their run times, states, or times
themselves, so the relation `R` of an eventuality to the earlier ones is a parameter.

The presupposition is possibility along `R`, so its theory is that of `◇` in `Logic/Modal`. It is
monotone in the predicate (`ModalLogic.diamond_mono`): the readings of *again* differ in the
constituent it modifies, repetitive on a change-of-state predicate and restitutive on the result
state inside it, and a predicate that entails another gives the stronger presupposition, which
is why the repetitive reading entails the restitutive one. It is monotone in the relation
(`ModalLogic.diamond_le_diamond_iff`), and where the eventualities are times and `R` relates a
time to the earlier times it is the past of tense logic (`Tense.diamond_toSetRel_past`). The
earlier eventuality may be separated from the one asserted, where the phasal verbs *stop*,
*start* and *continue* presuppose an unbroken stretch up to the time of evaluation
(`Semantics/Aspect/Phasal.lean`).

## Main definitions

* `Presupposition.again`: the trivalent proposition asserting `P` and presupposing an earlier
  eventuality of which `P` holds.

## References

* [von-stechow-1996]
* [beavers-koontz-garboden-2020]
-/

@[expose] public section

namespace Presupposition

open ModalLogic

variable {ι : Type*} {R : SetRel ι ι} {P : ι → Prop}

open Classical in
/-- `again R P` asserts `P` of an eventuality and presupposes that `P` holds of one of the
eventualities that `R` relates it to, the earlier ones. -/
noncomputable def again (R : SetRel ι ι) (P : ι → Prop) : ι → Trivalent :=
  Trivalent.condEvent (◇[R] P) P

variable {i : ι}

@[simp] theorem again_eq_undefined_iff :
    again R P i = .undefined ↔ ¬ ◇[R] P i := by simp [again, Trivalent.condEvent_eq_undefined_iff]

theorem again_ne_undefined_iff :
    again R P i ≠ .undefined ↔ ◇[R] P i := again_eq_undefined_iff.not_left

@[simp] theorem again_eq_true_iff :
    again R P i = .true ↔ ◇[R] P i ∧ P i := by simp [again, Trivalent.condEvent_eq_true_iff]

open Classical Bilattice in
/-- *Again* has at most the information of its prejacent, to which it adds no assertion. -/
theorem again_kLE : again R P i ≤ₖ Trivalent.ofProp (P i) := Trivalent.condEvent_kLE

end Presupposition
