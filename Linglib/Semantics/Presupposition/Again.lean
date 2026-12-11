module

public import Linglib.Logic.Modal.Basic
public import Linglib.Logic.Trivalent.Proposition

/-!
# Repetitive *again*

This file defines the meaning of the repetitive presupposition trigger *again*: it takes a
predicate `P` of eventualities, asserts `P` of an eventuality and presupposes that `P` held of an
earlier one. The eventualities may be events ordered by their run times, states, or times
themselves, so the relation `R` of an eventuality to the earlier ones is a parameter.

The presupposition is possibility along `R`, and so is monotone in the predicate and in the
relation. Where the eventualities are times and `R` relates a time to the earlier times it is
the past of tense logic. The readings of *again* differ in the constituent it modifies,
repetitive on a change-of-state predicate and restitutive on the result state inside it. The two
predicates hold of different eventualities, an event and the state it gives rise to, so the
relation between the readings depends on how precedence among events relates to precedence among
their result states (`Semantics/ArgumentStructure/EventStructure/Again.lean`).

## Main definitions

* `Presupposition.again`: the trivalent proposition asserting `P` and presupposing an earlier
  eventuality of which `P` holds.

## Implementation notes

The entry has no maximality condition: von Stechow's entry requires the earlier eventuality to be
a maximal one of which `P` holds. Without the condition the earlier eventuality may be an earlier
part of one unbroken stretch, so over times *again* is true wherever a continuation in the sense
of the phasal verbs is (`Semantics/Aspect/Phasal/Basic.lean`).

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
