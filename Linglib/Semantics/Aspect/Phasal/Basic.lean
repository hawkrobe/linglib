module

public import Linglib.Logic.Trivalent.PhaseQuantifier
public import Linglib.Semantics.Aspect.Phasal.Defs

/-!
# Phasal verbs

This file defines the meaning of the phasal verbs *stop*, *start* and *continue* as Löbner's
phase quantifiers on the scale of times. A phase quantifier presupposes that the time of
evaluation lies in a stretch that begins with a phase of one polarity and has at most one change
of polarity, and asserts the state description at that time. Its four types are *already*, with a
negative initial phase, *still*, with a positive one, and their negations *not yet* and *no
longer*.

A phasal verb is read here at a time after the change it describes: *start* is the type of
*already*, *stop* that of *no longer*, and *continue* that of *still*, the three differing only
in the polarity of the initial phase and of the state asserted. The fourth type, *not yet*, is
the negation of *start*.

An inception that is true is Dowty's BECOME. A cessation is the inception of the complementary
state and the negation of a continuation: negating the state reverses both polarities, and
negating the sentence reverses the one asserted. A continuation is true where the state has held
without interruption over a stretch up to the time of evaluation, so it is undefined at the first
time of a new phase, where *again* is true.

## Main definitions

* `Aspect.Phasal.denote`: the trivalent proposition of a class and a state description.
* `Aspect.Become`: a state holds at a time after a phase of not holding.

## Main results

* `Aspect.Phasal.denote_inception_eq_true_iff`: an inception is true where the state has come
  to hold.
* `Aspect.Phasal.denote_cessation_eq_compl`, `Aspect.Phasal.denote_cessation_eq_inception`: the
  negation and the subnegation of the duality group.
* `Aspect.Phasal.denote_continuation_eq_true_iff`: a continuation is true where the state has
  held throughout a stretch up to the time of evaluation.
* `Aspect.Phasal.denote_kLE`: in the knowledge order a phasal verb lies below the result state it
  asserts.

## Implementation notes

The times are any linear order, and a state description that depends on a world as well is the
description of each world.

Löbner's own account of *begin*, *stop* and *continue* places the time of evaluation at the
change and looks at the stretch that follows it, the mirror image of the particles. The reading
here is of the state that results, which is what a phasal verb contributes as a presupposition
trigger.

## References

* [lobner-2011]
* [lobner-1999]
* [lobner-1990]
* [lobner-1989]
* [lobner-1987]
* [fong-1997]
* [dowty-1979]
-/

@[expose] public section

namespace Aspect

open Trivalent (admissibleIntervals phaseQuantifier)

variable {ι : Type*} [LinearOrder ι] {P : ι → Prop} {i : ι} {p q : Prop}

/-- `Become P i` holds when `P` holds at `i` after a phase of not holding. -/
def Become (P : ι → Prop) (i : ι) : Prop := (admissibleIntervals P i).Nonempty ∧ P i

namespace Phasal

/-! ### The trivalent proposition -/

/-- `t.initial` is the polarity of the initial phase relative to the result state: a
continuation begins in the state it asserts, and a change in the opposite one. -/
def initial : Phasal → Bool
  | continuation => true
  | _ => false

/-- `t.denote P` is the phase quantifier of the result state of `P`: it asserts the result state
at a time and presupposes that the time has an admissible interval whose initial phase is the
prior state. -/
noncomputable def denote (t : Phasal) (P : ι → Prop) : ι → Trivalent :=
  phaseQuantifier t.initial fun i ↦ t.Result (P i)

variable {t : Phasal}

private theorem admissibleIntervals_initial :
    admissibleIntervals (fun j ↦ bif t.initial then ¬ t.Result (P j) else t.Result (P j)) i =
      admissibleIntervals (fun j ↦ ¬ t.Prior (P j)) i :=
  Trivalent.admissibleIntervals_congr fun _ ↦ by cases t <;> simp [initial]

@[simp] theorem denote_eq_undefined_iff :
    t.denote P i = .undefined ↔ ¬ (admissibleIntervals (fun j ↦ ¬ t.Prior (P j)) i).Nonempty := by
  rw [denote, Trivalent.phaseQuantifier_eq_undefined_iff, admissibleIntervals_initial]

theorem denote_eq_true_iff :
    t.denote P i = .true ↔
      (admissibleIntervals (fun j ↦ ¬ t.Prior (P j)) i).Nonempty ∧ t.Result (P i) := by
  rw [denote, Trivalent.phaseQuantifier_eq_true_iff, admissibleIntervals_initial]

theorem denote_eq_false_iff :
    t.denote P i = .false ↔
      (admissibleIntervals (fun j ↦ ¬ t.Prior (P j)) i).Nonempty ∧ ¬ t.Result (P i) := by
  rw [denote, Trivalent.phaseQuantifier_eq_false_iff, admissibleIntervals_initial]

open Classical Bilattice in
/-- A phasal verb has at most the information of the result state it asserts. -/
theorem denote_kLE : t.denote P i ≤ₖ Trivalent.ofProp (t.Result (P i)) := by
  convert Trivalent.phaseQuantifier_kLE (a := t.initial) (P := fun i ↦ t.Result (P i)) (t := i)
  rfl

/-! ### The three classes -/

/-- An inception is true where the state holds after a phase of not holding. -/
theorem denote_inception_eq_true_iff : inception.denote P i = .true ↔ Become P i :=
  Trivalent.phaseQuantifier_eq_true_iff

/-- A cessation is the negation of a continuation: they presuppose the same initial phase and
assert opposite states. -/
theorem denote_cessation_eq_compl : cessation.denote P = (continuation.denote P)ᶜ :=
  Trivalent.phaseQuantifier_not

/-- A cessation is the inception of the complementary state. -/
theorem denote_cessation_eq_inception :
    cessation.denote P = inception.denote (fun i ↦ ¬ P i) :=
  rfl

/-- A cessation is true where the state fails after a phase of holding. -/
theorem denote_cessation_eq_true_iff :
    cessation.denote P i = .true ↔ Become (fun i ↦ ¬ P i) i := by
  rw [denote_cessation_eq_inception, denote_inception_eq_true_iff]

/-- A continuation is true where the state has held throughout a stretch up to the time of
evaluation. -/
theorem denote_continuation_eq_true_iff :
    continuation.denote P i = .true ↔ ∃ s < i, ∀ j ∈ Set.Icc s i, P j :=
  Trivalent.phaseQuantifier_true_eq_true_iff

end Phasal

end Aspect
