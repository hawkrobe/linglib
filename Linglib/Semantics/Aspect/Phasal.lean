module

public import Linglib.Logic.Trivalent.Proposition
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs

/-!
# Phasal verbs

This file defines the meaning of the phasal verbs *stop*, *start* and *continue* by Löbner's phase
quantification. A state description `P` divides the times into phases, stretches on which it
holds and stretches on which it fails. A phase quantifier presupposes that the time of evaluation
closes a stretch that begins with a phase of one polarity and has at most one change of polarity,
an admissible interval, and asserts the polarity of `P` at the time of evaluation. Its four types
are *already*, with a negative initial phase and `P` asserted, *still*, with a positive one and
`P` asserted, and their negations *not yet* and *no longer*.

A phasal verb is read here at a time after the change it describes: *start* is the type of
*already*, *stop* that of *no longer*, and *continue* that of *still*, the three differing only
in the polarity of the initial phase and of the state asserted (`Phasal.Prior`, `Phasal.Result`).
The fourth type, *not yet*, is the negation of *start*.

An inception that is true is Dowty's BECOME (`denote_inception_eq_true_iff`). A cessation is the
inception of the complementary state (`denote_cessation_eq_inception`) and the negation of a
continuation (`denote_cessation_eq_compl`): negating the state reverses both polarities, and
negating the sentence reverses the one asserted. A continuation is true where the state has held
without interruption over a stretch up to the time of evaluation
(`denote_continuation_eq_true_iff`), so it is undefined at the first time of a new phase, where
*again* is true.

## Main definitions

* `Aspect.Phasal`: the three classes of phasal verb, cessation, inception and continuation.
* `Aspect.Phasal.Transition`: the truth condition of a class on a prior and a result state.
* `Aspect.Admissible`: a time closes a stretch that begins with a phase of not-`P` and has at
  most one change.
* `Aspect.Phasal.denote`: the trivalent proposition of a class and a state description.
* `Aspect.Become`: a state holds at a time that closes an admissible stretch.

## Main results

* `Aspect.Phasal.denote_cessation_eq_compl`, `Aspect.Phasal.denote_cessation_eq_inception`: the
  negation and the subnegation of the duality group.
* `Aspect.Phasal.denote_continuation_eq_true_iff`: a continuation is true where the state has
  held throughout a stretch up to the time of evaluation.
* `Aspect.Phasal.denote_kLE`: in the knowledge order a phasal verb lies below the result state it
  asserts.
* `Aspect.Phasal.result_iff_not_prior`: the classes other than continuation are changes, the
  result state having the opposite polarity to the prior state.

## Implementation notes

An admissible interval is taken closed at both ends, from a time before the time of evaluation at
which the initial polarity holds. The times are any linear order, and a state description that
depends on a world as well is the description of each world.

Löbner's own account of *begin*, *stop* and *continue* places the time of evaluation at the
change and looks at the stretch that follows it, the mirror image of the particles. The reading
here is of the state that results, which is what a phasal verb contributes as a presupposition
trigger.

## References

* [lobner-1999]
* [lobner-1990]
* [lobner-1989]
* [lobner-1987]
* [fong-1997]
* [dowty-1979]
-/

@[expose] public section

namespace Aspect

/-- The classes of phasal verb by the prior state presupposed and the result state asserted,
which are cessation (*stop*, *quit*, *cease*), inception (*start*, *begin*) and continuation
(*continue*, *keep*). -/
inductive Phasal
  | cessation
  | inception
  | continuation
  deriving DecidableEq, Repr, Inhabited

variable {ι : Type*} [LinearOrder ι] {P : ι → Prop} {i : ι} {p q : Prop}

/-- `Admissible P i` holds when `i` closes an admissible interval in terms of `P`: at some earlier
time `P` fails, and from that time to `i` it does not hold and then fail again. -/
def Admissible (P : ι → Prop) (i : ι) : Prop :=
  ∃ s < i, ¬ P s ∧ MonotoneOn P (Set.Icc s i)

theorem admissible_congr {Q : ι → Prop} (h : ∀ j, P j ↔ Q j) : Admissible P i ↔ Admissible Q i := by
  rw [show P = Q from funext fun j ↦ propext (h j)]

/-- `Become P i` holds when `P` holds at `i` after a phase of not holding. -/
def Become (P : ι → Prop) (i : ι) : Prop := Admissible P i ∧ P i

namespace Phasal

/-- `t.Prior p` is what the class `t` requires of the prior state `p`, that it held or, for an
inception, that it did not. -/
def Prior : Phasal → Prop → Prop
  | cessation, p => p
  | inception, p => ¬ p
  | continuation, p => p

/-- `t.Result p` is what the class `t` requires of the result state `p`, that it holds or, for a
cessation, that it does not. -/
def Result : Phasal → Prop → Prop
  | cessation, p => ¬ p
  | inception, p => p
  | continuation, p => p

/-- `t.Transition p q` is the truth condition of the class `t` on a prior state `p` and a result
state `q`. -/
def Transition (t : Phasal) (p q : Prop) : Prop := t.Prior p ∧ t.Result q

instance : ∀ (t : Phasal) (p : Prop) [Decidable p], Decidable (t.Prior p)
  | cessation, _, h => h
  | inception, p, _ => inferInstanceAs (Decidable (¬ p))
  | continuation, _, h => h

instance : ∀ (t : Phasal) (p : Prop) [Decidable p], Decidable (t.Result p)
  | cessation, p, _ => inferInstanceAs (Decidable (¬ p))
  | inception, _, h => h
  | continuation, _, h => h

instance (t : Phasal) [Decidable p] [Decidable q] : Decidable (t.Transition p q) :=
  inferInstanceAs (Decidable (_ ∧ _))

@[simp] theorem prior_cessation : cessation.Prior p ↔ p := Iff.rfl
@[simp] theorem prior_inception : inception.Prior p ↔ ¬ p := Iff.rfl
@[simp] theorem prior_continuation : continuation.Prior p ↔ p := Iff.rfl
@[simp] theorem result_cessation : cessation.Result p ↔ ¬ p := Iff.rfl
@[simp] theorem result_inception : inception.Result p ↔ p := Iff.rfl
@[simp] theorem result_continuation : continuation.Result p ↔ p := Iff.rfl

theorem transition_iff (t : Phasal) : t.Transition p q ↔ t.Prior p ∧ t.Result q := Iff.rfl

/-- A cessation and an inception are changes, the result state having the opposite polarity to
the prior state. -/
theorem result_iff_not_prior {t : Phasal} (ht : t ≠ continuation) :
    t.Result p ↔ ¬ t.Prior p := by
  cases t
  · exact Iff.rfl
  · exact not_not.symm
  · exact absurd rfl ht

theorem result_continuation_eq_prior : continuation.Result = continuation.Prior := rfl

theorem not_transition_cessation_of_continuation (h : continuation.Transition p q) :
    ¬ cessation.Transition p q :=
  fun h' ↦ h'.2 h.2

open Classical in
/-- `t.denote P` asserts the result state of `P` at a time and presupposes that the time closes an
admissible interval whose initial phase is the prior state of `P`. -/
noncomputable def denote (t : Phasal) (P : ι → Prop) : ι → Trivalent :=
  Trivalent.condEvent (Admissible fun j ↦ ¬ t.Prior (P j)) (fun i ↦ t.Result (P i))

variable {t : Phasal}

@[simp] theorem denote_eq_undefined_iff :
    t.denote P i = .undefined ↔ ¬ Admissible (fun j ↦ ¬ t.Prior (P j)) i := by
  simp [denote]

theorem denote_eq_true_iff :
    t.denote P i = .true ↔ Admissible (fun j ↦ ¬ t.Prior (P j)) i ∧ t.Result (P i) := by
  simp [denote]

theorem denote_eq_false_iff :
    t.denote P i = .false ↔ Admissible (fun j ↦ ¬ t.Prior (P j)) i ∧ ¬ t.Result (P i) := by
  simp [denote]

open Classical Bilattice in
/-- A phasal verb has at most the information of the result state it asserts. -/
theorem denote_kLE : t.denote P i ≤ₖ Trivalent.ofProp (t.Result (P i)) :=
  Trivalent.condEvent_kLE

theorem denote_inception_eq_true_iff : inception.denote P i = .true ↔ Become P i := by
  rw [denote_eq_true_iff, Become]
  exact and_congr_left fun _ ↦ admissible_congr fun _ ↦ not_not

/-- A cessation is the negation of a continuation: they presuppose the same initial phase and
assert opposite states. -/
theorem denote_cessation_eq_compl : cessation.denote P = (continuation.denote P)ᶜ :=
  funext fun _ ↦ Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp)
    (by simp [denote_eq_true_iff, denote_eq_false_iff])

/-- A cessation is the inception of the complementary state. -/
theorem denote_cessation_eq_inception :
    cessation.denote P = inception.denote (fun i ↦ ¬ P i) :=
  funext fun _ ↦ Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff
    (by simp only [denote_eq_undefined_iff, prior_cessation, prior_inception, not_not])
    (by simp only [denote_eq_true_iff, prior_cessation, prior_inception, not_not,
      result_cessation, result_inception])

theorem denote_cessation_eq_true_iff :
    cessation.denote P i = .true ↔ Become (fun i ↦ ¬ P i) i := by
  rw [denote_cessation_eq_inception, denote_inception_eq_true_iff]

/-- A continuation is true where the state has held throughout a stretch up to the time of
evaluation. -/
theorem denote_continuation_eq_true_iff :
    continuation.denote P i = .true ↔ ∃ s < i, ∀ j ∈ Set.Icc s i, P j := by
  rw [denote_eq_true_iff]
  constructor
  · rintro ⟨⟨s, hs, -, hm⟩, hi⟩
    exact ⟨s, hs, fun j hj ↦ of_not_not fun hnj ↦
      hm hj ⟨hs.le, le_rfl⟩ hj.2 hnj hi⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨⟨s, hs, not_not.2 (h s ⟨le_rfl, hs.le⟩), fun a ha _ _ _ hna ↦ absurd (h a ha) hna⟩,
      h i ⟨hs.le, le_rfl⟩⟩

end Phasal

end Aspect
