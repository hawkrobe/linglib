/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.Crossing
public import Linglib.Core.Order.Interval.Basic
public import Linglib.Logic.Trivalent.Proposition

/-!
# Phase quantification

A predicate `P` on a scale divides it into phases, stretches on which it holds and stretches on
which it fails. Löbner's phase quantifier relates a parameter point `t` of the scale to the
phases around it. It presupposes that `t` lies in a stretch that begins with a phase of a given
polarity and has at most one change of polarity up to `t`, an admissible interval, and it has
the value of `P` at `t`. So a phase quantifier is the predication `P t` restricted to the
parameters that have an admissible interval, and it differs from the predication only in where
it is defined.

The initial polarity gives two quantifiers, which are duals, and negation gives two more. With a
negative initial phase the quantifier is true where the scale has changed from not-`P` to `P` by
`t`, as *already* is on the scale of times. With a positive one it is true where `P` has held over
a stretch up to `t`, as *still* is. Negating the predicate reverses the initial polarity and the
value.

The scale and the predicate are arguments, so the same operator serves on the scale of times, on
the scale of a gradable adjective with the predicate of being admissible or of being marked, and
on a chain of subsets of a domain of quantification.

## Main definitions

* `Trivalent.admissibleIntervals`: the intervals around a parameter that begin with a phase of
  not-`P` and have at most one change up to the parameter.
* `Trivalent.phaseQuantifier`: the phase quantifier of an initial polarity and a predicate.

## Main results

* `Trivalent.admissibleIntervals_nonempty_iff`: there is an admissible interval exactly when `P`
  fails at an earlier point from which it does not hold and then fail again up to the parameter.
* `Trivalent.phaseQuantifier_kLE`: a phase quantifier has at most the information of the
  predication.
* `Trivalent.phaseQuantifier_not`: the phase quantifier of the negated predicate is the negation
  of the dual.
* `Trivalent.phaseQuantifier_false_eq_true_iff_enters`: the quantifier with a negative initial
  phase is true exactly where a stretch of the scale ending at the parameter enters the set on
  which `P` holds.

## Implementation notes

The set of admissible intervals enters only through its being nonempty. Löbner quantifies over it
with the homogeneous quantifier, which is defined where its instances agree; they agree here
because the instance `P t` does not depend on the interval.

The scale is a linear order. Löbner's definition allows a partial order and takes the admissible
intervals among its chains, which is how a domain of quantification is traversed as a chain of
subsets.

## References

* [lobner-2011]
* [lobner-1990]
* [lobner-1999]
* [lobner-1987]
-/

@[expose] public section

namespace Trivalent

open Set Bilattice

variable {ι : Type*} [LinearOrder ι] {P : ι → Prop} {t : ι}

/-! ### Admissible intervals -/

/-- The admissible intervals in terms of `P` and `t`: the intervals that contain `t` and a point
below it, begin with a phase of not-`P`, and have at most one change from not-`P` to `P` up to
`t`. -/
def admissibleIntervals (P : ι → Prop) (t : ι) : Set (Set ι) :=
  {M | M.OrdConnected ∧ t ∈ M ∧ (∃ s ∈ M, s < t) ∧ MonotoneOn P (M ∩ Iic t) ∧
    ∃ s ∈ M ∩ Iic t, ¬ P s}

/-- There is an admissible interval exactly when `P` fails at some earlier point and, from that
point to the parameter, does not hold and then fail again. -/
theorem admissibleIntervals_nonempty_iff :
    (admissibleIntervals P t).Nonempty ↔ ∃ s < t, ¬ P s ∧ MonotoneOn P (Icc s t) := by
  constructor
  · rintro ⟨M, hM, ht, ⟨s₀, hs₀, hlt⟩, hmono, s₁, hs₁, hP⟩
    have hsub {s} (hs : s ∈ M) : Icc s t ⊆ M ∩ Iic t := fun _ h ↦ ⟨hM.out hs ht h, h.2⟩
    rcases le_total s₀ s₁ with h | h
    · exact ⟨s₀, hlt, fun h₀ ↦ hP (hmono ⟨hs₀, hlt.le⟩ hs₁ h h₀),
        fun _ ha _ hb ↦ hmono (hsub hs₀ ha) (hsub hs₀ hb)⟩
    · exact ⟨s₁, h.trans_lt hlt, hP, fun _ ha _ hb ↦ hmono (hsub hs₁.1 ha) (hsub hs₁.1 hb)⟩
  · rintro ⟨s, hs, hP, hmono⟩
    exact ⟨Icc s t, ordConnected_Icc, ⟨hs.le, le_rfl⟩, ⟨s, ⟨le_rfl, hs.le⟩, hs⟩,
      fun _ ha _ hb ↦ hmono ha.1 hb.1, s, ⟨⟨le_rfl, hs.le⟩, hs.le⟩, hP⟩

/-- The admissible intervals depend on the predicate only through where it holds. -/
theorem admissibleIntervals_congr {Q : ι → Prop} (h : ∀ j, P j ↔ Q j) :
    admissibleIntervals P t = admissibleIntervals Q t := by
  rw [show P = Q from funext fun j ↦ propext (h j)]

/-! ### The phase quantifier -/

open Classical in
/-- The phase quantifier of an initial polarity `a` and a predicate `P` has the value of `P` at
the parameters that have an admissible interval beginning with a phase of polarity `a`, a phase
of not-`P` for `false` and of `P` for `true`, and is undefined at the others. -/
noncomputable def phaseQuantifier (a : Bool) (P : ι → Prop) : ι → Trivalent :=
  condEvent (fun t ↦ (admissibleIntervals (fun j ↦ bif a then ¬ P j else P j) t).Nonempty) P

variable {a : Bool}

/-- A phase quantifier is undefined at the parameters that have no admissible interval. -/
theorem phaseQuantifier_eq_undefined_iff :
    phaseQuantifier a P t = .undefined ↔
      ¬ (admissibleIntervals (fun j ↦ bif a then ¬ P j else P j) t).Nonempty := by
  simp [phaseQuantifier]

/-- A phase quantifier is true at the parameters that have an admissible interval and at which
the predicate holds. -/
theorem phaseQuantifier_eq_true_iff :
    phaseQuantifier a P t = .true ↔
      (admissibleIntervals (fun j ↦ bif a then ¬ P j else P j) t).Nonempty ∧ P t := by
  simp [phaseQuantifier]

/-- A phase quantifier is false at the parameters that have an admissible interval and at which
the predicate fails. -/
theorem phaseQuantifier_eq_false_iff :
    phaseQuantifier a P t = .false ↔
      (admissibleIntervals (fun j ↦ bif a then ¬ P j else P j) t).Nonempty ∧ ¬ P t := by
  simp [phaseQuantifier]

open Classical in
/-- Where it is defined, a phase quantifier has the value of the predication. -/
theorem phaseQuantifier_kLE : phaseQuantifier a P t ≤ₖ ofProp (P t) :=
  condEvent_kLE

/-! ### Duality -/

/-- The phase quantifier of the negated predicate is the negation of the dual: negating the
predicate reverses the initial polarity and the value. -/
theorem phaseQuantifier_not :
    phaseQuantifier a (fun j ↦ ¬ P j) = (phaseQuantifier (!a) P)ᶜ := by
  funext t
  have h : admissibleIntervals (fun j ↦ bif a then ¬ ¬ P j else ¬ P j) t =
      admissibleIntervals (fun j ↦ bif !a then ¬ P j else P j) t :=
    admissibleIntervals_congr fun j ↦ by cases a <;> simp
  refine eq_of_eq_undefined_iff_of_eq_true_iff ?_ ?_
  · rw [phaseQuantifier_eq_undefined_iff, h, Pi.compl_apply, compl_eq_undefined_iff,
      phaseQuantifier_eq_undefined_iff]
  · rw [phaseQuantifier_eq_true_iff, h, Pi.compl_apply, compl_eq_true_iff,
      phaseQuantifier_eq_false_iff]

/-! ### The two initial polarities -/

/-- With a negative initial phase, the quantifier is true where `P` holds at the parameter after
failing at an earlier point, with no change back in between. -/
theorem phaseQuantifier_false_eq_true_iff :
    phaseQuantifier Bool.false P t = .true ↔ (∃ s < t, ¬ P s ∧ MonotoneOn P (Icc s t)) ∧ P t := by
  rw [phaseQuantifier_eq_true_iff, ← admissibleIntervals_nonempty_iff]
  rfl

/-- With a positive initial phase, the quantifier is true where `P` has held throughout a stretch
up to the parameter. -/
theorem phaseQuantifier_true_eq_true_iff :
    phaseQuantifier Bool.true P t = .true ↔ ∃ s < t, ∀ j ∈ Icc s t, P j := by
  rw [phaseQuantifier_eq_true_iff]
  change (admissibleIntervals (fun j ↦ ¬ P j) t).Nonempty ∧ P t ↔ _
  rw [admissibleIntervals_nonempty_iff]
  constructor
  · rintro ⟨⟨s, hs, -, hm⟩, ht⟩
    exact ⟨s, hs, fun j hj ↦ of_not_not fun hnj ↦ hm hj ⟨hs.le, le_rfl⟩ hj.2 hnj ht⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨⟨s, hs, not_not.2 (h s ⟨le_rfl, hs.le⟩), fun a ha _ _ _ hna ↦ absurd (h a ha) hna⟩,
      h t ⟨hs.le, le_rfl⟩⟩

/-! ### Phase quantification as a transition -/

/-- The quantifier with a negative initial phase is true at `t` exactly when the scale, over some
stretch that ends at `t`, enters the set on which `P` holds. -/
theorem phaseQuantifier_false_eq_true_iff_enters :
    phaseQuantifier Bool.false P t = .true ↔ ∃ I : NonemptyInterval ι, I.fst < t ∧ I.snd = t ∧
      Order.Enters (fun i : Icc I.fst I.snd ↦ (i : ι)) {j | P j} := by
  simp only [phaseQuantifier_false_eq_true_iff, Order.enters_iff_monotone]
  constructor
  · rintro ⟨⟨s, hs, hP, hm⟩, ht⟩
    exact ⟨⟨(s, t), hs.le⟩, hs, rfl, fun a b hab ha ↦ hm a.2 b.2 hab ha, hP, ht⟩
  · rintro ⟨I, hlt, rfl, hm, h₀, h₁⟩
    exact ⟨⟨I.fst, hlt, h₀, fun a ha b hb hab ↦ hm (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab⟩, h₁⟩

end Trivalent
