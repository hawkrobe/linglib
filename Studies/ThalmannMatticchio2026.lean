module

public import Linglib.Logic.Trivalent.Modal
public import Linglib.Semantics.Aspect.Phasal
public import Linglib.Semantics.Embedding.NegRaising.Basic

/-!
# Thalmann & Matticchio (2026): Kleene'ing up your attitude

Thalmann and Matticchio take *be certain* to quantify universally over the subject's doxastic
alternatives and ask how a presupposition in its complement projects. On the received rule, Heim's,
the report presupposes that the complement is defined at every alternative, which is the Weak
Kleene necessity. On their Generalized Strong Kleene hypothesis the report is the Strong Kleene
necessity, as George and Fox propose for quantifiers over individuals: a report with a phasal
complement is [false as soon as the subject considers it possible that the prior state held
without the change](##ThalmannMatticchio2026.boxStrong_denote_eq_false_iff), whatever else she
considers possible.

The two rules agree unless the complement is false at one alternative and undefined at another.
The experiment's critical scenario is that case: the subject has no idea whether the prior state
held nor whether the result state does. There the [negated report is true under Strong Kleene and
undefined under universal projection](##ThalmannMatticchio2026.critical), while in the control
where she is unsure of the prior state and certain of the result state [both rules leave the
report undefined](##ThalmannMatticchio2026.undefined_control). Participants' judgments of the
critical scenario shifted with matrix negation as their judgments of the false control did, and
those of the undefined control did not, for the soft trigger *stop* and the hard trigger *again*
alike. Local accommodation in the complement would make the negated report [true wherever the
plain report is not](##ThalmannMatticchio2026.compl_boxStrong_accommodate), the undefined control
included, which the judgments do not show.

For the neg-raising *think* the authors add the excluded middle to the Strong Kleene necessity:
true if the complement is true at every alternative, false if it is false at every one. This is
[Gajewski's presuppositional predicate](##ThalmannMatticchio2026.negRaising_box_self), so the
universal projection Heim observes with *think* follows from neg-raising and need not be a rule
of its own.

## Implementation notes

* The doxastic relation `D` runs from the indices at which a report is evaluated to the subject's
  alternatives, and the relation `E` from an index to the earlier ones is the parameter of the
  library's phasal verbs. *Stop* is `Aspect.Phasal.cessation` and *again* is
  `Aspect.Phasal.continuation`, so one statement over a phasal class covers both triggers.
* Local accommodation is the truth operator `fun u ↦ ofProp (φ u = .true)` of Beaver and Krahmer.
* The dispersion of the judgments, which the paper reads as Strawson's squeamishness, is a
  property of the measurement and is not formalized.

## TODO

* The paper's reading of the falsity of *think* as falsity at every alternative needs a nonempty
  set of alternatives, which `NegRaising.box` makes explicit.

## References

* [thalmann-matticchio-2026]
* [heim-1992]
* [fox-2013]
* [george-2014]
* [gajewski-2007]
* [beaver-krahmer-2001]
* [strawson-1964]
-/

@[expose] public section

namespace ThalmannMatticchio2026

open Trivalent ModalLogic Aspect
open scoped SetRel

variable {ι ι' : Type*} {D : SetRel ι' ι} {E : SetRel ι ι} {P : ι → Prop} {t : Phasal}
  {φ : ι → Trivalent} {w : ι'}

/-! ### A phasal complement under *be certain* -/

-- (19a): true if the subject is certain that the prior state held and the change took place.
theorem boxStrong_denote_eq_true_iff :
    boxStrong D (t.denote E P) w = .true ↔
      □[D] (fun u ↦ ◇[E] (fun i ↦ t.Prior (P i)) u ∧ t.Result (P u)) w := by
  simp [Box, Phasal.denote]

/-- Under Strong Kleene the report is false exactly where the subject considers it possible that
the prior state held and the change did not take place. -/
theorem boxStrong_denote_eq_false_iff :
    boxStrong D (t.denote E P) w = .false ↔
      ◇[D] (fun u ↦ ◇[E] (fun i ↦ t.Prior (P i)) u ∧ ¬ t.Result (P u)) w := by
  simp only [boxStrong_eq_false_iff, Phasal.denote_eq_false_iff]

-- (19c): undefined if the subject considers it possible that the prior state did not hold, and
-- is certain that the change took place if it did.
theorem boxStrong_denote_eq_undefined_iff :
    boxStrong D (t.denote E P) w = .undefined ↔
      ◇[D] (fun u ↦ ¬ ◇[E] (fun i ↦ t.Prior (P i)) u) w ∧
        □[D] (fun u ↦ ◇[E] (fun i ↦ t.Prior (P i)) u → t.Result (P u)) w := by
  rw [boxStrong_eq_undefined_iff, and_comm]
  refine and_congr (by simp only [Phasal.denote_eq_undefined_iff]) (forall₂_congr fun u _ ↦ ?_)
  simp only [ne_eq, Phasal.denote_eq_false_iff, not_and, not_not]

-- (20b): under universal projection falsity also requires certainty that the prior state held.
theorem boxWeak_denote_eq_false_iff :
    boxWeak D (t.denote E P) w = .false ↔
      □[D] (fun u ↦ ◇[E] (fun i ↦ t.Prior (P i)) u) w ∧
        ◇[D] (fun u ↦ ◇[E] (fun i ↦ t.Prior (P i)) u ∧ ¬ t.Result (P u)) w := by
  simp only [boxWeak_eq_false_iff, Phasal.denote_eq_false_iff, ne_eq,
    Phasal.denote_eq_undefined_iff, not_not]

-- (20c): under universal projection the possibility that the prior state did not hold suffices
-- for undefinedness.
theorem boxWeak_denote_eq_undefined_iff :
    boxWeak D (t.denote E P) w = .undefined ↔
      ◇[D] (fun u ↦ ¬ ◇[E] (fun i ↦ t.Prior (P i)) u) w := by
  simp only [boxWeak_eq_undefined_iff, Phasal.denote_eq_undefined_iff]

/-! ### The scenarios -/

/-- In the critical scenario the subject considers it possible that the prior state did not hold,
and that it held without the change. The negated report is then true under Strong Kleene and
undefined under universal projection. -/
theorem critical (hu : ◇[D] (fun u ↦ ¬ ◇[E] (fun i ↦ t.Prior (P i)) u) w)
    (hf : ◇[D] (fun u ↦ ◇[E] (fun i ↦ t.Prior (P i)) u ∧ ¬ t.Result (P u)) w) :
    (boxStrong D (t.denote E P) w)ᶜ = .true ∧ (boxWeak D (t.denote E P) w)ᶜ = .undefined :=
  ⟨compl_eq_true_iff.2 (boxStrong_denote_eq_false_iff.2 hf),
    compl_eq_undefined_iff.2 (boxWeak_denote_eq_undefined_iff.2 hu)⟩

/-- In the undefined control the subject considers it possible that the prior state did not hold
and is certain of the result state. The report is undefined under both rules. -/
theorem undefined_control (hu : ◇[D] (fun u ↦ ¬ ◇[E] (fun i ↦ t.Prior (P i)) u) w)
    (hr : □[D] (fun u ↦ t.Result (P u)) w) :
    boxStrong D (t.denote E P) w = .undefined ∧ boxWeak D (t.denote E P) w = .undefined :=
  ⟨boxStrong_denote_eq_undefined_iff.2 ⟨hu, fun u hu _ ↦ hr u hu⟩,
    boxWeak_denote_eq_undefined_iff.2 hu⟩

-- The true and false controls: where the subject is certain that the prior state held, the two
-- rules agree.
theorem boxWeak_eq_boxStrong_of_certain_prior
    (h : □[D] (fun u ↦ ◇[E] (fun i ↦ t.Prior (P i)) u) w) :
    boxWeak D (t.denote E P) w = boxStrong D (t.denote E P) w :=
  boxWeak_eq_boxStrong fun u hu ↦ by
    simpa only [ne_eq, Phasal.denote_eq_undefined_iff, not_not] using h u hu

/-! ### An item

A world fixes whether Jan canoed last time and this time, and an index is a world and one of the
two occasions. Peter, who has no idea about either occasion, has every world as an alternative. -/

/-- The earlier occasion of the same world. -/
def lastTime : SetRel ((Bool × Bool) × Bool) ((Bool × Bool) × Bool) :=
  {x | x.1.1 = x.2.1 ∧ x.1.2 = Bool.true ∧ x.2.2 = Bool.false}

/-- Jan canoed on the occasion of the index. -/
def canoed (i : (Bool × Bool) × Bool) : Prop := (bif i.2 then i.1.2 else i.1.1) = Bool.true

/-- Every world on the present occasion is an alternative. -/
def noIdea : SetRel Unit ((Bool × Bool) × Bool) := {x | x.2.2 = Bool.true}

-- (30), critical scenario: *Peter is not certain that Jan canoed again*.
theorem critical_item :
    (boxStrong noIdea (Phasal.continuation.denote lastTime canoed) ())ᶜ = .true ∧
      (boxWeak noIdea (Phasal.continuation.denote lastTime canoed) ())ᶜ = .undefined :=
  critical
    ⟨((Bool.false, Bool.true), Bool.true), by simp [noIdea], by simp [Diamond, lastTime, canoed]⟩
    ⟨((Bool.true, Bool.false), Bool.true), by simp [noIdea],
      by simp [Diamond, lastTime, canoed]⟩

/-! ### Local accommodation -/

open Classical in
/-- With the complement's presupposition locally accommodated, the negated report is true
wherever the plain report is not true. -/
theorem compl_boxStrong_accommodate :
    (boxStrong D (fun u ↦ ofProp (φ u = .true)) w)ᶜ = ofProp (boxStrong D φ w ≠ .true) := by
  rw [congrFun (boxStrong_ofProp_eq_true D φ) w, ← ofProp_not]

/-! ### Neg-raising -/

open Classical in
/-- The presuppositional neg-raising predicate over the subject's alternatives is the Strong
Kleene necessity cut down to where the complement is true at every alternative or false at every
alternative. -/
theorem negRaising_box_self (R : SetRel ι ι) (φ : ι → Trivalent) :
    NegRaising.box R R φ =
      Trivalent.restrict (fun w ↦ □[R] (φ · = .true) w ∨ □[R] (φ · = .false) w)
        (boxStrong R φ) := by
  funext w
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · simp only [NegRaising.box, condEvent_eq_true_iff, restrict_eq_true_iff,
      boxStrong_eq_true_iff]
    exact ⟨fun h ↦ ⟨.inl h.2, h.2⟩, fun h ↦ ⟨⟨fun u hu ↦ by simp [h.2 u hu], .inl h.2⟩, h.2⟩⟩
  · rw [NegRaising.box_self_eq_false_iff, restrict_eq_false_iff, boxStrong_eq_false_iff]
    refine ⟨fun ⟨⟨u, hu⟩, h⟩ ↦ ⟨.inr h, u, hu, h u hu⟩, ?_⟩
    rintro ⟨h | h, u, hu, hf⟩
    · exact absurd (h u hu) (by simp [hf])
    · exact ⟨⟨u, hu⟩, h⟩

end ThalmannMatticchio2026
