module

public import Linglib.Logic.Modal.Index.Basic
public import Linglib.Logic.Temporal.IntervalAlgebra.Composition
public import Linglib.Logic.Temporal.IntervalProperty
public import Linglib.Semantics.Aspect.Viewpoint.Defs
public import Linglib.Semantics.Denotation
public import Linglib.Semantics.Events.RunTimes

/-!
# Viewpoint aspect

A viewpoint relates the topic time to the situation time. The relations in which one interval may
stand to another are the elements of the interval algebra, and a viewpoint denotes one of them, as
a tense denotes an element of the point algebra. The viewpoint operator along an element takes a
predicate of events to an interval property: it holds at a topic time to which the run time of
some event of the predicate stands in one of the relations of the element. It is possibility along
the relation of the element, applied to the run times of the predicate. On dense time without
endpoints, possibility along a second element over a viewpoint operator is the viewpoint operator
along the product of the two, so a relative tense over an aspect composes as their elements do.

The perfective is the operator along containment of the run time in the topic time, and the
non-strict imperfective the operator along the converse. Klein's imperfective has the topic time
properly within the run time, and entails the non-strict one. The modal imperfective is necessity
along a step to an accessible world over the non-strict imperfective within a world, so an event
in progress need not be completed. The perfective is closed under superintervals and the two
imperfectives under subintervals.

## Main definitions

* `Aspect.ViewpointType.denote`: the element of the interval algebra that a viewpoint denotes,
  written `⟦v⟧`.
* `Aspect.viewpoint`: the viewpoint operator along an element of the interval algebra.
* `Aspect.perfective`, `Aspect.unbounded`: the perfective and the non-strict imperfective.
* `Aspect.imperfective`: the modal imperfective.

## Main results

* `Aspect.viewpoint_perfective`, `Aspect.unbounded_eq_viewpoint`: the perfective and the non-strict
  imperfective are the viewpoint operators along containment and its converse.
* `Aspect.diamond_toSetRel_viewpoint`: possibility along an element over a viewpoint operator is
  the viewpoint operator along the product.
* `Aspect.viewpoint_imperfective_le_unbounded`: Klein's imperfective entails the non-strict one.
* `Aspect.unbounded_le_iff`: the non-strict imperfective entails an interval property exactly when
  the run times entail its durative reading.
* `Aspect.imperfective_iff_box_unbounded`, `Aspect.imperfective_id`: the modal imperfective is
  necessity of the non-strict one, and is the non-strict one over the world of evaluation alone.

## Implementation notes

* An element of the interval algebra says how the interval an operator introduces stands to the
  reference interval, as the element a tense denotes says how the time it introduces stands to
  the evaluation time. Klein states the relations in the converse order, the topic time first.
* The inventory of viewpoints is Klein's. An account with other relations maps its own heads into
  the interval algebra and applies the same operator.
* Only the modal imperfective reads the world; a predicate with a world argument is applied to
  it.
* The accessibility relation of the imperfective depends on the reference interval: Ferreira's
  best worlds of a circumstantial base, Deo's inertia histories, or the language-specific modal
  bases of Arregui, Rivero and Salanova.

## References

* [klein-1994]
* [pancheva-2003]
* [ferreira-2016]
* [deo-2009]
* [arregui-rivero-salanova-2014]
-/

@[expose] public section

namespace Aspect

open ModalLogic IntervalAlgebra Temporal
open NonemptyInterval (Relation relation)
open scoped SetRel Denotes

/-! ### The relations of the viewpoints -/

/-- A viewpoint denotes the relations in which the situation time may stand to the topic time:
properly around it for the imperfective, within it for the perfective, before it for the perfect
and after it for the prospective. -/
def ViewpointType.denote : ViewpointType → IntervalAlgebra
  | .imperfective => IntervalAlgebra.lt⁻¹
  | .perfective => IntervalAlgebra.le
  | .perfect => IntervalAlgebra.precedes
  | .prospective => IntervalAlgebra.precedes⁻¹

instance : Denotes ViewpointType IntervalAlgebra := ⟨ViewpointType.denote⟩

theorem ViewpointType.denote_imperfective :
    ⟦ViewpointType.imperfective⟧ = IntervalAlgebra.lt⁻¹ := rfl

theorem ViewpointType.denote_perfective : ⟦ViewpointType.perfective⟧ = IntervalAlgebra.le := rfl

theorem ViewpointType.denote_perfect : ⟦ViewpointType.perfect⟧ = IntervalAlgebra.precedes := rfl

theorem ViewpointType.denote_prospective :
    ⟦ViewpointType.prospective⟧ = IntervalAlgebra.precedes⁻¹ := rfl

section Relation

variable {T : Type*} [LinearOrder T] {tt tsit : NonemptyInterval T}

@[simp] theorem ViewpointType.relation_mem_imperfective :
    relation tsit tt ∈ ⟦ViewpointType.imperfective⟧ ↔ tt < tsit := by
  simp [denote_imperfective]

@[simp] theorem ViewpointType.relation_mem_perfective :
    relation tsit tt ∈ ⟦ViewpointType.perfective⟧ ↔ tsit ≤ tt := by
  simp [denote_perfective]

@[simp] theorem ViewpointType.relation_mem_perfect :
    relation tsit tt ∈ ⟦ViewpointType.perfect⟧ ↔ tsit.Precedes tt := by
  simp [denote_perfect]

@[simp] theorem ViewpointType.relation_mem_prospective :
    relation tsit tt ∈ ⟦ViewpointType.prospective⟧ ↔ tt.Precedes tsit := by
  simp [denote_prospective]

end Relation

open Event (runTimes runTimes_iff runTimes_τ runTimes_mono diamond_runTimes_iff)

variable {T : Type*} [LinearOrder T] {W E : Type*} {τ : E → NonemptyInterval T}
  {P P' : E → Prop} {p q : NonemptyInterval T → Prop} {s t : NonemptyInterval T}

/-! ### The viewpoint operator -/

/-- The viewpoint operator along an element of the interval algebra holds at a topic time to
which the run time of some event of the predicate stands in one of the relations of the
element. -/
def viewpoint (C : IntervalAlgebra) (τ : E → NonemptyInterval T) (P : E → Prop) :
    NonemptyInterval T → Prop :=
  ◇[toSetRel C] (runTimes τ P)

theorem viewpoint_iff {C : IntervalAlgebra} :
    viewpoint C τ P t ↔ ∃ e, relation (τ e) t ∈ C ∧ P e := by
  simp [viewpoint, diamond_runTimes_iff]

/-- On dense time without endpoints, possibility along one element of the interval algebra over
the viewpoint operator along another is the viewpoint operator along their product. -/
theorem diamond_toSetRel_viewpoint [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T]
    (C D : IntervalAlgebra) : ◇[toSetRel D] (viewpoint C τ P) = viewpoint (D * C) τ P := by
  rw [viewpoint, viewpoint, ← diamond_comp, toSetRel_mul]

/-- The perfective holds where the run time of an event of the predicate lies within the
reference time. -/
def perfective (τ : E → NonemptyInterval T) (P : E → Prop) : NonemptyInterval T → Prop :=
  inclusive (runTimes τ P)

/-- The non-strict imperfective, (7b) of [pancheva-2003], holds where the reference time lies
within the run time of an event of the predicate. -/
def unbounded (τ : E → NonemptyInterval T) (P : E → Prop) : NonemptyInterval T → Prop :=
  ◇[{x : NonemptyInterval T × NonemptyInterval T | x.fst ≤ x.snd}] (runTimes τ P)

/-- The imperfective holds at a reference interval `t` in `w` when, in every world accessible
from `w` along `acc t`, `t` lies within the run time of an event of the predicate. The event need
not be actual, so an event in progress need never be completed. It is necessity along the modal
step of `acc` over possibility along the step, within a world, from a reference interval to the
events whose run time contains it. -/
def imperfective (τ : E → NonemptyInterval T) (acc : NonemptyInterval T → SetRel W W)
    (P : W → E → Prop) (w : W) :
    NonemptyInterval T → Prop :=
  fun t ↦ □[Index.modal acc]
    (◇[Index.inWorld fun _ ↦ {x : NonemptyInterval T × E | x.fst ≤ τ x.snd}]
      fun ⟨v, e⟩ ↦ P v e) ⟨w, t⟩

theorem perfective_iff : perfective τ P t ↔ ∃ e, τ e ≤ t ∧ P e := by
  simp [perfective, inclusive, diamond_runTimes_iff]

theorem unbounded_iff : unbounded τ P t ↔ ∃ e, t ≤ τ e ∧ P e := by
  simp [unbounded, diamond_runTimes_iff]

theorem viewpoint_prospective_iff :
    viewpoint ⟦ViewpointType.prospective⟧ τ P t ↔ ∃ e, t.Precedes (τ e) ∧ P e := by
  simp [viewpoint_iff]

theorem imperfective_iff {acc : NonemptyInterval T → SetRel W W} {P : W → E → Prop} {w : W} :
    imperfective τ acc P w t ↔ ∀ v, w ~[acc t] v → ∃ e, t ≤ τ e ∧ P v e :=
  Index.box_modal.trans <| forall₂_congr fun _ _ ↦ Index.diamond_inWorld

/-- The imperfective is necessity, along the accessibility at the reference interval, of the
non-strict imperfective. -/
theorem imperfective_iff_box_unbounded {acc : NonemptyInterval T → SetRel W W}
    {P : W → E → Prop} {w : W} :
    imperfective τ acc P w t ↔ □[acc t] (fun v ↦ unbounded τ (P v) t) w :=
  imperfective_iff.trans (forall₂_congr fun _ _ ↦ unbounded_iff.symm)

/-- The perfective is the viewpoint operator along containment of the run time in the topic
time. -/
theorem viewpoint_perfective : viewpoint ⟦ViewpointType.perfective⟧ τ P = perfective τ P := by
  ext t; simp [viewpoint_iff, perfective_iff]

/-- The non-strict imperfective is the viewpoint operator along containment of the topic time in
the run time. -/
theorem unbounded_eq_viewpoint : unbounded τ P = viewpoint IntervalAlgebra.le⁻¹ τ P := by
  ext t; simp [viewpoint_iff, unbounded_iff]

theorem viewpoint_imperfective_iff :
    viewpoint ⟦ViewpointType.imperfective⟧ τ P t ↔ ∃ e, t < τ e ∧ P e := by
  simp [viewpoint_iff]

/-- Klein's imperfective, the topic time properly within the run time, entails the non-strict
one. -/
theorem viewpoint_imperfective_le_unbounded :
    viewpoint ⟦ViewpointType.imperfective⟧ τ P ≤ unbounded τ P :=
  fun _ h ↦ let ⟨e, hlt, hP⟩ := viewpoint_imperfective_iff.1 h; unbounded_iff.2 ⟨e, hlt.le, hP⟩

/-- The perfective is closed under superintervals. -/
theorem monotone_perfective (P : E → Prop) : Monotone (perfective τ P) := monotone_inclusive _

/-- The non-strict imperfective is closed under subintervals. -/
theorem antitone_unbounded (P : E → Prop) : Antitone (unbounded τ P) :=
  antitone_diamond_le _

/-- Klein's imperfective is closed under subintervals. -/
theorem antitone_viewpoint_imperfective (P : E → Prop) :
    Antitone (viewpoint ⟦ViewpointType.imperfective⟧ τ P) :=
  fun _ _ hle h ↦ let ⟨e, he, hP⟩ := viewpoint_imperfective_iff.1 h
    viewpoint_imperfective_iff.2 ⟨e, hle.trans_lt he, hP⟩

/-- The non-strict imperfective entails an interval property exactly when the run times entail
its durative reading. -/
theorem unbounded_le_iff : unbounded τ P ≤ q ↔ runTimes τ P ≤ durative q :=
  gc_diamond_le_durative _ _

/-- Over the world of evaluation alone, the imperfective is the extensional one, the reference
interval within the run time of an actual event of the predicate. -/
@[simp] theorem imperfective_id (P : W → E → Prop) (w : W) :
    imperfective τ (fun _ ↦ SetRel.id) P w = unbounded τ (P w) := by
  ext t; simp [imperfective_iff_box_unbounded, box_id]

/-- Where the world of evaluation is accessible, the imperfective requires an actual event of the
predicate in progress. -/
theorem unbounded_of_imperfective {acc : NonemptyInterval T → SetRel W W} {P : W → E → Prop} {w : W}
    (hw : w ~[acc t] w) (h : imperfective τ acc P w t) : unbounded τ (P w) t :=
  imperfective_iff_box_unbounded.1 h w hw

/-- The perfective holds at a moment exactly when the moment is the run time of an event of the
predicate. -/
theorem perfective_pure_iff {a : T} : perfective τ P (.pure a) ↔ ∃ e, τ e = .pure a ∧ P e := by
  rw [perfective_iff]
  refine exists_congr fun e ↦ and_congr_left fun _ ↦ ⟨fun hle ↦ ?_, fun h ↦ h.le⟩
  obtain ⟨h₁, h₂⟩ := NonemptyInterval.le_def.1 hle
  exact NonemptyInterval.ext (Prod.ext (((τ e).fst_le_snd.trans h₂).antisymm h₁)
    (h₂.antisymm (h₁.trans (τ e).fst_le_snd)))

/-- The perfective holds throughout an interval exactly when every moment of it is the run time
of an event of the predicate. -/
theorem durative_perfective_iff :
    durative (perfective τ P) t ↔ ∀ a ∈ t, ∃ e, τ e = .pure a ∧ P e := by
  simp only [durative_iff_of_monotone (monotone_perfective P), perfective_pure_iff]

/-- Some subinterval of the reference interval lies within a run time exactly when a run time
overlaps the reference interval. -/
theorem inclusive_unbounded_iff : inclusive (unbounded τ P) t ↔ ∃ e, (τ e).Overlaps t ∧ P e := by
  rw [inclusive_iff]
  constructor
  · rintro ⟨j, hj, hu⟩
    obtain ⟨e, he, hP⟩ := unbounded_iff.1 hu
    obtain ⟨hj₁, hj₂⟩ := NonemptyInterval.le_def.1 hj
    obtain ⟨he₁, he₂⟩ := NonemptyInterval.le_def.1 he
    exact ⟨e, ⟨(he₁.trans j.fst_le_snd).trans hj₂, (hj₁.trans j.fst_le_snd).trans he₂⟩, hP⟩
  · rintro ⟨e, ⟨h₁, h₂⟩, hP⟩
    refine ⟨⟨(max (τ e).fst t.fst, min (τ e).snd t.snd), ?_⟩, ?_, unbounded_iff.2 ⟨e, ?_, hP⟩⟩
    · exact max_le (le_min (τ e).fst_le_snd h₁) (le_min h₂ t.fst_le_snd)
    · exact NonemptyInterval.le_def.2 ⟨le_max_right _ _, min_le_right _ _⟩
    · exact NonemptyInterval.le_def.2 ⟨le_max_left _ _, min_le_left _ _⟩

end Aspect
