module

public import Linglib.Semantics.Aspect.Viewpoint.Basic
public import Linglib.Semantics.Quantifier.Predicative

/-!
# The subinterval property of event predicates

The run times of a predicate of events are closed under subintervals when every subinterval of the
run time of one of its events is the run time of one of its events. States are so: if Alice was
drunk from one to three, she was drunk from one to two, and at each moment between. A predicate
of events that all end when a given durative event ends is not, as no proper part of the building
of a house is the building of a house.

The entailment from the imperfective to the perfective at the same reference time, *Mary was
running* entailing *Mary ran*, asks less: that the run times have the subinterval property at
the moments, each moment of the run time of an event being the run time of one.

Atomic Distributivity is closure under subintervals stated of a quantifier over events and of a
trace on any ordered domain, a degree scale as well as the timeline: the traces the quantifier
applies at form a lower set. The run times of a predicate are closed under subintervals exactly
when its existential quantifier is atomically distributive along the run time.

## Main definitions

* `Aspect.AtomDist`: Atomic Distributivity of a quantifier over events along a trace.

## Main results

* `Aspect.antitone_runTimes_iff_unbounded_le`: the run times are closed under subintervals exactly
  when the non-strict imperfective holds only at them.
* `Aspect.unbounded_le_perfective_iff`: the non-strict imperfective entails the perfective exactly
  when the run times have the subinterval property at the moments.
* `Aspect.exists_unbounded_le_perfective_not_antitone_runTimes`: run times can have the
  subinterval property at the moments without being closed under subintervals.
* `Aspect.antitone_runTimes_iff_atomDist`: closure of the run times under subintervals is the
  Atomic Distributivity of the existential quantifier.

## Implementation notes

* The subinterval property is that of the interval property of run times, at a granularity. No
  separate property of event predicates is defined.
* The viewpoint operators quantify over events of one world, so the entailment is the
  extensional one. The imperfective paradox proper, on which *John was building a house* is true
  though no house is ever built, is the business of the modal progressive.
* A quantifier that applies at no trace is atomically distributive.

## References

* [bennett-partee-1972]
* [dowty-1979]
* [taylor-1977]
* [zhao-2025]
-/

@[expose] public section

namespace Aspect

open Temporal

/-! ### Quantifiers over events -/

section Quantifier

open Quantifier

variable {E α : Type*} [Preorder α] {τ : E → NonemptyInterval α} {V : Quantifier E} {A : Set E}
  {i : NonemptyInterval α}

/-- A quantifier over events is atomically distributive along the trace `τ` when the traces it
applies at form a lower set: whenever it applies to the events with trace `i`, it applies
to the events with trace `i'` for each subinterval `i'` of `i` ([zhao-2025]). -/
def AtomDist (τ : E → NonemptyInterval α) (V : Quantifier E) : Prop :=
  IsLowerSet {i | V {e | τ e = i}}

theorem atomDist_iff :
    AtomDist τ V ↔ ∀ i, V {e | τ e = i} → ∀ i' ≤ i, V {e | τ e = i'} :=
  ⟨fun h _ hi _ hle ↦ h hle hi, fun h _ _ hle hi ↦ h _ hi _ hle⟩

/-- Atomic Distributivity says that the predicative content of the image of the quantifier along
the trace is a lower set. -/
theorem atomDist_iff_isLowerSet_BE : AtomDist τ V ↔ IsLowerSet (BE (V.map τ)) := .rfl

/-- An existential quantifier is atomically distributive when the traces of its restrictor form a
lower set. -/
theorem atomDist_some_iff : AtomDist τ (Det.some A) ↔ IsLowerSet (τ '' A) := by
  rw [atomDist_iff_isLowerSet_BE, map_some, BE_some]

/-- An atomically distributive quantifier that applies at a trace applies at each of its
points. -/
theorem AtomDist.pure (h : AtomDist τ V) (hi : V {e | τ e = i}) {x : α} (hx : x ∈ i) :
    V {e | τ e = .pure x} :=
  h (NonemptyInterval.pure_le_iff.2 hx) hi

/-- A quantifier that applies at no point fails Atomic Distributivity exactly when it applies at
some trace. -/
theorem not_atomDist_iff_of_forall_pure (hV : ∀ x, ¬ V {e | τ e = .pure x}) :
    ¬ AtomDist τ V ↔ ∃ i, V {e | τ e = i} :=
  ⟨fun h ↦ by_contra fun hi ↦ h fun i _ _ hi' ↦ absurd ⟨i, hi'⟩ hi,
    fun ⟨i, hi⟩ h ↦ hV i.fst (h.pure hi ⟨le_rfl, i.fst_le_snd⟩)⟩

/-- A description with an event, none of whose events is at a point, is not atomically
distributive. -/
theorem not_atomDist_some (hne : A.Nonempty) (hA : ∀ e ∈ A, ¬ (τ e).IsPoint) :
    ¬ AtomDist τ (Det.some A) :=
  (not_atomDist_iff_of_forall_pure fun _ ⟨e, he, hτ⟩ ↦ hA e he (hτ ▸ rfl)).2
    (let ⟨e, he⟩ := hne; ⟨τ e, e, he, rfl⟩)

/-- Where the traces of all events form a lower set, a description by a lower set of traces is
atomically distributive. -/
theorem atomDist_some_preimage (hτ : IsLowerSet (Set.range τ)) {S : Set (NonemptyInterval α)}
    (hS : IsLowerSet S) : AtomDist τ (Det.some (τ ⁻¹' S)) := by
  rw [atomDist_some_iff, Set.image_preimage_eq_inter_range]
  exact hS.inter hτ

end Quantifier

open Event (runTimes runTimes_iff runTimes_τ)
open scoped SetRel

variable {W T E : Type*} [LinearOrder T] {τ : E → NonemptyInterval T} {P : E → Prop}
  {t : NonemptyInterval T}

/-! ### Run times closed under subintervals -/

/-- The run times of a predicate are closed under subintervals exactly when every subinterval of
the run time of one of its events is the run time of one of its events. -/
theorem antitone_runTimes_iff :
    Antitone (runTimes τ P) ↔ ∀ e, P e → ∀ t ≤ τ e, ∃ e', τ e' = t ∧ P e' :=
  ⟨fun h _ hP _ ht ↦ h ht (runTimes_τ hP), fun h _ _ hle ⟨e, he, hP⟩ ↦ h e hP _ (he ▸ hle)⟩

/-- The run times of a predicate are closed under subintervals exactly when its existential
quantifier is atomically distributive along the run time. -/
theorem antitone_runTimes_iff_atomDist :
    Antitone (runTimes τ P) ↔ AtomDist τ (Quantifier.Det.some {e | P e}) := by
  rw [atomDist_some_iff, ← Event.setOf_runTimes]
  exact isLowerSet_setOfPred.symm

/-- The run times of a predicate are closed under subintervals exactly when its non-strict
imperfective holds only at them. -/
theorem antitone_runTimes_iff_unbounded_le :
    Antitone (runTimes τ P) ↔ unbounded τ P ≤ runTimes τ P :=
  (unbounded_le_iff.trans le_durative_iff).symm

/-- The predicate of events that end when a durative event ends does not have run times closed
under subintervals, as the building of a house holds of no proper part that lacks the result. -/
theorem not_antitone_runTimes_snd_eq {e : E} (he : (τ e).fst < (τ e).snd) :
    ¬ Antitone (runTimes τ fun e' : E ↦ (τ e').snd = (τ e).snd) := fun h ↦ by
  obtain ⟨e', hτ, hP⟩ := antitone_runTimes_iff.1 h e rfl
    (.pure (τ e).fst) (NonemptyInterval.le_def.2 ⟨le_rfl, he.le⟩)
  rw [hτ] at hP
  exact he.ne hP

/-! ### The imperfective and the perfective -/

/-- The non-strict imperfective entails the perfective at every reference time exactly when the
run times have the subinterval property at the moments: each moment of the run time of an event
of the predicate is the run time of one. -/
theorem unbounded_le_perfective_iff :
    unbounded τ P ≤ perfective τ P ↔ HasSubintervalProperty {s | s.IsPoint} (runTimes τ P) :=
  unbounded_le_iff.trans le_durative_inclusive_iff

/-- Where the run times have the subinterval property at the moments, the imperfective over a
modal domain containing the world of evaluation entails the perfective at the same reference
time. -/
theorem imperfective_le_perfective {P : W → E → Prop} {w : W}
    (h : HasSubintervalProperty {s | s.IsPoint} (runTimes τ (P w)))
    {acc : NonemptyInterval T → SetRel W W} (hw : ∀ t, w ~[acc t] w) :
    imperfective τ acc P w ≤ perfective τ (P w) :=
  fun t ht ↦ unbounded_le_perfective_iff.2 h t (unbounded_of_imperfective (hw t) ht)

/-- Where the run times have the subinterval property at the moments, a predicate in progress
throughout a span holds perfectively at every subinterval of it. -/
theorem unbounded_le_durative_perfective
    (h : HasSubintervalProperty {s | s.IsPoint} (runTimes τ P)) :
    unbounded τ P ≤ durative (perfective τ P) :=
  (durative_diamond_le _).ge.trans (durative_mono (unbounded_le_perfective_iff.2 h))

/-- The entailment from the non-strict imperfective to the perfective does not make the run times
closed under subintervals. The predicate of events that are instantaneous or run from `0` to `2`
validates it, every moment being a run time, and the interval from `0` to `1` is a subinterval of
one of its run times without being one. -/
theorem exists_unbounded_le_perfective_not_antitone_runTimes :
    ∃ P : NonemptyInterval ℤ → Prop,
      unbounded id P ≤ perfective id P ∧ ¬ Antitone (runTimes id P) := by
  refine ⟨fun e ↦ e.IsPoint ∨ e = ⟨⟨0, 2⟩, by decide⟩,
    unbounded_le_perfective_iff.2 (hasSubintervalProperty_isPoint_iff.2
      fun _ _ a _ ↦ ⟨.pure a, rfl, .inl rfl⟩), fun h ↦ ?_⟩
  obtain ⟨e', hτ, hP⟩ := antitone_runTimes_iff.1 h
    ⟨⟨0, 2⟩, by decide⟩ (.inr rfl) ⟨⟨0, 1⟩, by decide⟩
    (NonemptyInterval.le_def.2 ⟨le_rfl, by decide⟩)
  obtain rfl : e' = _ := hτ
  rcases hP with hP | hP
  · exact absurd hP (by decide)
  · exact absurd (congrArg (·.snd) hP) (by decide)

end Aspect
