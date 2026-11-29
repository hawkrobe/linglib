module

public import Linglib.Logic.Nonmonotonic.Selection
public import Linglib.Core.Probability.ConditionalProbability

/-!
# The selection of a family of measures

A family of measures `κ : Set X → Measure X`, one for each set of cases, gives a selection: the
cases of `R` to which `κ R` gives positive mass. When the family comes from conditioning a single
measure `μ`, `κ R = μ[|R]`, the selection is that of a fixed set, the cases of positive measure,
and so is monotone. A family can also give mass to sets that a single measure would leave null.
When such a family conditions coherently, `κ (R ∩ B) = (κ R)[|B]` whenever `κ R B ≠ 0`, and
gives each nonempty set positive mass, its selection is that of a well-founded total preorder:
the selected cases of a set are its minimal ones.

## Main definitions

* `Nonmonotonic.Selection.ofMeasures`: the cases of positive mass under a family of measures.

## Main results

* `Nonmonotonic.Selection.ofMeasures_cond`: one conditioned measure selects the cases in a fixed
  set.
* `Nonmonotonic.Selection.exists_ofMeasures_eq_minimals`: a coherent family selects the minimal
  cases of a ranking.

## Implementation notes

The cases are countable and every set is measurable, so that a set of positive mass has a case of
positive mass. The coherence condition is the product rule of conditional probability, and on
selections it is the intersection condition of [arrow-1959].

## References

* [arrow-1959]
* [kraus-lehmann-magidor-1990]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Nonmonotonic.Selection

variable {X : Type*} [MeasurableSpace X]

/-- The selection of a family of measures, one for each set of cases, selects the cases of a set
to which its measure gives positive mass. -/
def ofMeasures (κ : Set X → Measure X) : Selection X :=
  ⟨fun R ↦ {x ∈ R | κ R {x} ≠ 0}, fun _ ↦ sep_subset _ _⟩

variable [DiscreteMeasurableSpace X]

/-- Conditioning one measure selects the cases of positive measure in each set, the selection of
a fixed set. -/
theorem ofMeasures_cond (μ : Measure X) [IsFiniteMeasure μ] :
    ofMeasures (fun R ↦ μ[|R]) = restrict {x | μ {x} ≠ 0} := by
  refine Selection.ext (funext fun R ↦ Set.ext fun x ↦ ?_)
  simp only [ofMeasures, restrict_select, mem_ofPred_eq, mem_inter_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨?_, hx⟩, fun ⟨h, hx⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [cond_apply .of_discrete, inter_eq_right.2 (singleton_subset_iff.2 hx)] at h
    exact (mul_ne_zero_iff.1 h).2
  · rw [cond_apply .of_discrete, inter_eq_right.2 (singleton_subset_iff.2 hx)]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) h

/-- A family of measures that conditions coherently, each giving its set positive mass, selects
the minimal cases of a well-founded total preorder. -/
theorem exists_ofMeasures_eq_minimals [Countable X] (κ : Set X → Measure X)
    [∀ R, IsFiniteMeasure (κ R)] (hne : ∀ R : Set X, R.Nonempty → κ R R ≠ 0)
    (hcoh : ∀ R B : Set X, κ R B ≠ 0 → κ (R ∩ B) = (κ R)[|B]) :
    ∃ p : Preorder X, Std.Total p.le ∧ WellFounded p.lt ∧ ofMeasures κ = minimals p := by
  refine (exists_eq_minimals_iff_forall_inter _).2 ⟨fun R hR ↦ ?_, fun R B ⟨x, ⟨hxR, hx⟩, hxB⟩ ↦ ?_⟩
  · by_contra hemp
    have h0 : κ R (⋃ x ∈ R, {x}) = 0 := (measure_biUnion_null_iff R.to_countable).2
      fun x hx ↦ by_contra fun h ↦ hemp ⟨x, hx, h⟩
    rw [biUnion_of_singleton] at h0
    exact hne R hR h0
  · have hB : κ R B ≠ 0 := fun h0 ↦ hx (measure_mono_null (singleton_subset_iff.2 hxB) h0)
    ext y
    simp only [ofMeasures, mem_ofPred_eq, mem_inter_iff, hcoh R B hB, cond_apply .of_discrete]
    refine ⟨fun ⟨⟨hyR, hyB⟩, h⟩ ↦ ⟨⟨hyR, ?_⟩, hyB⟩, fun ⟨⟨hyR, h⟩, hyB⟩ ↦ ⟨⟨hyR, hyB⟩, ?_⟩⟩
    · rw [inter_eq_right.2 (singleton_subset_iff.2 hyB)] at h
      exact (mul_ne_zero_iff.1 h).2
    · rw [inter_eq_right.2 (singleton_subset_iff.2 hyB)]
      exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) h

end Nonmonotonic.Selection
