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
* `Nonmonotonic.Selection.select_subset_iff_cond_compl_eq_zero`: holding of every selected case
  is having exceptions of probability zero among them.

## Implementation notes

* A coherent family that gives each nonempty set positive mass is, up to normalization, a
  conditional probability space in the sense of [renyi-1956] in which every nonempty set is a
  condition, a Popper space in the terminology of [van-fraassen-1976], and on a finite set a
  conditional probability system of [myerson-1986]. The coherence condition is their product
  rule, and applied to a set and itself it makes each measure a probability measure on its set.
* The selection of such a family satisfies the intersection condition of [arrow-1959], and a
  selection with that condition and a selected case in every nonempty set is, by [spohn-1988],
  the selection of a well-ordered partition. The measure-level counterparts are the
  representations of a conditional probability space by an ordered family of measures in
  [renyi-1956] and [van-fraassen-1976].
* On a finite set of cases such a family is a list of probability measures with disjoint
  supports, consulted in order, which [blume-brandenburger-dekel-1991] call a lexicographic
  conditional probability system and derive from an agent's preferences over acts.
* The cases are countable and every set is measurable, so that a set of positive mass has a case
  of positive mass. The ranking is well-founded because every set of cases is a condition; the
  ordered family of [renyi-1956] is not well-founded in general.
* The ordering that [arrow-1959] derives ranks the chosen cases greatest, where the selected
  cases here are the minimal ones.

## References

* [renyi-1956]
* [van-fraassen-1976]
* [myerson-1986]
* [blume-brandenburger-dekel-1991]
* [spohn-1988]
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

/-- When every case has positive measure, a set holds of every selected case exactly when its
complement has conditional probability zero among them. -/
theorem select_subset_iff_cond_compl_eq_zero (N : Selection X) {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : ∀ x, μ {x} ≠ 0) {R S : Set X} :
    N.select R ⊆ S ↔ μ[Sᶜ | N.select R] = 0 := by
  rw [cond_apply_eq_zero_iff .of_discrete, compl_compl, ae_subset]
  refine ⟨fun h ↦ by rw [sdiff_eq_empty.2 h, measure_empty], fun h x hx ↦ by_contra fun hxS ↦ ?_⟩
  have hx' : {x} ⊆ N.select R \ S := singleton_subset_iff.2 ⟨hx, hxS⟩
  exact hμ x (measure_mono_null hx' h)

end Nonmonotonic.Selection
