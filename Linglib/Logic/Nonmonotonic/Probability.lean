module

public import Linglib.Logic.Nonmonotonic.Threshold
public import Linglib.Logic.Nonmonotonic.Plausibility
public import Linglib.Logic.Nonmonotonic.Rational
public import Mathlib.Probability.ConditionalProbability

/-!
# Probabilistic consequence

A measure `μ` and a threshold `t` define a consequence relation: `ψ` follows from `φ` when `φ`
has measure zero or the probability of `ψ` conditional on `φ` is at least `t`. Equivalently
`t * μ φ ≤ μ (φ ∩ ψ)`. For a threshold at most one the relation satisfies the family O. The
default consequence of the order `μ` induces on sets is the strict form at threshold one half:
`ψ` follows from `φ` when `φ` has measure zero or `μ (φ ∩ ψᶜ) < μ (φ ∩ ψ)`. At threshold one `ψ`
follows from `φ` when `φ` lies in `ψ` up to a null set, a relation that is rational because it
is monotone in the premise.

Adams reads conditional assertions as demands for high conditional probability. A set of them
probabilistically entails an assertion when for every `ε` there is a `δ` such that every
probability function proper for them that gives each premise at least `1 - δ` gives the
conclusion at least `1 - ε`.

## Main definitions

* `Nonmonotonic.thresholdConsequence`: the consequence relation of a measure at a threshold.

## Main results

* `Nonmonotonic.isSystemO_thresholdConsequence`: the relation satisfies the family O.
* `Nonmonotonic.thresholdConsequence_one_iff`, `Nonmonotonic.isRational_thresholdConsequence_one`:
  at threshold one a consequence follows when the premise lies in it up to a null set, and the
  relation is rational and preserved under strengthening the premise.
* `Nonmonotonic.default_preimage_ge_iff_probably_cond`: the default consequence of the order a
  measure induces is what is probable under the conditioned measure.

## Implementation notes

The measure is finite and every set is measurable, and the threshold is an extended nonnegative
real at most one.

## TODO

* For each threshold strictly between zero and one, a probability function whose relation fails
  And.
* Probabilistic entailment agrees with preferential entailment.

## References

* [adams-1975]
* [hawthorne-makinson-2007]
* [lehmann-magidor-1992]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Nonmonotonic

variable {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (μ : Measure Ω)
  [IsFiniteMeasure μ] (t : ℝ≥0∞) {φ ψ : Set Ω}

/-- The consequence relation of a measure at a threshold: `ψ` follows from `φ` when `φ` has
measure zero or the probability of `ψ` conditional on `φ` is at least the threshold. -/
def thresholdConsequence : Set Ω → Set Ω → Prop :=
  fun φ ψ ↦ μ φ = 0 ∨ t ≤ μ[ψ | φ]

variable {μ t}

theorem thresholdConsequence_iff_mul_le :
    thresholdConsequence μ t φ ψ ↔ t * μ φ ≤ μ (φ ∩ ψ) := by
  rcases eq_or_ne (μ φ) 0 with h0 | h0
  · simp [thresholdConsequence, h0]
  · rw [thresholdConsequence, cond_apply .of_discrete, or_iff_right h0, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (measure_ne_top μ φ))]

omit [IsFiniteMeasure μ] in
private theorem measure_inter_add_inter_compl (s u : Set Ω) : μ (s ∩ u) + μ (s ∩ uᶜ) = μ s :=
  measure_inter_add_sdiff s .of_discrete

/-- The consequence relation of a measure at a threshold at most one satisfies the family O. -/
theorem isSystemO_thresholdConsequence (ht : t ≤ 1) : IsSystemO (thresholdConsequence μ t) where
  refl φ := thresholdConsequence_iff_mul_le.2 <| by
    rw [Set.inter_self]
    exact mul_le_of_le_one_left' ht
  rightWeakening h hψχ := thresholdConsequence_iff_mul_le.2 <|
    (thresholdConsequence_iff_mul_le.1 h).trans (measure_mono (Set.inter_subset_inter_right _ hψχ))
  veryCautiousMonotonicity {φ ψ χ} h := thresholdConsequence_iff_mul_le.2 <|
    calc t * μ (φ ∩ ψ) ≤ t * μ φ := by gcongr; exact Set.inter_subset_left
      _ ≤ μ (φ ∩ (ψ ∩ χ)) := thresholdConsequence_iff_mul_le.1 h
      _ = μ (φ ∩ ψ ∩ χ) := by rw [Set.inter_assoc]
  weakOr {φ ψ χ} h₁ h₂ := thresholdConsequence_iff_mul_le.2 <|
    calc t * μ φ = t * μ (φ ∩ ψ) + t * μ (φ ∩ ψᶜ) := by
          rw [← mul_add, measure_inter_add_inter_compl]
      _ ≤ μ (φ ∩ ψ ∩ χ) + μ (φ ∩ ψᶜ ∩ χ) := add_le_add
          (thresholdConsequence_iff_mul_le.1 h₁) (thresholdConsequence_iff_mul_le.1 h₂)
      _ = μ (φ ∩ χ ∩ ψ) + μ (φ ∩ χ ∩ ψᶜ) := by
          rw [Set.inter_right_comm φ ψ χ, Set.inter_right_comm φ ψᶜ χ]
      _ = μ (φ ∩ χ) := measure_inter_add_inter_compl _ _
  weakAnd {φ ψ χ} h₁ h₂ := thresholdConsequence_iff_mul_le.2 <| by
    have hz : t * μ (φ ∩ χᶜ) = 0 := by
      simpa [Set.inter_assoc] using thresholdConsequence_iff_mul_le.1 h₂
    rcases mul_eq_zero.1 hz with rfl | h0
    · simp
    · calc t * μ φ ≤ μ (φ ∩ ψ) := thresholdConsequence_iff_mul_le.1 h₁
        _ = μ (φ ∩ ψ ∩ χ) + μ (φ ∩ ψ ∩ χᶜ) := (measure_inter_add_inter_compl _ _).symm
        _ = μ (φ ∩ ψ ∩ χ) := by
            have hsub : φ ∩ ψ ∩ χᶜ ⊆ φ ∩ χᶜ := fun x hx ↦ ⟨hx.1.1, hx.2⟩
            rw [measure_mono_null hsub h0, add_zero]
        _ = μ (φ ∩ (ψ ∩ χ)) := by rw [Set.inter_assoc]

/-! ### Threshold one -/

theorem thresholdConsequence_one_iff_measure_sdiff :
    thresholdConsequence μ 1 φ ψ ↔ μ (φ \ ψ) = 0 := by
  rw [thresholdConsequence_iff_mul_le, one_mul, Set.sdiff_eq,
    ← measure_inter_add_inter_compl φ ψ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_zero]⟩
  exact nonpos_iff_eq_zero.1 <|
    (ENNReal.add_le_add_iff_left (measure_ne_top μ (φ ∩ ψ))).1 (by simpa using h)

/-- At threshold one a consequence follows when the premise lies in it up to a null set. -/
theorem thresholdConsequence_one_iff : thresholdConsequence μ 1 φ ψ ↔ φ ≤ᵐ[μ] ψ :=
  thresholdConsequence_one_iff_measure_sdiff.trans ae_subset.symm

/-- At threshold one a consequence of a premise is a consequence of every stronger premise. -/
theorem thresholdConsequence_one_anti {φ' : Set Ω} (hφ : φ' ⊆ φ)
    (h : thresholdConsequence μ 1 φ ψ) : thresholdConsequence μ 1 φ' ψ :=
  thresholdConsequence_one_iff_measure_sdiff.2 <| measure_mono_null
    (Set.sdiff_subset_sdiff_left hφ) (thresholdConsequence_one_iff_measure_sdiff.1 h)

/-- At threshold one the consequence relation of a measure is rational. -/
theorem isRational_thresholdConsequence_one : IsRational (thresholdConsequence μ 1) where
  refl _ := thresholdConsequence_one_iff_measure_sdiff.2 (by simp)
  rightWeakening h hψχ := thresholdConsequence_one_iff_measure_sdiff.2 <| measure_mono_null
    (Set.sdiff_subset_sdiff_right hψχ) (thresholdConsequence_one_iff_measure_sdiff.1 h)
  and h h' := thresholdConsequence_one_iff_measure_sdiff.2 <| by
    rw [Set.sdiff_inter]
    exact measure_union_null (thresholdConsequence_one_iff_measure_sdiff.1 h)
      (thresholdConsequence_one_iff_measure_sdiff.1 h')
  or h h' := thresholdConsequence_one_iff_measure_sdiff.2 <| by
    rw [Set.union_sdiff_distrib]
    exact measure_union_null (thresholdConsequence_one_iff_measure_sdiff.1 h)
      (thresholdConsequence_one_iff_measure_sdiff.1 h')
  cautiousMonotonicity _ h := thresholdConsequence_one_anti Set.inter_subset_left h
  rationalMonotonicity h _ := thresholdConsequence_one_anti Set.inter_subset_left h

/-! ### Default consequence -/

open ComparativeProbability

omit [DiscreteMeasurableSpace Ω] [IsFiniteMeasure μ] in
theorem default_preimage_ge_iff :
    Default (μ ⁻¹'o (· ≥ ·)) φ ψ ↔ μ φ = 0 ∨ μ (φ ∩ ψᶜ) < μ (φ ∩ ψ) := by
  simp only [Default, AsymmRel, Order.Preimage, ge_iff_le, measure_empty, nonpos_iff_eq_zero,
    not_le]
  exact or_congr_right ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩

/-- The default consequences of a premise of positive measure are the sets that are probable
once the measure is conditioned on the premise. -/
theorem default_preimage_ge_iff_probably_cond (hφ : μ φ ≠ 0) :
    Default (μ ⁻¹'o (· ≥ ·)) φ ψ ↔ Probably (μ[|φ] ⁻¹'o (· ≥ ·)) ψ := by
  have h : μ[ψᶜ | φ] < μ[ψ | φ] ↔ μ (φ ∩ ψᶜ) < μ (φ ∩ ψ) := by
    rw [cond_apply .of_discrete, cond_apply .of_discrete]
    exact ENNReal.mul_lt_mul_iff_right (ENNReal.inv_ne_zero.2 (measure_ne_top μ φ))
      (ENNReal.inv_ne_top.2 hφ)
  rw [default_preimage_ge_iff, or_iff_right hφ, ← h]
  simp only [Probably, AsymmRel, Order.Preimage, ge_iff_le, not_le]
  exact ⟨fun h ↦ ⟨h.le, h⟩, And.right⟩
end Nonmonotonic
