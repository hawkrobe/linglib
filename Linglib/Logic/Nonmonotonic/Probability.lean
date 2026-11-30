module

public import Linglib.Logic.Nonmonotonic.Threshold
public import Mathlib.Probability.ConditionalProbability

/-!
# Probabilistic consequence

A measure `μ` and a threshold `t` define a consequence relation: `ψ` follows from `φ` when `φ`
has measure zero or the probability of `ψ` conditional on `φ` is at least `t`. Equivalently
`t * μ φ ≤ μ (φ ∩ ψ)`. For a threshold at most one the relation satisfies the family O.

Adams reads conditional assertions as demands for high conditional probability. A set of them
probabilistically entails an assertion when for every `ε` there is a `δ` such that every
probability function proper for them that gives each premise at least `1 - δ` gives the
conclusion at least `1 - ε`.

## Main definitions

* `Nonmonotonic.thresholdConsequence`: the consequence relation of a measure at a threshold.

## Main results

* `Nonmonotonic.isSystemO_thresholdConsequence`: the relation satisfies the family O.

## Implementation notes

The measure is finite and every set is measurable, and the threshold is an extended nonnegative
real at most one.

## TODO

* For each threshold strictly between zero and one, a probability function whose relation fails
  And.
* At threshold one the relation is preferential.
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

end Nonmonotonic
