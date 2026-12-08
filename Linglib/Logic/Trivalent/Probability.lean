/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Proposition
public import Mathlib.Probability.ConditionalProbability

/-!
# Probability of a trivalent proposition

The probability of a trivalent proposition `p` under a measure `μ` is the weight of its truth
among the worlds where it is defined, `μ (posExt p) / μ (gapExt p)ᶜ`, and is `1` when `p` is
almost surely undefined. Where the set of worlds at which `p` is defined is measurable and not
null, this is the conditional probability `μ[posExt p | (gapExt p)ᶜ]` of truth given definedness.
The probability of the conditional event of `B` on `A` is therefore `μ[B | A]`, the thesis of
Adams that a conditional is as probable as its consequent given its antecedent.

## Main definitions

* `Trivalent.prob`: the probability of a trivalent proposition under a measure.

## Main results

* `Trivalent.prob_eq_one_iff`: under a finite measure a proposition has probability one exactly
  when it is almost surely not false.
* `Trivalent.prob_condEvent`: the probability of a conditional event is the conditional
  probability of its content on its condition.
* `Trivalent.prob_compl`: a proposition that is not almost surely undefined and its negation have
  probabilities that sum to one.

## Implementation notes

The definition is the ratio of two measures, not `ProbabilityTheory.cond`, so that the results
which need no measurability carry no such hypothesis; `Trivalent.prob_eq_cond` states the
agreement.

## References

* [de-finetti-1936]
* [egre-rossi-sprenger-2026b]
-/

@[expose] public section

namespace Trivalent

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {W : Type*} [MeasurableSpace W] (μ : Measure W) (p : W → Trivalent)

open Classical in
/-- The probability of a trivalent proposition is the measure of the worlds where it is true over
the measure of the worlds where it is defined, and one if it is almost surely undefined. -/
noncomputable def prob : ℝ≥0∞ :=
  if μ (gapExt p)ᶜ = 0 then 1 else μ (posExt p) / μ (gapExt p)ᶜ

variable {μ p}

theorem prob_of_measure_eq_zero (h : μ (gapExt p)ᶜ = 0) : prob μ p = 1 := ite_eq_left h

theorem prob_of_measure_ne_zero (h : μ (gapExt p)ᶜ ≠ 0) :
    prob μ p = μ (posExt p) / μ (gapExt p)ᶜ :=
  ite_eq_right h

/-- The probability of a proposition is the conditional probability that it is true given that it
is defined. -/
theorem prob_eq_cond (hm : MeasurableSet (gapExt p)ᶜ) (h : μ (gapExt p)ᶜ ≠ 0) :
    prob μ p = μ[posExt p | (gapExt p)ᶜ] := by
  rw [prob_of_measure_ne_zero h, cond_apply hm,
    Set.inter_eq_self_of_subset_right (posExt_subset_compl_gapExt p), ENNReal.div_eq_inv_mul]

theorem prob_le_one : prob μ p ≤ 1 := by
  by_cases h : μ (gapExt p)ᶜ = 0
  · rw [prob_of_measure_eq_zero h]
  · rw [prob_of_measure_ne_zero h]
    exact ENNReal.div_le_of_le_mul
      (by rw [one_mul]; exact measure_mono (posExt_subset_compl_gapExt p))

theorem prob_eq_zero (h₀ : μ (posExt p) = 0) (h : μ (gapExt p)ᶜ ≠ 0) : prob μ p = 0 := by
  rw [prob_of_measure_ne_zero h, h₀, ENNReal.zero_div]

theorem prob_eq_one_of_measure_negExt_eq_zero [IsFiniteMeasure μ] (h : μ (negExt p) = 0) :
    prob μ p = 1 := by
  by_cases hD : μ (gapExt p)ᶜ = 0
  · exact prob_of_measure_eq_zero hD
  · have he : μ (gapExt p)ᶜ = μ (posExt p) :=
      le_antisymm (by
        rw [← posExt_union_negExt]
        exact (measure_union_le _ _).trans (by rw [h, add_zero]))
        (measure_mono (posExt_subset_compl_gapExt p))
    rw [prob_of_measure_ne_zero hD, ← he, ENNReal.div_self hD (measure_ne_top _ _)]

/-- Under a finite measure a proposition has probability one exactly when it is almost surely not
false. -/
theorem prob_eq_one_iff [IsFiniteMeasure μ] (hm : MeasurableSet (negExt p)) :
    prob μ p = 1 ↔ μ (negExt p) = 0 := by
  refine ⟨fun h ↦ ?_, prob_eq_one_of_measure_negExt_eq_zero⟩
  by_cases hD : μ (gapExt p)ᶜ = 0
  · exact measure_mono_null (negExt_subset_compl_gapExt p) hD
  · rw [prob_of_measure_ne_zero hD, ENNReal.div_eq_one_iff hD (measure_ne_top _ _),
      ← posExt_union_negExt, measure_union (disjoint_posExt_negExt p) hm] at h
    exact (ENNReal.add_right_inj (measure_ne_top μ (posExt p))).1 (by rw [add_zero]; exact h.symm)

/-- A proposition that is not almost surely undefined and its negation have probabilities that
sum to one. -/
theorem prob_compl [IsFiniteMeasure μ] (hm : MeasurableSet (negExt p)) (h : μ (gapExt p)ᶜ ≠ 0) :
    prob μ pᶜ = 1 - prob μ p := by
  have hg : gapExt pᶜ = gapExt p := by ext w; simp [gapExt]
  have hn : posExt pᶜ = negExt p := by ext w; simp [posExt, negExt]
  refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one) ?_
  rw [prob_of_measure_ne_zero h, prob_of_measure_ne_zero (hg ▸ h), hg, hn, ← ENNReal.add_div,
    add_comm, ← measure_union (disjoint_posExt_negExt p) hm, posExt_union_negExt,
    ENNReal.div_self h (measure_ne_top _ _)]

open Classical in
/-- The probability of the conditional event of `B` on `A` is the conditional probability of `B`
given `A`. -/
theorem prob_condEvent {A B : Set W} (hA : MeasurableSet A) (h : μ A ≠ 0) :
    prob μ (condEvent (· ∈ A) (· ∈ B)) = μ[B | A] := by
  have hg : (gapExt (condEvent (· ∈ A) (· ∈ B)))ᶜ = A := by ext w; simp
  rw [prob_of_measure_ne_zero (hg.symm ▸ h), hg, posExt_condEvent, cond_apply hA,
    ENNReal.div_eq_inv_mul]
  rfl

end Trivalent
