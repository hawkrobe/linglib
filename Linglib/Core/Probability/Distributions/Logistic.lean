/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Linglib.Core.Probability.CDF

/-!
# The logistic distribution

The standard logistic distribution is the probability measure on `ℝ` whose distribution function is
the sigmoid `σ x = 1 / (1 + exp (-x))`. It is the Stieltjes measure of `Real.sigmoid`, so [its cdf
is the sigmoid](##ProbabilityTheory.cdf_logisticMeasure_eq). Since the sigmoid is continuous,
strictly monotone and satisfies `σ (-x) = 1 - σ x`, the distribution has no atoms, charges every
nonempty open set and is symmetric about `0`. Its quantile function is the logit, which inverts the sigmoid on `(0, 1)` and
is there [the log-odds `log (p / (1 - p))`](##ProbabilityTheory.logit_eq_log).

## Implementation notes

Mathlib's distributions on `ℝ` are families defined by a density with respect to the Lebesgue
measure. This file has the standard member of the logistic family only, defined from its
distribution function; [its density is
`σ x * (1 - σ x)`](##ProbabilityTheory.logisticMeasure_eq_withDensity).
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The standard logistic distribution, the probability measure whose distribution function is the
sigmoid. -/
noncomputable def logisticMeasure : Measure ℝ :=
  StieltjesFunction.measure
    ⟨Real.sigmoid, Real.sigmoid_monotone, fun _ ↦ continuous_sigmoid.continuousWithinAt⟩

instance : IsProbabilityMeasure logisticMeasure :=
  StieltjesFunction.isProbabilityMeasure _ Real.tendsto_sigmoid_atBot Real.tendsto_sigmoid_atTop

theorem coe_cdf_logisticMeasure : ⇑(cdf logisticMeasure) = Real.sigmoid :=
  congrArg (⇑) <|
    cdf_measure_stieltjesFunction _ Real.tendsto_sigmoid_atBot Real.tendsto_sigmoid_atTop

theorem cdf_logisticMeasure_eq (x : ℝ) : cdf logisticMeasure x = Real.sigmoid x :=
  congrFun coe_cdf_logisticMeasure x

instance : NullSingletonClass logisticMeasure :=
  (continuous_cdf_iff _).1 <| coe_cdf_logisticMeasure ▸ continuous_sigmoid

instance : logisticMeasure.IsOpenPosMeasure :=
  (strictMono_cdf_iff _).1 <| coe_cdf_logisticMeasure ▸ Real.sigmoid_strictMono

instance : logisticMeasure.IsNegInvariant :=
  (isNegInvariant_iff_cdf_neg _).2 fun x ↦ by
    simp only [cdf_logisticMeasure_eq, Real.sigmoid_neg]

/-- The standard logistic distribution has density `σ x * (1 - σ x)`. -/
theorem logisticMeasure_eq_withDensity :
    logisticMeasure =
      volume.withDensity fun x ↦ ENNReal.ofReal (Real.sigmoid x * (1 - Real.sigmoid x)) := by
  have hf : (0 : ℝ → ℝ) ≤ fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x) := fun x ↦
    mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.2 (Real.sigmoid_le_one x))
  have := isProbabilityMeasure_withDensity_of_hasDerivAt Real.hasDerivAt_sigmoid hf
    Real.tendsto_sigmoid_atBot Real.tendsto_sigmoid_atTop
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_logisticMeasure_eq, cdf_withDensity_of_hasDerivAt Real.hasDerivAt_sigmoid hf
    Real.tendsto_sigmoid_atBot Real.tendsto_sigmoid_atTop]

/-! ### The logit -/

/-- The logit `σ⁻¹`, the quantile function of the standard logistic distribution. It is `0` outside
`(0, 1)`. -/
noncomputable def logit (p : ℝ) : ℝ :=
  quantile logisticMeasure p

@[simp]
theorem logit_sigmoid (x : ℝ) : logit (Real.sigmoid x) = x := by
  rw [← cdf_logisticMeasure_eq, logit, quantile_cdf]

theorem sigmoid_logit {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : Real.sigmoid (logit p) = p := by
  rw [← cdf_logisticMeasure_eq, logit, cdf_quantile _ hp]

/-- On `(0, 1)` the logit is the log-odds. -/
theorem logit_eq_log {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : logit p = Real.log (p / (1 - p)) := by
  obtain ⟨x, rfl⟩ : p ∈ Set.range Real.sigmoid := Real.range_sigmoid ▸ hp
  rw [logit_sigmoid, ← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg,
    div_mul_cancel_left₀ (Real.sigmoid_pos x).ne', ← Real.exp_neg, neg_neg, Real.log_exp]

end ProbabilityTheory
