/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Probability.Kernel.Composition.Lemmas
public import Linglib.Core.Probability.Moments.Covariance
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Posterior

/-!
# Bayes' rule at an atom

Mathlib characterizes the posterior kernel `κ†μ` through the joint law,
`(κ ∘ₘ μ) ⊗ₘ κ†μ = (μ ⊗ₘ κ).map Prod.swap`, and so only almost everywhere. Evaluated on a
rectangle `{x} ×ˢ t`, that identity reads `(κ ∘ₘ μ) {x} * (κ†μ) x t = ∫⁻ ω in t, κ ω {x} ∂μ`, at
every observation `x` and with no hypothesis. At an observation of positive mass the posterior is
therefore determined: it is the prior reweighted by the likelihood of the observation and
normalized, `(κ†μ) x = ((κ ∘ₘ μ) {x})⁻¹ • μ.withDensity (fun ω ↦ κ ω {x})`. This is Bayes' rule
with no Radon–Nikodym derivative. A likelihood that is one positive constant on a set of states and
zero off it conditions the prior on the set; a deterministic observation and an uninformative one
are the two extreme cases.

On a finite space of states, the posterior expectation of a statistic compares with its prior
expectation as the statistic's covariance with the likelihood, which is Chebyshev's integral
inequality. Drawing a state from the posterior given an observation of a state drawn from the prior
leaves the prior invariant.

## Main statements

* `ProbabilityTheory.comp_mul_posterior_apply`:
  `(κ ∘ₘ μ) {x} * (κ†μ) x t = ∫⁻ ω in t, κ ω {x} ∂μ`.
* `ProbabilityTheory.posterior_apply_eq_smul_withDensity`: at an observation of positive mass,
  `(κ†μ) x = ((κ ∘ₘ μ) {x})⁻¹ • μ.withDensity (fun ω ↦ κ ω {x})`.
* `ProbabilityTheory.posterior_apply_singleton`: `(κ†μ) x {ω} = μ {ω} * κ ω {x} / (κ ∘ₘ μ) {x}`.
* `ProbabilityTheory.posterior_apply_eq_cond`: if the likelihood of `x` is a positive constant on
  `s` and zero off it, `(κ†μ) x = μ[|s]`.
* `ProbabilityTheory.posterior_deterministic_eq_cond`, `ProbabilityTheory.posterior_apply_eq_self`:
  a deterministic observation conditions the prior on its fibre, and an observation with a constant
  likelihood leaves the prior as it was.
* `ProbabilityTheory.integral_le_integral_posterior`: conditioning on an observation raises the
  expectation of a statistic that monovaries with the observation's likelihood on the states of
  positive prior mass.
* `ProbabilityTheory.invariant_posterior_comp`, `ProbabilityTheory.invariant_comp_posterior`,
  `ProbabilityTheory.invariant_id_prod_comp_prodMkLeft_posterior`: the chains that alternate the
  likelihood and the posterior leave the prior, the prior predictive and the joint invariant.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧}

/-! ### Bayes' rule at an atom -/

section Atom

variable [MeasurableSingletonClass 𝓧] [StandardBorelSpace Ω] [Nonempty Ω]
  (κ : Kernel Ω 𝓧) (μ : Measure Ω) [IsFiniteMeasure μ] [IsFiniteKernel κ]

/-- The mass of an observation times the posterior mass of a set of states is the prior integral
over the set of the observation's likelihood: the joint law on the rectangle `{x} ×ˢ t`,
disintegrated along the observation. -/
theorem comp_mul_posterior_apply (x : 𝓧) {t : Set Ω} (ht : MeasurableSet t) :
    (κ ∘ₘ μ) {x} * (κ†μ) x t = ∫⁻ ω in t, κ ω {x} ∂μ := by
  have h := congrArg (· ({x} ×ˢ t)) (compProd_posterior_eq_map_swap (κ := κ) (μ := μ))
  rwa [Measure.compProd_apply_prod (.singleton x) ht, lintegral_singleton,
    Measure.map_apply measurable_swap ((MeasurableSet.singleton x).prod ht),
    Set.preimage_swap_prod, Measure.compProd_apply_prod ht (.singleton x), mul_comm] at h

/-- **Bayes' rule.** At an observation of positive mass, the posterior is the prior reweighted by
the likelihood of the observation and normalized by its mass. -/
theorem posterior_apply_eq_smul_withDensity {x : 𝓧} (hx : (κ ∘ₘ μ) {x} ≠ 0) :
    (κ†μ) x = ((κ ∘ₘ μ) {x})⁻¹ • μ.withDensity fun ω ↦ κ ω {x} := by
  ext t ht
  rw [smul_apply, withDensity_apply _ ht, ← comp_mul_posterior_apply κ μ x ht, smul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hx (measure_ne_top _ _), one_mul]

/-- A likelihood that is almost surely one positive finite constant on a set of states of positive
prior mass and zero off it conditions the prior on the set. -/
theorem posterior_apply_eq_cond {x : 𝓧} {s : Set Ω} (hs : MeasurableSet s) (hμs : μ s ≠ 0)
    {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) (h : ∀ᵐ ω ∂μ, κ ω {x} = s.indicator (fun _ ↦ c) ω) :
    (κ†μ) x = μ[|s] := by
  have hm : (κ ∘ₘ μ) {x} = c * μ s := by
    rw [Measure.bind_apply (.singleton x) κ.aemeasurable, lintegral_congr_ae h,
      lintegral_indicator_const hs]
  rw [posterior_apply_eq_smul_withDensity κ μ (by rw [hm]; exact mul_ne_zero hc₀ hμs),
    withDensity_congr_ae h, withDensity_indicator hs, withDensity_const, smul_smul, hm,
    ENNReal.mul_inv (.inl hc₀) (.inl hc), mul_right_comm, ENNReal.inv_mul_cancel hc₀ hc, one_mul]
  rfl

/-- A deterministic observation's posterior is the prior conditioned on the observation's
fibre. -/
theorem posterior_deterministic_eq_cond {f : Ω → 𝓧} (hf : Measurable f) {x : 𝓧}
    (hx : μ (f ⁻¹' {x}) ≠ 0) : ((Kernel.deterministic f hf)†μ) x = μ[|f ⁻¹' {x}] :=
  posterior_apply_eq_cond _ μ (hf (.singleton x)) hx one_ne_zero ENNReal.one_ne_top <|
    .of_forall fun ω ↦ by
      rw [Kernel.deterministic_apply' hf ω (.singleton x)]
      rfl

/-- An observation whose likelihood is almost surely one positive finite constant leaves the prior
as it was: at that observation the kernel carries no information about the state. -/
theorem posterior_apply_eq_self [IsProbabilityMeasure μ] {x : 𝓧} {c : ℝ≥0∞} (hc₀ : c ≠ 0)
    (hc : c ≠ ∞) (h : ∀ᵐ ω ∂μ, κ ω {x} = c) : (κ†μ) x = μ := by
  rw [posterior_apply_eq_cond κ μ .univ (NeZero.ne _) hc₀ hc (by simpa using h), cond_univ]

/-! ### The posterior mass of a state -/

variable [MeasurableSingletonClass Ω]

theorem comp_mul_posterior_singleton (ω : Ω) (x : 𝓧) :
    (κ ∘ₘ μ) {x} * (κ†μ) x {ω} = μ {ω} * κ ω {x} := by
  rw [comp_mul_posterior_apply κ μ x (.singleton ω), lintegral_singleton, mul_comm]

theorem comp_real_mul_posterior_real (ω : Ω) (x : 𝓧) :
    (κ ∘ₘ μ).real {x} * ((κ†μ) x).real {ω} = μ.real {ω} * (κ ω).real {x} := by
  simp only [measureReal_def, ← ENNReal.toReal_mul, comp_mul_posterior_singleton]

/-- At an observation of positive mass, the posterior mass of a state is given exactly by Bayes'
rule. -/
theorem posterior_apply_singleton {x : 𝓧} (hx : (κ ∘ₘ μ) {x} ≠ 0) (ω : Ω) :
    (κ†μ) x {ω} = μ {ω} * κ ω {x} / (κ ∘ₘ μ) {x} := by
  rw [ENNReal.eq_div_iff hx (measure_ne_top _ _), comp_mul_posterior_singleton]

theorem posterior_apply_singleton_ne_zero_iff {x : 𝓧} (hx : (κ ∘ₘ μ) {x} ≠ 0) (ω : Ω) :
    (κ†μ) x {ω} ≠ 0 ↔ μ {ω} ≠ 0 ∧ κ ω {x} ≠ 0 := by
  rw [posterior_apply_singleton κ μ hx, ne_eq, ENNReal.div_eq_zero_iff, mul_eq_zero, not_or,
    not_or]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, measure_ne_top _ _⟩⟩

theorem posterior_real_singleton {x : 𝓧} (hx : (κ ∘ₘ μ) {x} ≠ 0) (ω : Ω) :
    ((κ†μ) x).real {ω} = μ.real {ω} * (κ ω).real {x} / (κ ∘ₘ μ).real {x} := by
  rw [measureReal_def, posterior_apply_singleton κ μ hx, ENNReal.toReal_div, ENNReal.toReal_mul,
    measureReal_def, measureReal_def, measureReal_def]

/-- If each observation is equally likely at every state that can emit it, a kernel that weighs the
states that can emit `x` by `w` is the posterior under any prior proportional to `w`, on the
observations the prior predicts. -/
theorem ae_eq_posterior_of_eq_of_ne_zero [Fintype Ω] [Countable 𝓧]
    (hκ : ∀ x ω ω', κ ω {x} ≠ 0 → κ ω' {x} ≠ 0 → κ ω {x} = κ ω' {x}) {η : Kernel 𝓧 Ω}
    (w : Ω → ℝ≥0∞) {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) (hμ : ∀ ω, μ {ω} = c * w ω)
    (hη : ∀ x, (κ ∘ₘ μ) {x} ≠ 0 → ∀ ω,
      η x {ω} = (if κ ω {x} = 0 then 0 else w ω) / ∑ ω', if κ ω' {x} = 0 then 0 else w ω') :
    η =ᵐ[κ ∘ₘ μ] κ†μ := by
  refine ae_iff_of_countable.2 fun x hx ↦ Measure.ext_of_singleton fun ω ↦ ?_
  obtain ⟨ω₀, -, h₀⟩ := (Measure.comp_apply_singleton_ne_zero_iff κ μ).1 hx
  have key (ω : Ω) : μ {ω} * κ ω {x} = (c * κ ω₀ {x}) * if κ ω {x} = 0 then 0 else w ω := by
    by_cases h₁ : κ ω {x} = 0
    · simp [h₁]
    · simp only [h₁, ↓reduceIte]
      rw [hμ, hκ x ω ω₀ h₁ h₀]
      ring
  have hsum : (κ ∘ₘ μ) {x} = (c * κ ω₀ {x}) * ∑ ω', if κ ω' {x} = 0 then 0 else w ω' := by
    rw [Measure.comp_apply_singleton, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ key ω
  rw [hη x hx ω, posterior_apply_singleton κ μ hx ω, key, hsum,
    ENNReal.mul_div_mul_left _ _ (mul_ne_zero hc₀ h₀) (ENNReal.mul_ne_top hc (measure_ne_top _ _))]

/-! ### Comparison with the prior -/

theorem real_lt_posterior_real_singleton_iff {x : 𝓧} (hx : (κ ∘ₘ μ) {x} ≠ 0) {ω : Ω}
    (hω : μ {ω} ≠ 0) :
    μ.real {ω} < ((κ†μ) x).real {ω} ↔ (κ ∘ₘ μ).real {x} < (κ ω).real {x} := by
  have hm : 0 < (κ ∘ₘ μ).real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
  have hμ : 0 < μ.real {ω} := ENNReal.toReal_pos hω (measure_ne_top _ _)
  rw [posterior_real_singleton κ μ hx, lt_div_iff₀ hm, mul_lt_mul_iff_of_pos_left hμ]

theorem posterior_real_singleton_lt_iff {x : 𝓧} (hx : (κ ∘ₘ μ) {x} ≠ 0) {ω : Ω}
    (hω : μ {ω} ≠ 0) :
    ((κ†μ) x).real {ω} < μ.real {ω} ↔ (κ ω).real {x} < (κ ∘ₘ μ).real {x} := by
  have hm : 0 < (κ ∘ₘ μ).real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
  have hμ : 0 < μ.real {ω} := ENNReal.toReal_pos hω (measure_ne_top _ _)
  rw [posterior_real_singleton κ μ hx, div_lt_iff₀ hm, mul_lt_mul_iff_of_pos_left hμ]

/-- An observation leaves the mass of a state of positive prior mass where it was exactly when
the state emits the observation as often as the prior predicts it. -/
theorem posterior_real_singleton_eq_iff {x : 𝓧} (hx : (κ ∘ₘ μ) {x} ≠ 0) {ω : Ω}
    (hω : μ {ω} ≠ 0) :
    ((κ†μ) x).real {ω} = μ.real {ω} ↔ (κ ω).real {x} = (κ ∘ₘ μ).real {x} := by
  have hm : (κ ∘ₘ μ).real {x} ≠ 0 := by rwa [Ne, measureReal_eq_zero_iff (measure_ne_top _ _)]
  have hμ : μ.real {ω} ≠ 0 := by rwa [Ne, measureReal_eq_zero_iff (measure_ne_top _ _)]
  rw [posterior_real_singleton κ μ hx, div_eq_iff hm, mul_right_inj' hμ]

/-! ### Expectations under the posterior

Bayes' rule reweights the prior by the likelihood, so the posterior expectation of a statistic
compares with its prior expectation as the statistic's covariance with the likelihood:
Chebyshev's integral inequality. -/

section Expectation

variable [Fintype Ω] {x : 𝓧} (hx : (κ ∘ₘ μ) {x} ≠ 0)
include hx

theorem integral_posterior (f : Ω → ℝ) :
    ∫ ω, f ω ∂((κ†μ) x) = (∫ ω, f ω * (κ ω).real {x} ∂μ) / (κ ∘ₘ μ).real {x} := by
  rw [integral_fintype .of_finite, integral_fintype .of_finite, Finset.sum_div]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    rw [posterior_real_singleton κ μ hx, smul_eq_mul, smul_eq_mul]; ring

variable [IsProbabilityMeasure μ] {f : Ω → ℝ}

/-- Conditioning on an observation raises the expectation of a statistic that monovaries with
the observation's likelihood on the states of positive prior mass. -/
theorem integral_le_integral_posterior
    (hf : MonovaryOn f (fun ω ↦ (κ ω).real {x}) {ω | μ {ω} ≠ 0}) :
    ∫ ω, f ω ∂μ ≤ ∫ ω, f ω ∂((κ†μ) x) := by
  have hm : 0 < (κ ∘ₘ μ).real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
  rw [integral_posterior κ μ hx, le_div_iff₀ hm, Measure.comp_real_singleton_eq_integral]
  simpa [probReal_univ] using
    hf.integral_mul_integral_le_measureReal_univ_mul_integral (μ := μ) .of_finite .of_finite
      .of_finite (ae_iff_of_countable.2 fun _ h ↦ h)

theorem integral_posterior_le_integral
    (hf : AntivaryOn f (fun ω ↦ (κ ω).real {x}) {ω | μ {ω} ≠ 0}) :
    ∫ ω, f ω ∂((κ†μ) x) ≤ ∫ ω, f ω ∂μ := by
  have hm : 0 < (κ ∘ₘ μ).real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
  rw [integral_posterior κ μ hx, div_le_iff₀ hm, Measure.comp_real_singleton_eq_integral]
  simpa [probReal_univ] using
    hf.measureReal_univ_mul_integral_le_integral_mul_integral (μ := μ) .of_finite .of_finite
      .of_finite (ae_iff_of_countable.2 fun _ h ↦ h)

end Expectation

/-! ### Priors carried by two atoms

Under a prior whose support lies in a pair `{ω, ω'}`, the observation's marginal has two terms,
so the comparison of the posterior with the prior at one atom is the comparison of the two
likelihoods. -/

section Pair

variable [Fintype Ω] {ω ω' : Ω} (hne : ω ≠ ω') (hsupp : ∀ ω'', μ {ω''} ≠ 0 → ω'' = ω ∨ ω'' = ω')
include hne hsupp

/-- Under two priors carried by the same two atoms, at an observation both atoms emit with
positive likelihood, the posterior mass of an atom is strictly increasing in its prior mass, so
Bayes' rule is prior-sensitive. -/
theorem posterior_real_singleton_lt_posterior_of_pair {ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hν : ∀ ω'', ν {ω''} ≠ 0 → ω'' = ω ∨ ω'' = ω') {x : 𝓧}
    (hκω : κ ω {x} ≠ 0) (hκω' : κ ω' {x} ≠ 0) (hμν : μ.real {ω} < ν.real {ω}) :
    ((κ†μ) x).real {ω} < ((κ†ν) x).real {ω} := by
  have hμm := Measure.comp_apply_singleton_ne_zero_of_pair κ μ hne hsupp hκω hκω'
  have hνm := Measure.comp_apply_singleton_ne_zero_of_pair κ ν hne hν hκω hκω'
  have hμ1 := measureReal_singleton_add_singleton_of_pair μ hne hsupp
  have hν1 := measureReal_singleton_add_singleton_of_pair ν hne hν
  have ha : 0 < (κ ω).real {x} := ENNReal.toReal_pos hκω (measure_ne_top _ _)
  have hb : 0 < (κ ω').real {x} := ENNReal.toReal_pos hκω' (measure_ne_top _ _)
  have hμr : 0 < (κ ∘ₘ μ).real {x} := ENNReal.toReal_pos hμm (measure_ne_top _ _)
  have hνr : 0 < (κ ∘ₘ ν).real {x} := ENNReal.toReal_pos hνm (measure_ne_top _ _)
  rw [posterior_real_singleton κ μ hμm, posterior_real_singleton κ ν hνm,
    div_lt_div_iff₀ hμr hνr, Measure.comp_real_singleton_of_pair κ μ hne hsupp,
    Measure.comp_real_singleton_of_pair κ ν hne hν,
    show μ.real {ω'} = 1 - μ.real {ω} by linarith,
    show ν.real {ω'} = 1 - ν.real {ω} by linarith]
  nlinarith [mul_pos (mul_pos ha hb) (sub_pos.2 hμν)]

variable [IsProbabilityMeasure μ] {x : 𝓧} (hx : (κ ∘ₘ μ) {x} ≠ 0) (hω : μ {ω} ≠ 0)
  (hω' : μ {ω'} ≠ 0)
include hx hω hω'

theorem real_lt_posterior_real_singleton_iff_of_pair :
    μ.real {ω} < ((κ†μ) x).real {ω} ↔ (κ ω').real {x} < (κ ω).real {x} := by
  have h1 := measureReal_singleton_add_singleton_of_pair μ hne hsupp
  have h2 : 0 < μ.real {ω'} := ENNReal.toReal_pos hω' (measure_ne_top _ _)
  rw [real_lt_posterior_real_singleton_iff κ μ hx hω,
    Measure.comp_real_singleton_of_pair κ μ hne hsupp,
    show μ.real {ω} = 1 - μ.real {ω'} by linarith]
  constructor <;> intro h <;> nlinarith

theorem posterior_real_singleton_lt_iff_of_pair :
    ((κ†μ) x).real {ω} < μ.real {ω} ↔ (κ ω).real {x} < (κ ω').real {x} := by
  have h1 := measureReal_singleton_add_singleton_of_pair μ hne hsupp
  have h2 : 0 < μ.real {ω'} := ENNReal.toReal_pos hω' (measure_ne_top _ _)
  rw [posterior_real_singleton_lt_iff κ μ hx hω,
    Measure.comp_real_singleton_of_pair κ μ hne hsupp,
    show μ.real {ω} = 1 - μ.real {ω'} by linarith]
  constructor <;> intro h <;> nlinarith

end Pair

end Atom

/-! ### Stationarity

A state drawn from the posterior given an observation of a state drawn from the prior is
distributed as the prior. The chains that alternate the likelihood and the posterior therefore
leave the prior, the prior predictive and their joint invariant; the last is the Gibbs sampler for
the joint. -/

section Invariant

variable [StandardBorelSpace Ω] [Nonempty Ω] {κ : Kernel Ω 𝓧} [IsMarkovKernel κ] {μ : Measure Ω}
  [IsFiniteMeasure μ]

/-- A kernel equal to the posterior on the observations the prior predicts, composed after the
likelihood, leaves the prior invariant. -/
theorem invariant_comp_of_ae_eq_posterior {η : Kernel 𝓧 Ω} (hη : η =ᵐ[κ ∘ₘ μ] κ†μ) :
    (η ∘ₖ κ).Invariant μ := by
  rw [Kernel.Invariant, ← Measure.comp_assoc, Measure.comp_congr hη, posterior_comp_self]

theorem invariant_posterior_comp : (κ†μ ∘ₖ κ).Invariant μ :=
  invariant_comp_of_ae_eq_posterior (Filter.EventuallyEq.refl _ _)

theorem invariant_comp_posterior : (κ ∘ₖ κ†μ).Invariant (κ ∘ₘ μ) := by
  rw [Kernel.Invariant, ← Measure.comp_assoc, posterior_comp_self]

/-- The Gibbs sampler for the joint law of a state and its observation, which redraws the state
from the posterior given the observation and then the observation from the state, leaves the joint
invariant. -/
theorem invariant_id_prod_comp_prodMkLeft_posterior :
    ((Kernel.id ×ₖ κ) ∘ₖ (κ†μ).prodMkLeft Ω).Invariant (μ ⊗ₘ κ) := by
  rw [Kernel.Invariant, ← Measure.comp_assoc, Measure.prodMkLeft_comp_compProd, posterior_comp_self,
    Measure.compProd_eq_comp_prod]

end Invariant

theorem posterior_const [StandardBorelSpace Ω] [Nonempty Ω] (ν : Measure 𝓧) [IsFiniteMeasure ν]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (Kernel.const Ω ν)†μ =ᵐ[ν] Kernel.const 𝓧 μ := by
  have h := ae_eq_posterior_of_compProd_eq (κ := Kernel.const Ω ν) (μ := μ)
    (η := Kernel.const 𝓧 μ) (by
      rw [Measure.const_comp, measure_univ, one_smul, Measure.compProd_const,
        Measure.compProd_const, Measure.prod_swap])
  rw [Measure.const_comp, measure_univ, one_smul] at h
  exact h.symm

end ProbabilityTheory
