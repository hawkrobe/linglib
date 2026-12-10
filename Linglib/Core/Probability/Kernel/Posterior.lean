/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Measure.Dirac
public import Linglib.Core.Probability.Kernel.Composition.Lemmas
public import Linglib.Core.Probability.Kernel.Invariance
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

Drawing a state from the posterior given an observation of a state drawn from the prior leaves the
prior invariant.

## Main statements

* `ProbabilityTheory.comp_mul_posterior_apply`:
  `(κ ∘ₘ μ) {x} * (κ†μ) x t = ∫⁻ ω in t, κ ω {x} ∂μ`.
* `ProbabilityTheory.posterior_apply_eq_smul_withDensity`: at an observation of positive mass,
  `(κ†μ) x = ((κ ∘ₘ μ) {x})⁻¹ • μ.withDensity (fun ω ↦ κ ω {x})`.
* `ProbabilityTheory.posterior_apply_singleton`: `(κ†μ) x {ω} = μ {ω} * κ ω {x} / (κ ∘ₘ μ) {x}`.
* `ProbabilityTheory.posterior_comp_apply_singleton_ne_zero_iff`: from a state the prior charges,
  the chain `κ†μ ∘ₖ κ` steps to the states the prior charges that share an observation with it.
* `ProbabilityTheory.posterior_apply_eq_cond`: if the likelihood of `x` is a positive constant on
  `s` and zero off it, `(κ†μ) x = μ[|s]`.
* `ProbabilityTheory.posterior_deterministic_eq_cond`, `ProbabilityTheory.posterior_apply_eq_self`:
  a deterministic observation conditions the prior on its fibre, and an observation with a constant
  likelihood leaves the prior as it was.
* `ProbabilityTheory.invariant_posterior_comp_iff`,
  `ProbabilityTheory.tendsto_pow_posterior_comp_real_singleton`: on a finite space of states that
  the prior charges and that shared observations connect, the prior is the only invariant
  probability measure of `κ†μ ∘ₖ κ`, and the chain converges to it.
* `ProbabilityTheory.comp_eq_posterior_comp_of_ae_eq`: when the prior charges every state, a
  kernel equal to the posterior on the observations the prior predicts gives the same chain.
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

/-- From a state the prior charges, the chain that observes and then draws from the posterior
steps to exactly the states the prior charges that share an observation with it. -/
theorem posterior_comp_apply_singleton_ne_zero_iff [Fintype 𝓧] {ω : Ω} (hω : μ {ω} ≠ 0) (ω' : Ω) :
    (κ†μ ∘ₖ κ) ω {ω'} ≠ 0 ↔ μ {ω'} ≠ 0 ∧ ∃ x, κ ω {x} ≠ 0 ∧ κ ω' {x} ≠ 0 := by
  rw [Kernel.comp_apply_singleton_ne_zero_iff]
  refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun ⟨h, x, hx, hx'⟩ ↦ ⟨x, hx, ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := (posterior_apply_singleton_ne_zero_iff κ μ
      (Measure.comp_apply_singleton_ne_zero κ μ hω hx) ω').1 h
    exact ⟨h₁, x, hx, h₂⟩
  · exact (posterior_apply_singleton_ne_zero_iff κ μ
      (Measure.comp_apply_singleton_ne_zero κ μ hω hx) ω').2 ⟨h, hx'⟩

/-- The chain that observes and then draws from the posterior can stay at any state the prior
charges. -/
theorem posterior_comp_apply_self_ne_zero [Fintype 𝓧] [IsMarkovKernel κ] {ω : Ω}
    (hω : μ {ω} ≠ 0) : (κ†μ ∘ₖ κ) ω {ω} ≠ 0 := by
  obtain ⟨x, hx⟩ := Measure.exists_measure_singleton_ne_zero (κ ω)
  exact (posterior_comp_apply_singleton_ne_zero_iff κ μ hω ω).2 ⟨hω, x, hx, hx⟩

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

/-! ### Convergence on a finite space of states

Two states are linked when some observation has positive likelihood at both. If the prior charges
every state and any two states are joined by a chain of links, the prior is the only invariant
probability measure of the chain that observes and then draws from the posterior, and the chain
converges to it from any start. -/

section Finite

variable [Fintype Ω] [MeasurableSingletonClass Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [Fintype 𝓧] [MeasurableSingletonClass 𝓧] {κ : Kernel Ω 𝓧} [IsMarkovKernel κ] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

omit [Fintype Ω] in
private theorem exists_pow_posterior_comp_apply_singleton_ne_zero (hμ : ∀ ω, μ {ω} ≠ 0)
    {ω ω' : Ω}
    (h : Relation.ReflTransGen (fun ω ω' ↦ ∃ x, κ ω {x} ≠ 0 ∧ κ ω' {x} ≠ 0) ω ω') :
    ∃ n, ((κ†μ ∘ₖ κ) ^ n) ω {ω'} ≠ 0 := by
  induction h with
  | refl => exact ⟨0, by simp [Kernel.one_def, Kernel.id_apply]⟩
  | tail _ hstep ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Kernel.pow_succ_apply_singleton_ne_zero hn
      ((posterior_comp_apply_singleton_ne_zero_iff κ μ (hμ _) _).2 ⟨hμ _, hstep⟩)⟩

/-- On a finite space of states that the prior charges and that shared observations connect, the
prior is the only invariant probability measure of the chain that observes and then draws from the
posterior. -/
theorem invariant_posterior_comp_iff (hμ : ∀ ω, μ {ω} ≠ 0)
    (h : ∀ ω ω', Relation.ReflTransGen (fun ω ω' ↦ ∃ x, κ ω {x} ≠ 0 ∧ κ ω' {x} ≠ 0) ω ω')
    (ν : Measure Ω) [IsProbabilityMeasure ν] : (κ†μ ∘ₖ κ).Invariant ν ↔ ν = μ :=
  ⟨fun hν ↦ hν.eq_of_exists_pow_apply_singleton_ne_zero invariant_posterior_comp
    (posterior_comp_apply_self_ne_zero κ μ (hμ (Classical.arbitrary Ω)))
    fun ω ↦ exists_pow_posterior_comp_apply_singleton_ne_zero hμ (h ω _),
    fun hν ↦ by subst hν; exact invariant_posterior_comp⟩

/-- On a finite space of states that the prior charges and that shared observations connect, the
chain that observes and then draws from the posterior converges to the prior from any start. -/
theorem tendsto_pow_posterior_comp_real_singleton (hμ : ∀ ω, μ {ω} ≠ 0)
    (h : ∀ ω ω', Relation.ReflTransGen (fun ω ω' ↦ ∃ x, κ ω {x} ≠ 0 ∧ κ ω' {x} ≠ 0) ω ω')
    (ν : Measure Ω) [IsProbabilityMeasure ν] (ω : Ω) :
    Filter.Tendsto (fun n : ℕ ↦ (((κ†μ ∘ₖ κ) ^ n : Kernel Ω Ω) ∘ₘ ν).real {ω}) Filter.atTop
      (nhds (μ.real {ω})) :=
  (invariant_posterior_comp (κ := κ) (μ := μ)).tendsto_pow_comp_real_singleton_of_exists_pow ν
    (posterior_comp_apply_self_ne_zero κ μ (hμ (Classical.arbitrary Ω)))
    (fun ω ↦ exists_pow_posterior_comp_apply_singleton_ne_zero hμ (h ω _)) ω

/-- When the prior charges every state, a kernel equal to the posterior on the observations the
prior predicts gives the same chain as the posterior. -/
theorem comp_eq_posterior_comp_of_ae_eq (hμ : ∀ ω, μ {ω} ≠ 0) {η : Kernel 𝓧 Ω}
    (hη : η =ᵐ[κ ∘ₘ μ] κ†μ) : η ∘ₖ κ = κ†μ ∘ₖ κ := by
  refine Kernel.ext fun ω ↦ ?_
  rw [Kernel.comp_apply, Kernel.comp_apply]
  exact Measure.comp_congr <| ae_iff_of_countable.2 fun x hx ↦ ae_iff_of_countable.1 hη x <|
    (Measure.comp_apply_singleton_ne_zero_iff κ μ).2 ⟨ω, hμ ω, hx⟩

theorem invariant_comp_iff_of_ae_eq_posterior (hμ : ∀ ω, μ {ω} ≠ 0)
    (h : ∀ ω ω', Relation.ReflTransGen (fun ω ω' ↦ ∃ x, κ ω {x} ≠ 0 ∧ κ ω' {x} ≠ 0) ω ω')
    {η : Kernel 𝓧 Ω} (hη : η =ᵐ[κ ∘ₘ μ] κ†μ) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    (η ∘ₖ κ).Invariant ν ↔ ν = μ := by
  rw [comp_eq_posterior_comp_of_ae_eq hμ hη]
  exact invariant_posterior_comp_iff hμ h ν

theorem tendsto_pow_comp_real_singleton_of_ae_eq_posterior (hμ : ∀ ω, μ {ω} ≠ 0)
    (h : ∀ ω ω', Relation.ReflTransGen (fun ω ω' ↦ ∃ x, κ ω {x} ≠ 0 ∧ κ ω' {x} ≠ 0) ω ω')
    {η : Kernel 𝓧 Ω} (hη : η =ᵐ[κ ∘ₘ μ] κ†μ) (ν : Measure Ω) [IsProbabilityMeasure ν] (ω : Ω) :
    Filter.Tendsto (fun n : ℕ ↦ (((η ∘ₖ κ) ^ n : Kernel Ω Ω) ∘ₘ ν).real {ω}) Filter.atTop
      (nhds (μ.real {ω})) := by
  rw [comp_eq_posterior_comp_of_ae_eq hμ hη]
  exact tendsto_pow_posterior_comp_real_singleton hμ h ν ω

end Finite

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
