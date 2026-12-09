/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Measure.WithDensity
public import Linglib.Core.Probability.ConditionalProbability
public import Linglib.Core.Probability.Kernel.OfWeights
public import Linglib.Core.Probability.Kernel.Posterior
public import Linglib.Core.Probability.Moments.Covariance

/-!
# Kernels from a density against a base measure

This file defines `ProbabilityTheory.Kernel.ofDensity`, the kernel whose row at `a` reweights a
base measure by the density `f a` and normalizes. It is Bayes' rule for a likelihood given as a
function: with the prior as base and the likelihood of an observation as density, the row is the
posterior. A row whose density has zero or infinite total mass collapses to the zero measure, so
the kernel is always finite. On a finite target with measurable points the density kernel is the
weight kernel `Kernel.ofWeights` of the density times the base mass of each point, so the
weight-kernel API evaluates its rows. There a row's expectation of a statistic is the base
expectation weighted by the density over the density's mean, so under a probability base it rises
for a statistic that monovaries with the density, which is Chebyshev's integral inequality, and a
point gains mass exactly when the density there exceeds its mean.

## Main definitions

* `ProbabilityTheory.Kernel.ofDensity`: row `a` is proportional to `μ.withDensity (f a)`.

## Main results

* `ProbabilityTheory.Kernel.ofDensity_eq_ofWeights`: on a finite target the density kernel is
  the weight kernel of the density times the base mass.
* `ProbabilityTheory.Kernel.ofDensity_indicator_one_apply`: at an indicator density the row is the
  base measure conditioned on the set.
* `ProbabilityTheory.Kernel.ofDensity_div_iSup`: a bounded density may be taken in the unit
  interval, since dividing each row by its supremum leaves the kernel unchanged.
* `ProbabilityTheory.Kernel.ofDensity_uniformOn_univ`: against the uniform prior the density
  kernel is the weight kernel of the density.
* `ProbabilityTheory.Kernel.integral_le_integral_ofDensity`: reweighting a probability measure by
  a density raises the expectation of a statistic that monovaries with the density.
* `ProbabilityTheory.Kernel.real_lt_ofDensity_real_singleton_iff`: reweighting raises the mass of a
  point exactly when the density there exceeds its mean.
* `ProbabilityTheory.Kernel.ofDensity_apply_eq_posterior`: with a kernel's likelihood as density
  the row is the posterior, at every observation of positive marginal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable α]
  [MeasurableSingletonClass α]

/-- The kernel that reweights a base measure by a density and normalizes. Row `a` is the
probability measure proportional to `μ.withDensity (f a)`, and the zero measure when the density
has zero or infinite total mass. -/
noncomputable def ofDensity (μ : Measure β) (f : α → β → ℝ≥0∞) : Kernel α β :=
  ofFunOfCountable fun a ↦ (μ.withDensity (f a))[|Set.univ]

theorem ofDensity_apply (μ : Measure β) (f : α → β → ℝ≥0∞) (a : α) :
    ofDensity μ f a = (μ.withDensity (f a))[|Set.univ] := rfl

/-- Reweighting by a density leaves the measure conditioned on an event of positive finite mass
unchanged exactly when the density is almost everywhere a positive finite constant on the
event. -/
theorem _root_.ProbabilityTheory.cond_withDensity_eq_cond_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] {f : Ω → ℝ≥0∞} {s : Set Ω}
    (hs : MeasurableSet s) (hf : AEMeasurable f (μ.restrict s)) (h0 : μ s ≠ 0) (htop : μ s ≠ ∞) :
    (μ.withDensity f)[|s] = μ[|s] ↔ ∃ c, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ᵐ ω ∂μ.restrict s, f ω = c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc0, hc, hc'⟩ ↦ cond_withDensity_of_ae_eq μ hs hc0 hc hc'⟩
  have h1 : (μ.withDensity f s)⁻¹ * μ.withDensity f s = 1 := by
    have := congrArg (· s) h
    simpa only [cond, smul_apply, Measure.restrict_apply_self, smul_eq_mul,
      ENNReal.inv_mul_cancel h0 htop] using this
  have hν0 : μ.withDensity f s ≠ 0 := fun h' ↦ by simp [h'] at h1
  have hνtop : μ.withDensity f s ≠ ∞ := fun h' ↦ by simp [h'] at h1
  refine ⟨μ.withDensity f s * (μ s)⁻¹, mul_ne_zero hν0 (ENNReal.inv_ne_zero.2 htop),
    ENNReal.mul_ne_top hνtop (ENNReal.inv_ne_top.2 h0), ?_⟩
  have hr : (μ.withDensity f).restrict s = (μ.withDensity f s * (μ s)⁻¹) • μ.restrict s := by
    have := congrArg (μ.withDensity f s • ·) h
    simpa only [cond, smul_smul, ENNReal.mul_inv_cancel hν0 hνtop, one_smul] using this
  rw [restrict_withDensity hs, ← withDensity_const] at hr
  exact (withDensity_eq_iff_of_sigmaFinite hf aemeasurable_const).1 hr

instance (μ : Measure β) (f : α → β → ℝ≥0∞) (a : α) :
    IsZeroOrProbabilityMeasure (ofDensity μ f a) :=
  inferInstanceAs (IsZeroOrProbabilityMeasure (μ.withDensity (f a))[|Set.univ])

instance (μ : Measure β) (f : α → β → ℝ≥0∞) : IsFiniteKernel (ofDensity μ f) :=
  ⟨⟨1, ENNReal.one_lt_top, fun a ↦ by rw [ofDensity_apply]; exact prob_le_one⟩⟩

theorem isProbabilityMeasure_ofDensity (μ : Measure β) (f : α → β → ℝ≥0∞) (a : α)
    (h0 : ∫⁻ b, f a b ∂μ ≠ 0) (htop : ∫⁻ b, f a b ∂μ ≠ ∞) :
    IsProbabilityMeasure (ofDensity μ f a) := by
  rw [ofDensity_apply]
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem ofDensity_apply_singleton' [MeasurableSingletonClass β] (μ : Measure β)
    (f : α → β → ℝ≥0∞) (a : α) (b : β) :
    ofDensity μ f a {b} = f a b * μ {b} / ∫⁻ b', f a b' ∂μ := by
  rw [ofDensity_apply, cond_apply MeasurableSet.univ, Set.univ_inter,
    withDensity_apply _ (.singleton b), lintegral_singleton, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ENNReal.div_eq_inv_mul]

/-! ### Rescaling the density -/

theorem ofDensity_apply_eq_of_eq_mul (μ : Measure β) {f f' : α → β → ℝ≥0∞} {a : α} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) (h : ∀ b, f' a b = c * f a b) :
    ofDensity μ f' a = ofDensity μ f a := by
  rw [ofDensity_apply, ofDensity_apply, show f' a = c • f a from funext h,
    withDensity_smul' c (f a) hc, cond_smul hc0 hc]

/-- Dividing each row's density by its supremum, which puts the density in the unit interval,
leaves the kernel unchanged. -/
theorem ofDensity_div_iSup (μ : Measure β) (f : α → β → ℝ≥0∞) (hf : ∀ a, ⨆ b, f a b ≠ ∞) :
    ofDensity μ (fun a b ↦ f a b / ⨆ b', f a b') = ofDensity μ f := by
  ext a : 1
  rcases eq_or_ne (⨆ b, f a b) 0 with h0 | h0
  · have hfa : f a = 0 := funext fun b ↦ le_antisymm ((le_iSup (f a) b).trans h0.le) zero_le
    simp only [ofDensity_apply, hfa, Pi.zero_apply, ENNReal.zero_div]
    rfl
  · exact ofDensity_apply_eq_of_eq_mul μ (ENNReal.inv_ne_zero.mpr (hf a))
      (ENNReal.inv_ne_top.mpr h0) fun b ↦ by rw [div_eq_mul_inv, mul_comm]

/-! ### Finite targets -/

section Fintype

variable [Fintype β] [MeasurableSingletonClass β]

theorem ofDensity_apply_singleton (μ : Measure β) (f : α → β → ℝ≥0∞) (a : α) (b : β) :
    ofDensity μ f a {b} = f a b * μ {b} / ∑ b', f a b' * μ {b'} := by
  rw [ofDensity_apply_singleton', lintegral_fintype]

/-- On a finite target with measurable points, the density kernel is the weight kernel of the
density times the base mass of each point. -/
theorem ofDensity_eq_ofWeights (μ : Measure β) (f : α → β → ℝ≥0∞) :
    ofDensity μ f = ofWeights fun a b ↦ f a b * μ {b} :=
  Kernel.ext fun a ↦ Measure.ext_of_singleton fun b ↦ by
    rw [ofDensity_apply_singleton, ofWeights_apply_singleton]

/-- Against the counting measure the density kernel is the weight kernel. -/
theorem ofDensity_count (w : α → β → ℝ≥0∞) : ofDensity Measure.count w = ofWeights w := by
  simp only [ofDensity_eq_ofWeights, Measure.count_singleton, mul_one]

theorem ofDensity_real_singleton (μ : Measure β) [IsFiniteMeasure μ] (f : α → β → ℝ≥0∞) (a : α)
    (hf : ∀ b, f a b ≠ ∞) (b : β) :
    (ofDensity μ f a).real {b} =
      (f a b).toReal * μ.real {b} / ∑ b', (f a b').toReal * μ.real {b'} := by
  rw [ofDensity_eq_ofWeights,
    ofWeights_real_singleton _ a fun b ↦ ENNReal.mul_ne_top (hf b) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, measureReal_def]

theorem ofDensity_apply_singleton_ne_zero_iff (μ : Measure β) [IsFiniteMeasure μ]
    {f : α → β → ℝ≥0∞} {a : α} (hf : ∀ b, f a b ≠ ∞) (b : β) :
    ofDensity μ f a {b} ≠ 0 ↔ f a b ≠ 0 ∧ μ {b} ≠ 0 := by
  rw [ofDensity_apply_singleton, ne_eq, ENNReal.div_eq_zero_iff, mul_eq_zero, not_or, not_or]
  exact and_iff_left (ENNReal.sum_ne_top.mpr fun b' _ ↦
    ENNReal.mul_ne_top (hf b') (measure_ne_top _ _))

variable [Nonempty β]

/-- Against the uniform prior the density kernel is the weight kernel of the density. -/
theorem ofDensity_uniformOn_univ (f : α → β → ℝ≥0∞) :
    ofDensity (uniformOn Set.univ) f = ofWeights f := by
  rw [ofDensity_eq_ofWeights]
  exact ofWeights_eq_of_mul (c := fun _ ↦ (Fintype.card β : ℝ≥0∞)⁻¹)
    (fun _ ↦ ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (fun _ ↦ ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero))
    fun _ b ↦ by rw [uniformOn_univ_apply_singleton]

theorem ofDensity_uniformOn_apply_singleton (f : α → β → ℝ≥0∞) (a : α) (b : β) :
    ofDensity (uniformOn Set.univ) f a {b} = f a b / ∑ b', f a b' := by
  rw [ofDensity_uniformOn_univ, ofWeights_apply_singleton]

theorem ofDensity_uniformOn_ofReal_apply_singleton (f : α → β → ℝ) (a : α) (b : β)
    (hf : ∀ b', 0 ≤ f a b') (hpos : 0 < ∑ b', f a b') :
    ofDensity (uniformOn Set.univ) (fun a b ↦ ENNReal.ofReal (f a b)) a {b} =
      ENNReal.ofReal (f a b / ∑ b', f a b') := by
  rw [ofDensity_uniformOn_apply_singleton, ← ENNReal.ofReal_sum_of_nonneg fun b' _ ↦ hf b',
    ← ENNReal.ofReal_div_of_pos hpos]

end Fintype

/-! ### Expectations and masses against the base -/

section Reweight

variable [Fintype β] [MeasurableSingletonClass β] (μ : Measure β) [IsFiniteMeasure μ]

private theorem integral_toReal_eq_sum (g : β → ℝ≥0∞) :
    ∫ b, (g b).toReal ∂μ = ∑ b, (g b).toReal * μ.real {b} := by
  rw [integral_fintype .of_finite]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul, mul_comm]

private theorem integral_toReal_pos {g : β → ℝ≥0∞} (hg : ∀ b, g b ≠ ∞) (h0 : ∫⁻ b, g b ∂μ ≠ 0) :
    0 < ∫ b, (g b).toReal ∂μ := by
  rw [integral_toReal .of_discrete (.of_forall fun b ↦ (hg b).lt_top)]
  refine ENNReal.toReal_pos h0 ?_
  rw [lintegral_fintype]
  exact ENNReal.sum_ne_top.2 fun b _ ↦ ENNReal.mul_ne_top (hg b) (measure_ne_top _ _)

omit [IsFiniteMeasure μ] in
private theorem sum_toReal_mul_of_pair [IsProbabilityMeasure μ] {b b' : β} (hne : b ≠ b')
    (hsupp : ∀ c, μ {c} ≠ 0 → c = b ∨ c = b') (g : β → ℝ≥0∞) :
    ∑ c, (g c).toReal * μ.real {c} =
      (g b).toReal * μ.real {b} + (g b').toReal * (1 - μ.real {b}) := by
  rw [← measureReal_singleton_add_singleton_of_pair μ hne hsupp, add_sub_cancel_left]
  exact Fintype.sum_eq_add b b' hne fun c hc ↦ by
    rw [measureReal_def, of_not_not (mt (hsupp c) (not_or.mpr hc)), ENNReal.toReal_zero, mul_zero]

variable {f : α → β → ℝ≥0∞} {a : α} (hf : ∀ b, f a b ≠ ∞)
include hf

/-- The expectation of a statistic under a row is its base expectation weighted by the density,
over the density's mean. -/
theorem integral_ofDensity (g : β → ℝ) :
    ∫ b, g b ∂(ofDensity μ f a) = (∫ b, g b * (f a b).toReal ∂μ) / ∫ b, (f a b).toReal ∂μ := by
  rw [integral_fintype .of_finite, integral_fintype .of_finite, integral_toReal_eq_sum μ,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ofDensity_real_singleton μ f a hf, smul_eq_mul, smul_eq_mul]
  ring

/-- Reweighting a probability measure by a density raises the expectation of a statistic that
monovaries with the density on the points of positive mass. -/
theorem integral_le_integral_ofDensity [IsProbabilityMeasure μ] (h0 : ∫⁻ b, f a b ∂μ ≠ 0)
    {g : β → ℝ} (hg : MonovaryOn g (fun b ↦ (f a b).toReal) {b | μ {b} ≠ 0}) :
    ∫ b, g b ∂μ ≤ ∫ b, g b ∂(ofDensity μ f a) := by
  rw [integral_ofDensity μ hf, le_div_iff₀ (integral_toReal_pos μ hf h0)]
  simpa [probReal_univ] using
    hg.integral_mul_integral_le_measureReal_univ_mul_integral (μ := μ) .of_finite .of_finite
      .of_finite (ae_iff_of_countable.2 fun _ h ↦ h)

theorem integral_ofDensity_le_integral [IsProbabilityMeasure μ] (h0 : ∫⁻ b, f a b ∂μ ≠ 0)
    {g : β → ℝ} (hg : AntivaryOn g (fun b ↦ (f a b).toReal) {b | μ {b} ≠ 0}) :
    ∫ b, g b ∂(ofDensity μ f a) ≤ ∫ b, g b ∂μ := by
  rw [integral_ofDensity μ hf, div_le_iff₀ (integral_toReal_pos μ hf h0)]
  simpa [probReal_univ] using
    hg.measureReal_univ_mul_integral_le_integral_mul_integral (μ := μ) .of_finite .of_finite
      .of_finite (ae_iff_of_countable.2 fun _ h ↦ h)

/-- Reweighting by a density raises the mass of a point of positive mass exactly when the density
there exceeds its mean. -/
theorem real_lt_ofDensity_real_singleton_iff {b : β} (hb : μ {b} ≠ 0) :
    μ.real {b} < (ofDensity μ f a).real {b} ↔ ∫ b', (f a b').toReal ∂μ < (f a b).toReal := by
  have hμ : 0 < μ.real {b} := ENNReal.toReal_pos hb (measure_ne_top _ _)
  have hnn (c : β) : 0 ≤ (f a c).toReal * μ.real {c} := by positivity
  rw [ofDensity_real_singleton μ f a hf, integral_toReal_eq_sum μ]
  rcases (Finset.sum_nonneg fun c _ ↦ hnn c).eq_or_lt with h | h
  · have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ hnn c).1 h.symm b (Finset.mem_univ b)
    rw [← h, div_zero]
    exact iff_of_false hμ.not_gt fun h' ↦ (mul_pos h' hμ).ne' hb0
  · rw [lt_div_iff₀ h, mul_comm, mul_lt_mul_iff_of_pos_right hμ]

theorem ofDensity_real_singleton_lt_iff (h0 : ∫⁻ b, f a b ∂μ ≠ 0) {b : β} (hb : μ {b} ≠ 0) :
    (ofDensity μ f a).real {b} < μ.real {b} ↔ (f a b).toReal < ∫ b', (f a b').toReal ∂μ := by
  have hμ : 0 < μ.real {b} := ENNReal.toReal_pos hb (measure_ne_top _ _)
  have hZ := integral_toReal_pos μ hf h0
  rw [integral_toReal_eq_sum μ] at hZ ⊢
  rw [ofDensity_real_singleton μ f a hf, div_lt_iff₀ hZ, mul_comm, mul_lt_mul_iff_of_pos_left hμ]

/-! #### Bases carried by two points

When the base is a probability measure carried by two points, the density's mean has two terms,
so a point gains mass exactly when its density exceeds the other point's. -/

variable [IsProbabilityMeasure μ] {b b' : β} (hne : b ≠ b')
  (hsupp : ∀ c, μ {c} ≠ 0 → c = b ∨ c = b')
include hne hsupp

theorem real_lt_ofDensity_real_singleton_iff_of_pair (hb : μ {b} ≠ 0) (hb' : μ {b'} ≠ 0) :
    μ.real {b} < (ofDensity μ f a).real {b} ↔ (f a b').toReal < (f a b).toReal := by
  have h2 : 0 < μ.real {b'} := ENNReal.toReal_pos hb' (measure_ne_top _ _)
  have h1 := measureReal_singleton_add_singleton_of_pair μ hne hsupp
  rw [real_lt_ofDensity_real_singleton_iff μ hf hb, integral_toReal_eq_sum μ,
    sum_toReal_mul_of_pair μ hne hsupp]
  constructor <;> intro h <;> nlinarith

theorem ofDensity_real_singleton_lt_iff_of_pair (h0 : ∫⁻ c, f a c ∂μ ≠ 0) (hb : μ {b} ≠ 0)
    (hb' : μ {b'} ≠ 0) :
    (ofDensity μ f a).real {b} < μ.real {b} ↔ (f a b).toReal < (f a b').toReal := by
  have h2 : 0 < μ.real {b'} := ENNReal.toReal_pos hb' (measure_ne_top _ _)
  have h1 := measureReal_singleton_add_singleton_of_pair μ hne hsupp
  rw [ofDensity_real_singleton_lt_iff μ hf h0 hb, integral_toReal_eq_sum μ,
    sum_toReal_mul_of_pair μ hne hsupp]
  constructor <;> intro h <;> nlinarith

/-- Under two bases carried by the same two points, at which the density is positive, the mass of
a point after reweighting is strictly increasing in its base mass. -/
theorem ofDensity_real_singleton_lt_ofDensity_of_pair {ν : Measure β} [IsProbabilityMeasure ν]
    (hν : ∀ c, ν {c} ≠ 0 → c = b ∨ c = b') (hfb : f a b ≠ 0) (hfb' : f a b' ≠ 0)
    (hμν : μ.real {b} < ν.real {b}) :
    (ofDensity μ f a).real {b} < (ofDensity ν f a).real {b} := by
  have ha : 0 < (f a b).toReal := ENNReal.toReal_pos hfb (hf b)
  have hb : 0 < (f a b').toReal := ENNReal.toReal_pos hfb' (hf b')
  have hμ0 : 0 ≤ μ.real {b} := measureReal_nonneg
  have hν1 : ν.real {b} ≤ 1 := measureReal_le_one
  rw [ofDensity_real_singleton μ f a hf, ofDensity_real_singleton ν f a hf,
    sum_toReal_mul_of_pair μ hne hsupp, sum_toReal_mul_of_pair ν hne hν,
    div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [mul_pos (mul_pos ha hb) (sub_pos.2 hμν)]

end Reweight

/-! ### Changing the density and the base -/

/-- At the indicator of a measurable set the row is the base measure conditioned on the set. -/
theorem ofDensity_indicator_one_apply (μ : Measure β) (s : α → Set β) (a : α)
    (hs : MeasurableSet (s a)) : ofDensity μ (fun a ↦ (s a).indicator 1) a = μ[|s a] := by
  rw [ofDensity_apply, withDensity_indicator_one hs]
  simp only [ProbabilityTheory.cond, Measure.restrict_univ, Measure.restrict_apply_univ]

theorem ofDensity_div [Countable β] [MeasurableSingletonClass β] (μ : Measure β)
    [IsFiniteMeasure μ] (hμ : ∀ b, μ {b} ≠ 0) (ν : α → Measure β) (a : α) :
    ofDensity μ (fun a b ↦ ν a {b} / μ {b}) a = (ν a)[|Set.univ] := by
  rw [ofDensity_apply]
  congr 1
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [withDensity_apply _ (.singleton b), lintegral_singleton,
    ENNReal.div_mul_cancel (hμ b) (measure_ne_top μ _)]

theorem ofDensity_map {γ : Type*} [MeasurableSpace γ] (μ : Measure β) {f : α → γ → ℝ≥0∞}
    {g : β → γ} {a : α} (hf : AEMeasurable (f a) (μ.map g)) (hg : AEMeasurable g μ) :
    (ofDensity μ (fun a ↦ f a ∘ g) a).map g = ofDensity (μ.map g) f a := by
  rw [ofDensity_apply, ofDensity_apply, ← Measure.map_withDensity_comp hf hg,
    cond_map (hg.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)) .univ,
    Set.preimage_univ]

/-- Bayes' rule. With a kernel's likelihood of the observation as density against the prior, the
row at an observation of positive marginal is the posterior. -/
theorem ofDensity_apply_eq_posterior [StandardBorelSpace β] [Nonempty β] (κ : Kernel β α)
    [IsFiniteKernel κ] (μ : Measure β) [IsFiniteMeasure μ] {a : α} (ha : (κ ∘ₘ μ) {a} ≠ 0) :
    ofDensity μ (fun a b ↦ κ b {a}) a = (κ†μ) a := by
  rw [ofDensity_apply, posterior_apply_eq_smul_withDensity κ μ ha, cond, Measure.restrict_univ,
    withDensity_apply _ .univ, Measure.restrict_univ,
    ← Measure.bind_apply (.singleton a) κ.aemeasurable]

end ProbabilityTheory.Kernel
