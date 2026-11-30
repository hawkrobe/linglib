/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Conditional probability

Lemmas on mathlib's conditional measure `μ[|s]` that mathlib does not state: the real-valued
form of `cond_apply`, pushforwards and products, invariance under scaling with the composition
of two Bayesian updates, nested events (ratios, the chain rule, and conditioning up to null
sets), thresholds on a conditional probability, and the almost-everywhere filter of a
conditioned measure.

## Implementation notes

The real-valued, scaling and nested-event lemmas are `[UPSTREAM]` candidates for
`Mathlib/Probability/ConditionalProbability.lean` and compile under its imports. The pushforward,
product and density lemmas need `AEMeasurable.restrict`, `Measure.prod` and
`Measure.withDensity`, which that file does not import.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

/-! ### Evaluation lemmas for conditionals -/

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s : Set Ω}

theorem cond_real_apply (hs : MeasurableSet s) (e : Set Ω) :
    μ[|s].real e = μ.real (s ∩ e) / μ.real s := by
  simp only [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]

/-- Conditioning on a point of positive finite mass gives the point mass. -/
theorem cond_singleton {a : Ω} (h₀ : μ {a} ≠ 0) (h : μ {a} ≠ ∞) : μ[|{a}] = Measure.dirac a := by
  rw [cond, Measure.restrict_singleton, smul_smul, ENNReal.inv_mul_cancel h₀ h, one_smul]

end ProbabilityTheory

/-! ### Pushforwards and products -/

namespace ProbabilityTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}

theorem cond_map {f : Ω → Ω'} (hf : AEMeasurable f μ) {s : Set Ω'} (hs : MeasurableSet s) :
    (μ.map f)[|s] = (μ[|f ⁻¹' s]).map f := by
  rw [cond, cond, Measure.map_smul _ hf.restrict, Measure.restrict_map_of_aemeasurable hf hs,
    Measure.map_apply_of_aemeasurable hf hs]

variable (μ) in
theorem cond_prod_preimage_fst [SFinite μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (s : Set Ω) : (μ.prod ν)[|Prod.fst ⁻¹' s] = μ[|s].prod ν := by
  rw [cond, cond, Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ, ← Set.prod_univ,
    Measure.prod_prod, measure_univ, mul_one]

variable (μ) in
/-- Conditioning a product measure on a rectangle conditions each factor on its side. -/
theorem cond_prod [SFinite μ] (ν : Measure Ω') [SFinite ν] (s : Set Ω) (t : Set Ω') :
    (μ.prod ν)[|s ×ˢ t] = μ[|s].prod ν[|t] := by
  rcases eq_or_ne (μ s) 0 with hs | hs
  · rw [cond_eq_zero_of_meas_eq_zero hs, Measure.zero_prod,
      cond_eq_zero_of_meas_eq_zero (by rw [Measure.prod_prod, hs, zero_mul])]
  rcases eq_or_ne (ν t) 0 with ht | ht
  · rw [cond_eq_zero_of_meas_eq_zero ht, Measure.prod_zero,
      cond_eq_zero_of_meas_eq_zero (by rw [Measure.prod_prod, ht, mul_zero])]
  rw [cond, cond, cond, Measure.prod_prod, ← Measure.prod_restrict, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ENNReal.mul_inv (.inl hs) (.inr ht)]

end ProbabilityTheory

/-! ### Sequential conditioning

Conditioning is scale-invariant, so two Bayesian updates compose: reweighting by `f`,
normalizing, reweighting by `g` and normalizing again is one reweighting by `f * g`. -/

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

theorem cond_smul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (μ : Measure Ω) (s : Set Ω) :
    (c • μ)[|s] = μ[|s] := by
  simp only [cond, smul_apply, smul_eq_mul, Measure.restrict_smul, smul_smul]
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hc), mul_right_comm, ENNReal.inv_mul_cancel hc0 hc,
    one_mul]

theorem cond_eq_of_restrict_eq {μ ν : Measure Ω} {s : Set Ω} (h : μ.restrict s = ν.restrict s) :
    μ[|s] = ν[|s] := by
  rw [cond, cond, ← Measure.restrict_apply_self μ, ← Measure.restrict_apply_self ν, h]

/-- Reweighting by a density that is almost everywhere a positive finite constant on an event does
not change the measure conditioned on the event. -/
theorem cond_withDensity_of_ae_eq (μ : Measure Ω) {f : Ω → ℝ≥0∞} {s : Set Ω}
    (hs : MeasurableSet s) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞)
    (h : ∀ᵐ ω ∂μ.restrict s, f ω = c) : (μ.withDensity f)[|s] = μ[|s] := by
  refine (cond_eq_of_restrict_eq ?_).trans (cond_smul hc0 hc μ s)
  rw [restrict_withDensity hs, withDensity_congr_ae h, withDensity_const, Measure.restrict_smul]

theorem cond_withDensity_of_forall_mem_eq (μ : Measure Ω) {f : Ω → ℝ≥0∞} {s : Set Ω}
    (hs : MeasurableSet s) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (h : ∀ ω ∈ s, f ω = c) :
    (μ.withDensity f)[|s] = μ[|s] :=
  cond_withDensity_of_ae_eq μ hs hc0 hc (ae_restrict_of_forall_mem hs h)

theorem cond_univ_withDensity_mul (μ : Measure Ω) {f g : Ω → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hfin : μ.withDensity f Set.univ ≠ ∞) :
    (((μ.withDensity f)[|Set.univ]).withDensity g)[|Set.univ] =
      (μ.withDensity (f * g))[|Set.univ] := by
  rw [withDensity_mul μ hf hg]
  rcases eq_or_ne (μ.withDensity f Set.univ) 0 with h0 | h0
  · rw [Measure.measure_univ_eq_zero.1 h0,
      cond_eq_zero_of_meas_eq_zero (μ := (0 : Measure Ω)) (s := Set.univ) (by simp)]
  · have hc : (μ.withDensity f)[|Set.univ] = (μ.withDensity f Set.univ)⁻¹ • μ.withDensity f := by
      rw [cond, Measure.restrict_univ]
    rw [hc, withDensity_smul_measure,
      cond_smul (ENNReal.inv_ne_zero.2 hfin) (ENNReal.inv_ne_top.2 h0)]

end ProbabilityTheory

/-! ### Nested events

The conditional of an event given a larger one is the ratio of their masses, and conditionals of
nested events chain. Conditioning sees an event only up to a null set, so conditioning on an event
almost contained in another is conditioning the conditional, and the two conditionals are then
comparable. -/

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r s t : Set Ω}

theorem cond_apply_of_subset (hs : MeasurableSet s) (hts : t ⊆ s) : μ[t | s] = μ t / μ s := by
  rw [cond_apply hs, Set.inter_eq_right.2 hts, ENNReal.div_eq_inv_mul]

theorem cond_mul_cond_of_subset (hr : MeasurableSet r) (hs : MeasurableSet s) (hsr : s ⊆ r)
    (hts : t ⊆ s) : μ[s | r] * μ[t | s] = μ[t | r] := by
  rw [cond_apply_of_subset hr hsr, cond_apply_of_subset hs hts,
    cond_apply_of_subset hr (hts.trans hsr)]
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [h0, measure_mono_null hts h0]
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [htop, top_le_iff.1 (htop ▸ measure_mono hsr)]
  · rw [mul_comm, ENNReal.div_mul_div_cancel h0 htop]

theorem cond_congr_set (h : s =ᵐ[μ] t) : μ[|s] = μ[|t] := by
  rw [cond, cond, measure_congr h, Measure.restrict_congr_set h]

variable [IsFiniteMeasure μ]

theorem cond_cond_of_ae_le (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ≤ᵐ[μ] t) :
    μ[|t][|s] = μ[|s] := by
  rw [cond_cond_eq_cond_inter ht hs, Set.inter_comm]
  exact cond_congr_set (Filter.inter_eventuallyEqSet_left.2 hst)

theorem ae_cond_mem_iff (hs : MeasurableSet s) : (∀ᵐ x ∂μ[|s], x ∈ t) ↔ s ≤ᵐ[μ] t := by
  rw [cond, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)),
    ae_restrict_iff' hs]
  rfl

theorem cond_absolutelyContinuous_cond_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ[|s] ≪ μ[|t] ↔ s ≤ᵐ[μ] t :=
  ⟨fun h ↦ (ae_cond_mem_iff hs).1 (h.ae_le (ae_cond_mem ht)), fun h ↦
    cond_cond_of_ae_le hs ht h ▸ cond_absolutelyContinuous⟩

/-! ### Thresholds

A conditional probability clears a threshold when the joint mass clears that share of the
conditioning event, and it is `0` or `1` when the conditioning event lies almost surely outside
or inside the event. -/

theorem lt_cond_iff_mul_lt (hs : MeasurableSet s) {c : ℝ≥0∞} :
    c < μ[t | s] ↔ c * μ s < μ (s ∩ t) := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [cond_eq_zero_of_meas_eq_zero h0, h0, measure_mono_null Set.inter_subset_left h0]
  · rw [cond_apply hs, ← ENNReal.div_eq_inv_mul,
      ENNReal.lt_div_iff_mul_lt (.inl h0) (.inl (measure_ne_top _ _))]

theorem cond_apply_eq_zero_iff (hs : MeasurableSet s) : μ[t | s] = 0 ↔ s ≤ᵐ[μ] tᶜ :=
  measure_eq_zero_iff_ae_notMem.trans (ae_cond_mem_iff (t := tᶜ) hs)

/-- The measure of a set is the sum of its measures within the fibres of a variable with
finitely many values. -/
theorem sum_measure_preimage_singleton_inter {β : Type*} [Fintype β] {X : Ω → β}
    (hX : ∀ b, MeasurableSet (X ⁻¹' {b})) (μ : Measure Ω) (s : Set Ω) :
    ∑ b, μ (X ⁻¹' {b} ∩ s) = μ s := by
  simp_rw [← Measure.restrict_apply (hX _)]
  rw [sum_measure_preimage_singleton _ fun b _ ↦ hX b, Finset.coe_univ, Set.preimage_univ,
    Measure.restrict_apply_univ]

/-- The law of total probability over the values of a variable with finitely many values. -/
theorem sum_cond_mul_measure_preimage_singleton {β : Type*} [Fintype β] {X : Ω → β}
    (hX : ∀ b, MeasurableSet (X ⁻¹' {b})) (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω) :
    ∑ b, μ[s | X ⁻¹' {b}] * μ (X ⁻¹' {b}) = μ s := by
  simp_rw [cond_mul_eq_inter (hX _)]
  exact sum_measure_preimage_singleton_inter hX μ s

omit [IsFiniteMeasure μ] in
/-- What holds almost everywhere under the measure conditioned on `s` is what holds almost
everywhere on `s`. An event of measure zero gives the trivial filter on both sides. -/
theorem ae_cond_eq_inf_principal (hs : MeasurableSet s) (hfin : μ s ≠ ∞) :
    ae μ[|s] = ae μ ⊓ Filter.principal s := by
  rcases eq_or_ne (μ s) 0 with h | h
  · rw [cond_eq_zero_of_meas_eq_zero h, ae_zero, eq_comm, Filter.inf_principal_eq_bot]
    exact compl_mem_ae_iff.2 h
  · rw [cond, Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.2 hfin), ae_restrict_eq hs]

/-- When every point has positive measure, what holds almost everywhere under the measure
conditioned on `s` is what holds throughout `s`. -/
theorem ae_cond_eq_principal (hs : MeasurableSet s) (hμ : ∀ x, μ {x} ≠ 0) :
    ae μ[|s] = Filter.principal s := by
  ext t
  rw [mem_ae_iff, cond_apply_eq_zero_iff hs, compl_compl, ae_subset, Filter.mem_principal]
  refine ⟨fun h x hx ↦ by_contra fun hxt ↦ ?_,
    fun h ↦ by rw [Set.sdiff_eq_empty.2 h, measure_empty]⟩
  have hx' : {x} ⊆ s \ t := Set.singleton_subset_iff.2 ⟨hx, hxt⟩
  exact hμ x (measure_mono_null hx' h)

theorem cond_apply_eq_one_iff (hs : MeasurableSet s) (ht : MeasurableSet t) (hcs : μ s ≠ 0) :
    μ[t | s] = 1 ↔ s ≤ᵐ[μ] t :=
  have := cond_isProbabilityMeasure (μ := μ) hcs
  (mem_ae_iff_prob_eq_one ht).symm.trans (ae_cond_mem_iff hs)

end ProbabilityTheory
