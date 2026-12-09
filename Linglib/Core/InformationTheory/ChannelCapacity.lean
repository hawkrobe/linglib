/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Entropy.Basic
public import Linglib.Core.MeasureTheory.Measure.GeomMean
public import Linglib.Core.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Real
public import Linglib.Core.InformationTheory.Entropy.Tilted
public import Linglib.Core.Probability.Kernel.Posterior
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Channel capacity

A channel from inputs `C` to outputs `W` is a Markov kernel `κ : Kernel C W`. An input distribution
`μ` induces the joint law `μ ⊗ₘ κ` and the output marginal `κ ∘ₘ μ`, and the capacity
`InformationTheory.channelCapacity` of the channel is the supremum over input distributions of the
mutual information `Im[μ ⊗ₘ κ]`.

Over finite alphabets the mutual information [is the input
average](##InformationTheory.measureMutualInfo_compProd) of the divergence of each row `κ c` from
the output marginal, and averaging the divergence from any other reference measure [overshoots
it](##InformationTheory.sum_mul_toReal_klDiv) by the divergence of the output marginal from that
reference (the compensation identity). An input distribution [achieves
capacity](##InformationTheory.measureMutualInfo_compProd_eq_channelCapacity) when no row lies
farther from its output marginal than the information it conveys.

Each row's divergence is also the row's expected log posterior of its input less the input's log
prior, and the Bayesian decoder [maximizes](##InformationTheory.sum_mul_integral_log_le) that
expected log posterior. Hence, taking a fixed input distribution's expected log posteriors as the
exponent, the expected exponent plus the entropy of every input distribution is at most its mutual
information, with equality at the fixed distribution. The Blahut–Arimoto update
`InformationTheory.blahutArimoto` gives each input mass proportional to the geometric mean of its
posterior under its row, which on an input distribution of positive mass everywhere [is the counting
measure tilted](##InformationTheory.blahutArimoto_eq_tilted) by that exponent. By the Gibbs
variational principle the capacity-achieving input distributions of positive mass everywhere [are
exactly](##InformationTheory.eq_channelCapacity_iff_eq_tilted) these tilts, that is, [the fixed
points](##InformationTheory.eq_blahutArimoto_iff) of the update among them, and at such a fixed
point every row lies at divergence exactly the capacity from the output marginal. An input of mass
zero that shares an output with the inputs in use [keeps mass
zero](##InformationTheory.blahutArimoto_apply_singleton_eq_zero), so the characterization of the
fixed points is confined to input distributions of positive mass everywhere.

## References

* [C. E. Shannon, *A Mathematical Theory of Communication* (1948)][shannon-1948]
* [R. E. Blahut, *Computation of channel capacity and rate-distortion functions*
  (1972)][blahut-1972]
* [S. Arimoto, *An algorithm for computing the capacity of arbitrary discrete memoryless
  channels* (1972)][arimoto-1972]
* [T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006)][cover-thomas-2006]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace InformationTheory

variable {C W : Type*} [MeasurableSpace C] [MeasurableSpace W] [Fintype C] [Fintype W]
  [MeasurableSingletonClass C] [MeasurableSingletonClass W]

/-- The capacity of a channel is the supremum over input distributions of the mutual information
between its input and output. -/
noncomputable def channelCapacity (κ : Kernel C W) : ℝ :=
  ⨆ μ : ProbabilityMeasure C, Im[(μ : Measure C) ⊗ₘ κ]

/-- The Blahut–Arimoto update of an input distribution gives each input mass proportional to the
geometric mean, under its row of the channel, of its posterior given the output,
`∏ w, q(c | w) ^ κ(w | c)` ([blahut-1972], [arimoto-1972]). -/
noncomputable def blahutArimoto [Nonempty C] (κ : Kernel C W) [IsFiniteKernel κ] (μ : Measure C)
    [IsFiniteMeasure μ] : Measure C :=
  Kernel.ofWeights (fun (_ : Unit) c ↦ (κ c).geomMean fun w ↦ (κ†μ) w {c}) ()

variable (κ : Kernel C W) [IsMarkovKernel κ] (μ : Measure C) [IsProbabilityMeasure μ]

omit [Fintype W] [MeasurableSingletonClass W] in
theorem condEntropy_snd_fst_compProd :
    H[Prod.snd | Prod.fst ; μ ⊗ₘ κ] = ∑ c, μ.real {c} * Hm[κ c] := by
  rw [condEntropy_eq_sum _ measurable_fst]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfst : (μ ⊗ₘ κ).real (Prod.fst ⁻¹' {c}) = μ.real {c} := by
    rw [measureReal_def, ← Measure.fst_apply (.singleton c), Measure.fst_compProd, measureReal_def]
  rw [hfst]
  rcases eq_or_ne (μ {c}) 0 with h | h
  · simp [measureReal_def, h]
  · rw [entropy_def, Measure.map_snd_cond_fst_compProd μ κ h]

private theorem measureMutualInfo_compProd_eq_sum :
    Im[μ ⊗ₘ κ] = ∑ c, μ.real {c} * ∑ w, (κ c).real {w}
      * log ((κ c).real {w} / (κ ∘ₘ μ).real {w}) := by
  rw [measureMutualInfo_eq_toReal_klDiv,
    toReal_klDiv_eq_sum_log_div (Measure.absolutelyContinuous_fst_prod_snd _),
    Measure.fst_compProd, Measure.snd_compProd, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Measure.compProd_real_singleton, Measure.prod_real_singleton]
  obtain hc | hc := eq_or_ne (μ.real {c}) 0
  · simp [hc]
  · rw [mul_div_mul_left _ _ hc, mul_assoc]

/-- The compensation identity. Averaging the divergence of the rows of a channel from a
reference measure overshoots the mutual information by the divergence of the output marginal
from that reference. -/
theorem sum_mul_toReal_klDiv (q : Measure W) [IsProbabilityMeasure q]
    (hq : ∀ c, μ {c} ≠ 0 → κ c ≪ q) :
    ∑ c, μ.real {c} * (klDiv (κ c) q).toReal = Im[μ ⊗ₘ κ] + (klDiv (κ ∘ₘ μ) q).toReal := by
  have key (c : C) (w : W) :
      μ.real {c} * ((κ c).real {w} * log ((κ c).real {w} / q.real {w}))
        = μ.real {c} * ((κ c).real {w} * log ((κ c).real {w} / (κ ∘ₘ μ).real {w}))
          + μ.real {c} * (κ c).real {w} * log ((κ ∘ₘ μ).real {w} / q.real {w}) := by
    obtain h0 | h0 := eq_or_ne (μ.real {c} * (κ c).real {w}) 0
    · rcases mul_eq_zero.mp h0 with h | h <;> simp [h]
    obtain ⟨hc, hk⟩ := mul_ne_zero_iff.mp h0
    have hq : q.real {w} ≠ 0 := by
      rw [Ne, measureReal_eq_zero_iff (measure_ne_top _ _)] at hc hk ⊢
      exact fun h ↦ hk (hq c hc h)
    have hr : (κ ∘ₘ μ).real {w} ≠ 0 := by
      refine (lt_of_lt_of_le (lt_of_le_of_ne (by positivity) (Ne.symm h0)) ?_).ne'
      rw [Measure.comp_real_singleton]
      exact Finset.single_le_sum (f := fun c ↦ μ.real {c} * (κ c).real {w})
        (fun _ _ ↦ by positivity) (Finset.mem_univ c)
    rw [← div_mul_div_cancel₀ hr, log_mul (div_ne_zero hk hr) (div_ne_zero hr hq)]
    ring
  have hac : κ ∘ₘ μ ≪ q := by
    refine (Measure.AbsolutelyContinuous.comp_left (η := Kernel.const C q) μ
      (ae_iff_of_countable.2 hq)).trans ?_
    rw [Measure.const_comp]
    exact Measure.smul_absolutelyContinuous
  rw [measureMutualInfo_compProd_eq_sum, toReal_klDiv_eq_sum_log_div hac]
  calc ∑ c, μ.real {c} * (klDiv (κ c) q).toReal
      = ∑ c, ∑ w, μ.real {c} * ((κ c).real {w} * log ((κ c).real {w} / q.real {w})) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        obtain hc | hc := eq_or_ne (μ {c}) 0
        · simp [measureReal_def, hc]
        · rw [toReal_klDiv_eq_sum_log_div (hq c hc), Finset.mul_sum]
    _ = _ := by
        simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun c w ↦ μ.real {c} * (κ c).real {w}
          * log ((κ ∘ₘ μ).real {w} / q.real {w}))]
        simp_rw [← Finset.sum_mul, ← Measure.comp_real_singleton]

/-- Mutual information across a channel is the input average of the divergence of each row from
the output marginal. -/
theorem measureMutualInfo_compProd :
    Im[μ ⊗ₘ κ] = ∑ c, μ.real {c} * (klDiv (κ c) (κ ∘ₘ μ)).toReal := by
  rw [sum_mul_toReal_klDiv κ μ _ fun c hc ↦ κ.absolutelyContinuous_comp μ hc, klDiv_self,
    ENNReal.toReal_zero, add_zero]

/-- A deterministic channel carries the entropy of its output. -/
theorem measureMutualInfo_compProd_deterministic {f : C → W} (hf : Measurable f) :
    Im[μ ⊗ₘ Kernel.deterministic f hf] = Hm[μ.map f] := by
  rw [Measure.compProd_deterministic hf, ← entropy_def]
  exact (mutualInfo_eq_measureMutualInfo measurable_id hf μ).symm.trans
    ((mutualInfo_comm μ measurable_id hf).trans (mutualInfo_comp_self (X := id) μ measurable_id f))

theorem measureMutualInfo_compProd_le_log_card : Im[μ ⊗ₘ κ] ≤ log (Fintype.card W) :=
  (measureMutualInfo_le_measureEntropy_snd _).trans (measureEntropy_le_log_card _)

theorem channelCapacity_le_log_card : channelCapacity κ ≤ log (Fintype.card W) :=
  Real.iSup_le (fun μ ↦ measureMutualInfo_compProd_le_log_card κ μ) (log_natCast_nonneg _)

theorem channelCapacity_nonneg : 0 ≤ channelCapacity κ :=
  Real.iSup_nonneg fun _ ↦ measureMutualInfo_nonneg _

/-- The input average of the entropies of a channel's rows is the entropy of its output less the
mutual information. -/
theorem sum_mul_measureEntropy :
    ∑ c, μ.real {c} * Hm[κ c] = Hm[κ ∘ₘ μ] - Im[μ ⊗ₘ κ] := by
  have h := mutualInfo_eq_entropy_sub_condEntropy (μ ⊗ₘ κ) measurable_snd measurable_fst
  rw [mutualInfo_comm _ measurable_snd measurable_fst,
    mutualInfo_eq_measureMutualInfo measurable_fst measurable_snd,
    show (fun p : C × W ↦ (p.1, p.2)) = id from rfl, Measure.map_id,
    condEntropy_snd_fst_compProd] at h
  have h' : H[Prod.snd ; μ ⊗ₘ κ] = Hm[κ ∘ₘ μ] := by rw [← Measure.snd_compProd]; rfl
  linarith

/-- The output average of the entropies of a channel's posterior is the entropy of its input less
the mutual information. -/
theorem sum_mul_measureEntropy_posterior [Nonempty C] :
    ∑ w, (κ ∘ₘ μ).real {w} * Hm[(κ†μ) w] = Hm[μ] - Im[μ ⊗ₘ κ] := by
  rw [sum_mul_measureEntropy, posterior_comp_self, compProd_posterior_eq_map_swap,
    measureMutualInfo_map_swap]

theorem measureMutualInfo_compProd_le_channelCapacity : Im[μ ⊗ₘ κ] ≤ channelCapacity κ :=
  le_ciSup (f := fun μ : ProbabilityMeasure C ↦ Im[(μ : Measure C) ⊗ₘ κ])
    ⟨log (Fintype.card W), by
      rintro _ ⟨μ, rfl⟩
      exact measureMutualInfo_compProd_le_log_card κ μ⟩ ⟨μ, inferInstance⟩

theorem measureMutualInfo_compProd_eq_channelCapacity
    (h : ∀ c, klDiv (κ c) (κ ∘ₘ μ) ≤ ENNReal.ofReal (Im[μ ⊗ₘ κ])) :
    Im[μ ⊗ₘ κ] = channelCapacity κ := by
  refine le_antisymm (measureMutualInfo_compProd_le_channelCapacity κ μ)
    (Real.iSup_le (fun ν ↦ ?_) (measureMutualInfo_nonneg _))
  have hac (c : C) : κ c ≪ κ ∘ₘ μ := by
    by_contra hc
    exact ENNReal.ofReal_ne_top (top_le_iff.mp (klDiv_of_not_ac hc ▸ h c))
  calc Im[(ν : Measure C) ⊗ₘ κ]
      ≤ ∑ c, (ν : Measure C).real {c} * (klDiv (κ c) (κ ∘ₘ μ)).toReal := by
        rw [sum_mul_toReal_klDiv κ ν (κ ∘ₘ μ) fun c _ ↦ hac c]
        exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    _ ≤ ∑ c, (ν : Measure C).real {c} * Im[μ ⊗ₘ κ] :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (ENNReal.toReal_le_of_le_ofReal (measureMutualInfo_nonneg _) (h c)) measureReal_nonneg
    _ = Im[μ ⊗ₘ κ] := by
        rw [← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]

theorem toReal_klDiv_eq_integral_log_sub [Nonempty C] {c : C} (hc : μ {c} ≠ 0) :
    (klDiv (κ c) (κ ∘ₘ μ)).toReal = ∫ w, log (((κ†μ) w).real {c}) ∂(κ c) - log (μ.real {c}) := by
  have hpc : μ.real {c} ≠ 0 := by rwa [Ne, measureReal_eq_zero_iff (measure_ne_top _ _)]
  rw [toReal_klDiv_eq_sum_log_div (κ.absolutelyContinuous_comp μ hc), integral_fintype .of_finite,
    show log (μ.real {c}) = ∑ w, (κ c).real {w} * log (μ.real {c}) by
      rw [← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul],
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  obtain hk | hk := eq_or_ne ((κ c).real {w}) 0
  · simp [hk]
  have hw' : (κ ∘ₘ μ).real {w} ≠ 0 := by
    rw [Measure.comp_real_singleton]
    refine (lt_of_lt_of_le (mul_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm hpc))
      (lt_of_le_of_ne measureReal_nonneg (Ne.symm hk))) ?_).ne'
    exact Finset.single_le_sum (f := fun c ↦ μ.real {c} * (κ c).real {w})
      (fun _ _ ↦ by positivity) (Finset.mem_univ c)
  have hw : (κ ∘ₘ μ) {w} ≠ 0 := by rwa [Ne, ← measureReal_eq_zero_iff (measure_ne_top _ _)]
  rw [smul_eq_mul, posterior_real_singleton κ μ hw, log_div (mul_ne_zero hpc hk) hw',
    log_mul hpc hk, log_div hk hw']
  ring

/-- The Bayesian decoder maximizes the expected log score of the input. No decoder that charges
every input the posterior charges does better, even one that gives no guess at some outputs. -/
theorem sum_mul_integral_log_le [Nonempty C] (φ : W → Measure C)
    [∀ w, IsZeroOrProbabilityMeasure (φ w)] (hφ : ∀ w, (κ ∘ₘ μ) {w} ≠ 0 → (κ†μ) w ≪ φ w) :
    ∑ c, μ.real {c} * ∫ w, log ((φ w).real {c}) ∂(κ c)
      ≤ ∑ c, μ.real {c} * ∫ w, log (((κ†μ) w).real {c}) ∂(κ c) := by
  rw [← sub_nonneg]
  have key : ∑ c, μ.real {c} * ∫ w, log (((κ†μ) w).real {c}) ∂(κ c)
        - ∑ c, μ.real {c} * ∫ w, log ((φ w).real {c}) ∂(κ c)
      = ∑ w, (κ ∘ₘ μ).real {w} * (klDiv ((κ†μ) w) (φ w)).toReal := by
    simp only [integral_fintype .of_finite, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hb (c : C) : μ.real {c} * ((κ c).real {w} * log (((κ†μ) w).real {c}))
          - μ.real {c} * ((κ c).real {w} * log ((φ w).real {c}))
        = (κ ∘ₘ μ).real {w} * (((κ†μ) w).real {c}
          * (log (((κ†μ) w).real {c}) - log ((φ w).real {c}))) := by
      linear_combination (log ((φ w).real {c}) - log (((κ†μ) w).real {c}))
        * comp_real_mul_posterior_real κ μ c w
    simp_rw [hb, ← Finset.mul_sum]
    obtain hw | hw := eq_or_ne ((κ ∘ₘ μ) {w}) 0
    · rw [measureReal_def, hw, ENNReal.toReal_zero, zero_mul, zero_mul]
    have : IsProbabilityMeasure (φ w) := (eq_zero_or_isProbabilityMeasure (φ w)).resolve_left
      fun h0 ↦ NeZero.ne ((κ†μ) w) (Measure.measure_univ_eq_zero.1 (hφ w hw (by rw [h0]; rfl)))
    rw [toReal_klDiv_eq_sum_log_div (hφ w hw)]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    obtain hp | hp := eq_or_ne (((κ†μ) w).real {c}) 0
    · simp [hp]
    have hφc : (φ w).real {c} ≠ 0 := fun h ↦ hp <|
      (measureReal_eq_zero_iff (measure_ne_top _ _)).2
        (hφ w hw ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h))
    rw [log_div hp hφc]
  rw [key]
  exact Finset.sum_nonneg fun w _ ↦ mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg

/-! ### The Blahut–Arimoto fixed point -/

section BlahutArimoto

variable [Nonempty C]

instance : IsProbabilityMeasure (blahutArimoto κ μ) := by
  obtain ⟨c, hc⟩ := Measure.exists_measure_singleton_ne_zero μ
  unfold blahutArimoto
  exact Kernel.isProbabilityMeasure_ofWeights ⟨c, Measure.geomMean_ne_zero fun w hw ↦
    (posterior_apply_singleton_ne_zero_iff κ μ (Measure.comp_apply_singleton_ne_zero κ μ hc hw)
      c).2 ⟨hc, hw⟩⟩ fun _ ↦ Measure.geomMean_ne_top fun _ _ ↦ measure_ne_top _ _

/-- An input of mass zero that shares an output with the inputs in use keeps mass zero. -/
theorem blahutArimoto_apply_singleton_eq_zero {c : C} (hc : μ {c} = 0) {w : W}
    (hw : κ c {w} ≠ 0) (hμw : (κ ∘ₘ μ) {w} ≠ 0) : blahutArimoto κ μ {c} = 0 :=
  Kernel.ofWeights_apply_singleton_eq_zero (Measure.geomMean_eq_zero_iff.2
    ⟨w, hw, by rw [posterior_apply_singleton κ μ hμw, hc, zero_mul, ENNReal.zero_div]⟩)

/-- On an input distribution of positive mass everywhere, the Blahut–Arimoto update is the
counting measure tilted by each input's expected log posterior. -/
theorem blahutArimoto_eq_tilted (hμ : ∀ c, μ {c} ≠ 0) :
    blahutArimoto κ μ =
      Measure.count.tilted fun c ↦ ∫ w, log (((κ†μ) w).real {c}) ∂(κ c) := by
  unfold blahutArimoto
  refine Kernel.ofWeights_apply_eq_tilted Measure.count fun c ↦ ?_
  rw [Measure.count_singleton, one_mul, Measure.geomMean_eq_ofReal_exp_sum_log
      (fun w hw ↦ (posterior_apply_singleton_ne_zero_iff κ μ
        (Measure.comp_apply_singleton_ne_zero κ μ (hμ c) hw) c).2 ⟨hμ c, hw⟩)
      (fun _ _ ↦ measure_ne_top _ _), integral_fintype .of_finite]
  simp only [smul_eq_mul, measureReal_def]

private theorem measureMutualInfo_compProd_eq_sum_log :
    Im[μ ⊗ₘ κ] = ∑ c, μ.real {c}
      * (∫ w, log (((κ†μ) w).real {c}) ∂(κ c) - log (μ.real {c})) := by
  rw [measureMutualInfo_compProd]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain hc | hc := eq_or_ne (μ {c}) 0
  · simp [measureReal_def, hc]
  rw [toReal_klDiv_eq_integral_log_sub κ μ hc]

private theorem toReal_klDiv_of_eq_tilted
    (h : μ = Measure.count.tilted fun c ↦ ∫ w, log (((κ†μ) w).real {c}) ∂(κ c)) (c : C) :
    (klDiv (κ c) (κ ∘ₘ μ)).toReal
      = log (∑ c', exp (∫ w, log (((κ†μ) w).real {c'}) ∂(κ c'))) := by
  have hreal (c : C) :
      μ.real {c} = softmax (fun c ↦ ∫ w, log (((κ†μ) w).real {c}) ∂(κ c)) c := by
    rw [congrArg (·.real {c}) h]
    simp [tilted_real_singleton, softmax_apply]
  have hc : μ {c} ≠ 0 := by
    rw [← measureReal_ne_zero_iff (measure_ne_top _ _), hreal]
    exact (softmax_pos _ c).ne'
  rw [toReal_klDiv_eq_integral_log_sub κ μ hc, hreal, log_softmax]
  ring

/-- An input distribution achieves capacity with positive mass everywhere exactly when it is the
counting measure tilted by each input's expected log posterior. -/
theorem eq_channelCapacity_iff_eq_tilted :
    (Im[μ ⊗ₘ κ] = channelCapacity κ ∧ ∀ c, μ {c} ≠ 0) ↔
      μ = Measure.count.tilted fun c ↦ ∫ w, log (((κ†μ) w).real {c}) ∂(κ c) := by
  constructor
  · rintro ⟨h, hμ⟩
    -- every input distribution's expected value of `μ`'s expected log posterior, plus its entropy,
    -- is at most its mutual information, with equality at `μ`
    have hfe (ν : Measure C) [IsProbabilityMeasure ν] :
        ∫ c, ∫ w, log (((κ†μ) w).real {c}) ∂(κ c) ∂ν + Hm[ν] ≤ Im[ν ⊗ₘ κ] := by
      rw [integral_add_measureEntropy_eq_sum, measureMutualInfo_compProd_eq_sum_log]
      simp only [mul_sub, Finset.sum_sub_distrib, sub_le_sub_iff_right]
      refine sum_mul_integral_log_le κ ν (κ†μ) fun w hw ↦ ?_
      refine Measure.absolutelyContinuous_of_forall_singleton fun c hc ↦ ?_
      obtain ⟨c', hc', hk'⟩ : ∃ c', ν {c'} ≠ 0 ∧ κ c' {w} ≠ 0 := by
        by_contra! h0
        apply hw
        rw [Measure.comp_apply_singleton]
        refine Finset.sum_eq_zero fun c' _ ↦ ?_
        by_cases hν : ν {c'} = 0
        · rw [hν, zero_mul]
        · rw [h0 c' hν, mul_zero]
      have hμw : (κ ∘ₘ μ) {w} ≠ 0 := Measure.comp_apply_singleton_ne_zero κ μ (hμ c') hk'
      by_contra hne
      exact (posterior_apply_singleton_ne_zero_iff κ μ hμw c).2
        ⟨hμ c, ((posterior_apply_singleton_ne_zero_iff κ ν hw c).1 hne).2⟩ hc
    have hμeq : ∫ c, ∫ w, log (((κ†μ) w).real {c}) ∂(κ c) ∂μ + Hm[μ] = Im[μ ⊗ₘ κ] := by
      rw [integral_add_measureEntropy_eq_sum, measureMutualInfo_compProd_eq_sum_log]
    have : IsProbabilityMeasure (Measure.count.tilted
        fun c ↦ ∫ w, log (((κ†μ) w).real {c}) ∂(κ c)) := isProbabilityMeasure_tilted .of_finite
    refine (integral_add_measureEntropy_eq_log_sum_exp_iff μ _).1
      (le_antisymm (integral_add_measureEntropy_le_log_sum_exp μ _) ?_)
    linarith [measureEntropy_count_tilted fun c ↦ ∫ w, log (((κ†μ) w).real {c}) ∂(κ c),
      hfe (Measure.count.tilted fun c ↦ ∫ w, log (((κ†μ) w).real {c}) ∂(κ c)),
      measureMutualInfo_compProd_le_channelCapacity κ
        (Measure.count.tilted fun c ↦ ∫ w, log (((κ†μ) w).real {c}) ∂(κ c))]
  · intro h
    have hD := toReal_klDiv_of_eq_tilted κ μ h
    have hI : Im[μ ⊗ₘ κ] = log (∑ c', exp (∫ w, log (((κ†μ) w).real {c'}) ∂(κ c'))) := by
      rw [measureMutualInfo_compProd, Finset.sum_congr rfl fun c _ ↦ by rw [hD c],
        ← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]
    have hμ (c : C) : μ {c} ≠ 0 := by
      rw [h]
      exact fun h0 ↦ by simpa using absolutelyContinuous_tilted (μ := Measure.count) .of_finite h0
    refine ⟨measureMutualInfo_compProd_eq_channelCapacity κ μ fun c ↦ ?_, hμ⟩
    rw [hI, ← hD c, ENNReal.ofReal_toReal]
    exact klDiv_ne_top (κ.absolutelyContinuous_comp μ (hμ c)) .of_finite

/-- An input distribution of positive mass everywhere achieves capacity exactly when it is a fixed
point of the Blahut–Arimoto update ([blahut-1972], [arimoto-1972]). -/
theorem eq_blahutArimoto_iff (hμ : ∀ c, μ {c} ≠ 0) :
    Im[μ ⊗ₘ κ] = channelCapacity κ ↔ μ = blahutArimoto κ μ := by
  rw [blahutArimoto_eq_tilted κ μ hμ, ← eq_channelCapacity_iff_eq_tilted κ μ, and_iff_left hμ]

theorem toReal_klDiv_eq_channelCapacity (hμ : ∀ c, μ {c} ≠ 0)
    (h : Im[μ ⊗ₘ κ] = channelCapacity κ) (c : C) :
    (klDiv (κ c) (κ ∘ₘ μ)).toReal = channelCapacity κ := by
  have hD := toReal_klDiv_of_eq_tilted κ μ ((eq_channelCapacity_iff_eq_tilted κ μ).1 ⟨h, hμ⟩)
  rw [← h, measureMutualInfo_compProd, Finset.sum_congr rfl fun c _ ↦ by rw [hD c],
    ← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul, hD c]

end BlahutArimoto

end InformationTheory
