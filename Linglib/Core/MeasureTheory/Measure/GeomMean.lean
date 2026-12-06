/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.EReal.BigOperators

/-!
# Geometric means under a measure on a finite type

The geometric mean of a function `f` under a measure `μ` on a finite type is the product of the
values of `f`, each to the power of the mass of its atom. It is multiplicative and monotone in `f`,
a monotone monoid homomorphism. Under a probability measure it is the
exponential of the expected logarithm of `f`, so it is the value itself when `f` is constant on
the atoms of positive mass, and evaluation at a point under a point mass. Geometric means under two
measures commute, and the mean of the exponential of minus a function is the exponential of minus
its integral.

## Main definitions

* `MeasureTheory.Measure.geomMean`: the geometric mean `∏ a, f a ^ μ.real {a}`.
* `MeasureTheory.Measure.geomMeanHom`: the geometric mean as a monotone monoid homomorphism.

## Main results

* `MeasureTheory.Measure.geomMean_dirac`: under a point mass the mean is evaluation.
* `MeasureTheory.Measure.geomMean_prod`: under a product measure the mean is the iterated mean.
* `MeasureTheory.Measure.geomMean_of_forall_eq`: the mean of a function constant on the atoms of
  positive mass is that constant.
* `MeasureTheory.Measure.geomMean_eq_zero_iff`: the mean vanishes exactly when the function
  vanishes at an atom of positive mass.
* `MeasureTheory.Measure.geomMean_eq_ofReal_exp_sum_log`: the mean is the exponential of the
  expected logarithm.
* `MeasureTheory.Measure.log_geomMean`: its logarithm is the expected logarithm, in `EReal`, for any
  function.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [Fintype α] {μ : Measure α} {f g : α → ℝ≥0∞} {c : ℝ≥0∞}

/-- The geometric mean of a function on a finite type under a measure weights each value by the
mass of its atom. -/
noncomputable def geomMean (μ : Measure α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∏ a, f a ^ μ.real {a}

theorem geomMean_mul (μ : Measure α) (f g : α → ℝ≥0∞) :
    μ.geomMean (fun a ↦ f a * g a) = μ.geomMean f * μ.geomMean g := by
  simp only [geomMean, ENNReal.mul_rpow_of_nonneg _ _ measureReal_nonneg, Finset.prod_mul_distrib]

theorem geomMean_rpow (μ : Measure α) (f : α → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    μ.geomMean (fun a ↦ f a ^ r) = μ.geomMean f ^ r := by
  simp only [geomMean, ← ENNReal.prod_rpow_of_nonneg hr, ← ENNReal.rpow_mul, mul_comm r]

theorem geomMean_mono (h : ∀ a, f a ≤ g a) : μ.geomMean f ≤ μ.geomMean g :=
  Finset.prod_le_prod fun a _ ↦ ENNReal.rpow_le_rpow (h a) measureReal_nonneg

/-- The geometric mean under `μ` as a monotone monoid homomorphism. -/
noncomputable def geomMeanHom (μ : Measure α) : (α → ℝ≥0∞) →*o ℝ≥0∞ where
  toFun := μ.geomMean
  map_one' := by simp [geomMean]
  map_mul' := geomMean_mul μ
  monotone' _ _ h := geomMean_mono h

@[simp] theorem coe_geomMeanHom (μ : Measure α) : ⇑μ.geomMeanHom = μ.geomMean := rfl

theorem geomMean_congr (h : ∀ a, μ {a} ≠ 0 → f a = g a) : μ.geomMean f = μ.geomMean g :=
  Finset.prod_congr rfl fun a _ ↦ by
    rcases eq_or_ne (μ {a}) 0 with h0 | h0
    · rw [measureReal_def, h0, ENNReal.toReal_zero, ENNReal.rpow_zero, ENNReal.rpow_zero]
    · rw [h a h0]

theorem geomMean_ne_top (h : ∀ a, μ {a} ≠ 0 → f a ≠ ∞) : μ.geomMean f ≠ ∞ :=
  ENNReal.prod_ne_top fun a _ hf ↦ by
    rcases ENNReal.rpow_eq_top_iff.1 hf with ⟨-, hneg⟩ | ⟨hf, hpos⟩
    · exact measureReal_nonneg.not_gt hneg
    · refine h a (fun h0 ↦ ?_) hf
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
      exact lt_irrefl _ hpos

theorem geomMean_ne_zero (h : ∀ a, μ {a} ≠ 0 → f a ≠ 0) : μ.geomMean f ≠ 0 := fun h0 ↦ by
  obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.1 h0
  rcases ENNReal.rpow_eq_zero_iff.1 ha with ⟨hf, hpos⟩ | ⟨-, hneg⟩
  · refine h a (fun hμ ↦ ?_) hf
    rw [measureReal_def, hμ, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  · exact measureReal_nonneg.not_gt hneg

/-- The geometric mean vanishes exactly when the function vanishes at an atom of positive
mass. -/
theorem geomMean_eq_zero_iff [IsFiniteMeasure μ] :
    μ.geomMean f = 0 ↔ ∃ a, μ {a} ≠ 0 ∧ f a = 0 := by
  refine ⟨fun h ↦ by_contra fun hne ↦ geomMean_ne_zero (fun a hμ hf ↦ hne ⟨a, hμ, hf⟩) h,
    fun ⟨a, hμ, ha⟩ ↦ Finset.prod_eq_zero (Finset.mem_univ a) ?_⟩
  rw [ha, measureReal_def, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hμ (measure_ne_top μ _))]

/-- The geometric mean is the exponential of the expected logarithm, for a function that is
positive and finite at the atoms of positive mass. -/
theorem geomMean_eq_ofReal_exp_sum_log (h0 : ∀ a, μ {a} ≠ 0 → f a ≠ 0)
    (htop : ∀ a, μ {a} ≠ 0 → f a ≠ ∞) :
    μ.geomMean f = ENNReal.ofReal (Real.exp (∑ a, μ.real {a} * Real.log (f a).toReal)) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rcases eq_or_ne (μ.real {a}) 0 with h | h
  · simp [h]
  · have hμ : μ {a} ≠ 0 := fun h' ↦ h (by rw [measureReal_def, h', ENNReal.toReal_zero])
    have hpos : 0 < (f a).toReal := ENNReal.toReal_pos (h0 a hμ) (htop a hμ)
    rw [← ENNReal.ofReal_toReal (htop a hμ), ENNReal.ofReal_rpow_of_pos hpos,
      Real.rpow_def_of_pos hpos, ENNReal.toReal_ofReal hpos.le, mul_comm]

/-- The logarithm of the geometric mean is the expected logarithm, with `0 * ⊥ = 0` at an atom of
no mass and `⊥` at an atom of positive mass where the function vanishes. -/
theorem log_geomMean (μ : Measure α) (f : α → ℝ≥0∞) :
    ENNReal.log (μ.geomMean f) = ∑ a, (μ.real {a} : EReal) * ENNReal.log (f a) := by
  classical
  rw [geomMean]
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ENNReal.log_mul_add, ENNReal.log_rpow, ih]

/-- Under a product measure the geometric mean is the mean over the first factor of the means over
the second. -/
theorem geomMean_prod {β : Type*} [MeasurableSpace β] [Fintype β] (μ : Measure α) (ν : Measure β)
    [SFinite ν] (f : α × β → ℝ≥0∞) :
    (μ.prod ν).geomMean f = μ.geomMean fun a ↦ ν.geomMean fun b ↦ f (a, b) := by
  simp only [geomMean, Fintype.prod_prod_type, Measure.prod_real_singleton,
    ← ENNReal.prod_rpow_of_nonneg measureReal_nonneg, ← ENNReal.rpow_mul,
    mul_comm]

/-- Geometric means under two measures commute. -/
theorem geomMean_comm {β : Type*} [MeasurableSpace β] [Fintype β] (μ : Measure α) (ν : Measure β)
    (f : α → β → ℝ≥0∞) :
    (μ.geomMean fun a ↦ ν.geomMean (f a)) = ν.geomMean fun b ↦ μ.geomMean fun a ↦ f a b := by
  simp only [geomMean, ← ENNReal.prod_rpow_of_nonneg measureReal_nonneg, ← ENNReal.rpow_mul]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by rw [mul_comm]

variable [MeasurableSingletonClass α]

@[simp] theorem geomMean_const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ≥0∞) :
    μ.geomMean (fun _ ↦ c) = c := by
  rw [← ENNReal.log_eq_iff, log_geomMean, ← EReal.sum_mul_of_nonneg fun _ _ ↦ by positivity,
    ← EReal.coe_finsetSum, sum_measureReal_singleton]
  simp

/-- The geometric mean under a probability measure of a function constant on the atoms of
positive mass is that constant. -/
theorem geomMean_of_forall_eq [IsProbabilityMeasure μ] (h : ∀ a, μ {a} ≠ 0 → f a = c) :
    μ.geomMean f = c :=
  (geomMean_congr h).trans (geomMean_const μ c)

/-- The geometric mean under a probability measure of the indicator of a set is `1` when the
measure concentrates on the set and `0` otherwise. -/
theorem geomMean_indicator_one [IsProbabilityMeasure μ] (s : Set α)
    [Decidable (∀ᵐ a ∂μ, a ∈ s)] :
    μ.geomMean (s.indicator 1) = if ∀ᵐ a ∂μ, a ∈ s then 1 else 0 := by
  split_ifs with h
  · exact geomMean_of_forall_eq fun a ha ↦ Set.indicator_of_mem (ae_iff_of_countable.1 h a ha) 1
  · obtain ⟨a, ha, has⟩ : ∃ a, μ {a} ≠ 0 ∧ a ∉ s := by
      simpa [ae_iff_of_countable] using h
    exact geomMean_eq_zero_iff.2 ⟨a, ha, Set.indicator_of_notMem has 1⟩

/-- The geometric mean of the exponential of minus a function is the exponential of minus its
integral. -/
theorem geomMean_exp_neg [IsFiniteMeasure μ] (f : α → ℝ≥0∞) :
    (μ.geomMean fun a ↦ EReal.exp (-(f a : EReal))) =
      EReal.exp (-((∫⁻ a, f a ∂μ : ℝ≥0∞) : EReal)) := by
  rw [lintegral_fintype]
  by_cases h : ∃ a, μ {a} ≠ 0 ∧ f a = ∞
  · obtain ⟨a, ha, hf⟩ := h
    rw [geomMean_eq_zero_iff.2 ⟨a, ha, by simp [hf]⟩, ENNReal.sum_eq_top.2
      ⟨a, Finset.mem_univ a, by rw [hf, ENNReal.top_mul ha]⟩]
    simp
  · push Not at h
    have hterm (a : α) : f a * μ {a} ≠ ∞ := by
      rcases eq_or_ne (μ {a}) 0 with h0 | h0
      · simp [h0]
      · exact ENNReal.mul_ne_top (h a h0) (measure_ne_top _ _)
    rw [geomMean_congr (g := fun a ↦ ENNReal.ofReal (Real.exp (-(f a).toReal))) fun a ha ↦ by
        rw [← EReal.coe_ennreal_toReal (h a ha), ← EReal.coe_neg, EReal.exp_coe],
      geomMean_eq_ofReal_exp_sum_log (fun _ _ ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
        fun _ _ ↦ ENNReal.ofReal_ne_top,
      ← EReal.coe_ennreal_toReal (ENNReal.sum_ne_top.2 fun a _ ↦ hterm a), ← EReal.coe_neg,
      EReal.exp_coe, ENNReal.toReal_sum fun a _ ↦ hterm a, ← Finset.sum_neg_distrib]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, ENNReal.toReal_mul,
      measureReal_def, mul_comm, neg_mul]

/-- Under a point mass the geometric mean is evaluation at the point. -/
@[simp] theorem geomMean_dirac (a : α) (f : α → ℝ≥0∞) : (dirac a).geomMean f = f a :=
  geomMean_of_forall_eq fun a' ha' ↦ by
    rw [dirac_apply' a (measurableSet_singleton a')] at ha'
    rw [Set.mem_singleton_iff.1 (Set.mem_of_indicator_ne_zero ha')]

end MeasureTheory.Measure
