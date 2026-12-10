/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-!
# Dirac measures and their sums

A Dirac measure is a zero-one measure, and a measure concentrated at a point is a multiple of the
Dirac measure there; a probability measure carried by two points gives them masses summing to
one. Inclusion of sets is comparison of their measures under every measure. A nonzero measure on a
countable space charges some point. The measure `∑ b, w b • dirac b` on a finite type gives a set
the total weight of its points.
`[UPSTREAM]` candidate for `Mathlib/MeasureTheory/Measure/Dirac/Basic.lean`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Measure

section Dirac

variable {α : Type*} [MeasurableSpace α]

instance dirac.isZeroOneMeasure (a : α) : IsZeroOneMeasure (dirac a) :=
  ⟨fun _ _ ↦ dirac_apply_eq_zero_or_one⟩

/-- One set is included in another exactly when it has at most its measure under every
measure. -/
theorem _root_.MeasureTheory.subset_iff_forall_measure_le [MeasurableSingletonClass α]
    {s t : Set α} : s ⊆ t ↔ ∀ μ : Measure α, μ s ≤ μ t := by
  refine ⟨fun h μ ↦ measure_mono h, fun h a ha ↦ by_contra fun hat ↦ ?_⟩
  simpa [dirac_apply, ha, hat] using h (dirac a)

/-- A nonzero measure on a countable space charges some point. -/
theorem exists_measure_singleton_ne_zero [Countable α] (μ : Measure α) [NeZero μ] :
    ∃ a, μ {a} ≠ 0 := by
  simpa [ext_iff_singleton] using NeZero.ne μ

/-- A Dirac measure is absolutely continuous with respect to a measure that charges its point. -/
theorem dirac_absolutelyContinuous {μ : Measure α} {a : α} (h : μ {a} ≠ 0) : dirac a ≪ μ :=
  .mk fun s hs hμ ↦ by
    rw [dirac_apply' _ hs, Set.indicator_of_notMem fun ha ↦
      h (measure_mono_null (Set.singleton_subset_iff.2 ha) hμ)]

variable [MeasurableSingletonClass α] {μ : Measure α} {a : α}

/-- A measure is concentrated at a point iff it is a multiple of the Dirac measure there. -/
theorem ae_eq_iff_eq_smul_dirac : (∀ᵐ x ∂μ, x = a) ↔ μ = μ {a} • dirac a := by
  simpa using ae_mem_finset_iff (μ := μ) (s := {a})

/-- A probability measure is concentrated at a point iff it is the Dirac measure there. -/
theorem ae_eq_iff_eq_dirac [IsProbabilityMeasure μ] : (∀ᵐ x ∂μ, x = a) ↔ μ = dirac a := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 : μ {a} = 1 := (prob_compl_eq_zero_iff (measurableSet_singleton a)).1 (ae_iff.1 h)
  rw [ae_eq_iff_eq_smul_dirac.1 h, h1, one_smul]

alias ⟨eq_dirac_of_ae_eq, _⟩ := ae_eq_iff_eq_dirac

theorem eq_of_dirac_apply_singleton_ne_zero {a b : α} (h : dirac a {b} ≠ 0) : b = a := by
  rw [dirac_apply' a (measurableSet_singleton b)] at h
  exact (Set.mem_singleton_iff.1 (Set.mem_of_indicator_ne_zero h)).symm

end Dirac

section Pair

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]

/-- A probability measure on a finite type whose points of positive mass lie in `{a, b}` gives
those two points masses that sum to one. -/
theorem _root_.MeasureTheory.measureReal_singleton_add_singleton_of_pair (μ : Measure α)
    [IsProbabilityMeasure μ] {a b : α} (hab : a ≠ b) (hsupp : ∀ c, μ {c} ≠ 0 → c = a ∨ c = b) :
    μ.real {a} + μ.real {b} = 1 := by
  have h := measure_univ (μ := μ)
  rw [← Finset.coe_univ, ← sum_measure_singleton,
    Fintype.sum_eq_add a b hab (fun c hc ↦ of_not_not (mt (hsupp c) (not_or.mpr hc)))] at h
  rw [measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h, ENNReal.toReal_one]

/-- Two probability measures on two points that agree at one of them are equal. -/
theorem ext_of_measureReal_singleton_of_pair {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : α} (hab : a ≠ b) (hall : ∀ c, c = a ∨ c = b)
    (h : μ.real {a} = ν.real {a}) : μ = ν := by
  have hμ := measureReal_singleton_add_singleton_of_pair μ hab fun c _ ↦ hall c
  have hν := measureReal_singleton_add_singleton_of_pair ν hab fun c _ ↦ hall c
  refine ext_of_measureReal_singleton fun c ↦ ?_
  rcases hall c with rfl | rfl
  · exact h
  · linarith

end Pair

section FinsetSum

variable {β : Type*} [MeasurableSpace β] [Fintype β]

/-- Nonnegative real weights on a finite type with sum one give a probability measure. -/
theorem isProbabilityMeasure_finsetSum_ofReal_smul_dirac {w : β → ℝ} (hw : ∀ b, 0 ≤ w b)
    (h : ∑ b, w b = 1) : IsProbabilityMeasure (∑ b, ENNReal.ofReal (w b) • dirac b) :=
  ⟨by simp [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hw b, h]⟩

variable [MeasurableSingletonClass β]

/-- A finite sum of scaled Dirac measures gives a set the total weight of its points. -/
theorem finsetSum_smul_dirac_apply (w : β → ℝ≥0∞) (s : Set β) :
    (∑ b, w b • dirac b) s = ∑ b, s.indicator w b := by
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : b ∈ s <;> simp [hb]

/-- A finite sum of scaled Dirac measures gives a point its weight. -/
theorem finsetSum_smul_dirac_singleton {w : β → ℝ≥0∞} {a : β} :
    (∑ b, w b • dirac b) {a} = w a := by
  classical
  simp [Set.indicator_apply]

theorem finsetSum_smul_dirac_apply_finset (w : β → ℝ≥0∞) (s : Finset β) :
    (∑ b, w b • dirac b) ↑s = ∑ b ∈ s, w b := by
  rw [← sum_measure_singleton]
  simp only [finsetSum_smul_dirac_singleton]

theorem finsetSum_ofReal_smul_dirac_real_singleton {w : β → ℝ} (hw : ∀ b, 0 ≤ w b) (b : β) :
    (∑ b, ENNReal.ofReal (w b) • dirac b).real {b} = w b := by
  rw [measureReal_def, finsetSum_smul_dirac_singleton, ENNReal.toReal_ofReal (hw b)]

/-- With nonnegative real weights, a set has the total weight of its points. -/
theorem finsetSum_ofReal_smul_dirac_real_apply {w : β → ℝ} (hw : ∀ b, 0 ≤ w b) (s : Set β) :
    (∑ b, ENNReal.ofReal (w b) • dirac b).real s = ∑ b, s.indicator w b := by
  rw [measureReal_def, finsetSum_smul_dirac_apply, ENNReal.toReal_sum fun b _ ↦ by
    by_cases hb : b ∈ s <;> simp [hb]]
  exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : b ∈ s <;> simp [hb, hw b]

end FinsetSum

end MeasureTheory.Measure
