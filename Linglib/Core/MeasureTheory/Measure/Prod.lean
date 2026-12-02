/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Product measures and marginals at a point

The product measure at a pair is the product of the masses of its coordinates, in `ℝ≥0∞` and on
reals: mathlib's formula for a rectangle, stated on `{(a, b)}`, the simp normal form of
`{a} ×ˢ {b}`. A product of nonzero measures is nonzero. For a finite measure on `α × β` with `β`
finite, the real mass of the first marginal at a point is the sum of the real masses of the pairs
in its row, which mathlib has in `ℝ≥0∞`, and symmetrically for the second marginal. A measure on
a countable product is absolutely continuous with respect to the product of its marginals.
`[UPSTREAM]` candidate for `Mathlib/MeasureTheory/Measure/Prod.lean`.
-/

public section

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

@[simp]
theorem prod_apply_singleton (μ : Measure α) (ν : Measure β) [SFinite ν] (a : α) (b : β) :
    μ.prod ν {(a, b)} = μ {a} * ν {b} := by
  rw [← Set.singleton_prod_singleton, prod_prod]

@[simp]
theorem prod_real_singleton (μ : Measure α) (ν : Measure β) [SFinite ν] (a : α) (b : β) :
    (μ.prod ν).real {(a, b)} = μ.real {a} * ν.real {b} := by
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod]

instance prod.instNeZero (μ : Measure α) (ν : Measure β) [SFinite ν] [NeZero μ] [NeZero ν] :
    NeZero (μ.prod ν) :=
  ⟨fun h ↦ mul_ne_zero (measure_univ_ne_zero.2 (NeZero.ne μ)) (measure_univ_ne_zero.2 (NeZero.ne ν))
    (by rw [← prod_prod, Set.univ_prod_univ, h]; rfl)⟩

variable [MeasurableSingletonClass α] [MeasurableSingletonClass β] (ρ : Measure (α × β))

theorem fst_real_singleton_eq_sum [Fintype β] [IsFiniteMeasure ρ] (a : α) :
    ρ.fst.real {a} = ∑ b, ρ.real {(a, b)} := by
  simp [measureReal_def, fst_apply, measure_preimage_fst_singleton_eq_sum, ENNReal.toReal_sum,
    measure_ne_top]

theorem snd_real_singleton_eq_sum [Fintype α] [IsFiniteMeasure ρ] (b : β) :
    ρ.snd.real {b} = ∑ a, ρ.real {(a, b)} := by
  simp [measureReal_def, snd_apply, measure_preimage_snd_singleton_eq_sum, ENNReal.toReal_sum,
    measure_ne_top]

theorem absolutelyContinuous_fst_prod_snd [Countable α] [Countable β] [SFinite ρ] :
    ρ ≪ ρ.fst.prod ρ.snd := by
  refine absolutelyContinuous_of_forall_singleton fun ⟨a, b⟩ h ↦ ?_
  rw [prod_apply_singleton, mul_eq_zero, fst_apply (.singleton a),
    snd_apply (.singleton b)] at h
  exact h.elim (measure_mono_null (Set.singleton_subset_iff.mpr rfl))
    (measure_mono_null (Set.singleton_subset_iff.mpr rfl))

end MeasureTheory.Measure
