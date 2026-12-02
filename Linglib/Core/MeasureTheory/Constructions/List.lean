/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.List.Infix
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Measures on lists

Lists carry the discrete σ-algebra. Under a measure on lists the cylinders, the sets of lists
beginning with a given list, are counted two ways. The lists of length at least `n` are partitioned
by their prefix of length `n`. A list lies in the cylinder of each of its prefixes, one more than
its length, so the total measure of the cylinders is the integral of the length plus one.

## Main results

* `MeasureTheory.Measure.tsum_measure_cylinder_length`: the cylinders of the lists of length `n`
  have total measure the measure of the lists of length at least `n`.
* `MeasureTheory.Measure.tsum_measure_cylinder`: the cylinders have total measure the integral of
  the length plus one.

## Implementation notes

The discrete σ-algebra is registered globally as the library's convention. It is the right one on
lists over a countable type with measurable singletons, the case of strings and of the offspring
of a branching process.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

instance List.instMeasurableSpace {α : Type*} : MeasurableSpace (List α) := ⊤

namespace MeasureTheory.Measure

/-! ### Cylinders -/

section Cylinder

variable {α : Type*} [Countable α] (μ : Measure (List α))

/-- The lists of length at least `n` are partitioned by their prefix of length `n`. -/
theorem tsum_measure_cylinder_length (n : ℕ) :
    ∑' x : {x : List α // x.length = n}, μ x.1.cylinder = μ {y | n ≤ y.length} := by
  rw [show {y : List α | n ≤ y.length} = List.take n ⁻¹' {x | x.length = n} by ext; simp,
    ← tsum_measure_preimage_singleton (Set.to_countable _) fun _ _ ↦ .of_discrete]
  exact tsum_congr fun x ↦ by rw [← x.1.take_preimage_singleton, x.2]

/-- The total measure of the cylinders is the integral of the number of prefixes, the length plus
one. -/
theorem tsum_measure_cylinder :
    ∑' x : List α, μ x.cylinder = ∫⁻ y, (y.length : ℝ≥0∞) + 1 ∂μ := by
  simp_rw [← lintegral_indicator_one (μ := μ) (MeasurableSet.of_discrete (s := List.cylinder _))]
  rw [← lintegral_tsum fun x ↦ (measurable_one.indicator .of_discrete).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [← Nat.cast_add_one, ← ENat.toENNReal_coe, Nat.cast_add_one, ← y.encard_setOf_prefix,
    ← ENNReal.tsum_set_one]
  exact (tsum_subtype {x | x <+: y} fun _ ↦ (1 : ℝ≥0∞)).symm

end Cylinder

end MeasureTheory.Measure
