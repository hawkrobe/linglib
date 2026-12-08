/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Measure.Dirac
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The standard simplex as a measurable space

The standard simplex `Convexity.StdSimplex ℝ M` of probability vectors carries the Borel σ-algebra
of its topology. For finite `M` the weights embed it measurably into `M → ℝ`, and a probability
vector `t` is the probability measure `∑ a, t a • δ_a` on `M`, which depends measurably on `t`.

## Main definitions

* `Convexity.StdSimplex.toProbabilityMeasure t`: a probability vector on a finite type, as a
  probability measure.

## Main results

* `Convexity.StdSimplex.measurableEmbedding_weights`: the weights are a measurable embedding.
* `Convexity.StdSimplex.measurable_toProbabilityMeasure`: the probability measure of a probability
  vector depends measurably on the vector.
-/

@[expose] public section

open MeasureTheory

namespace Convexity.StdSimplex

theorem exists_weights_eq_iff {R X : Type*} [PartialOrder R] [Semiring R] [Fintype X]
    {f : X → R} : (∃ t : StdSimplex R X, ⇑t.weights = f) ↔ (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 := by
  simpa using Set.ext_iff.1 (range_toFun_comp_weights (R := R) (X := X)) f

/-! ### The Borel σ-algebra -/

variable {M : Type*}

noncomputable instance instMeasurableSpace : MeasurableSpace (StdSimplex ℝ M) :=
  borel _

instance : BorelSpace (StdSimplex ℝ M) := ⟨rfl⟩

theorem measurableEmbedding_weights (M : Type*) [Finite M] :
    MeasurableEmbedding fun t : StdSimplex ℝ M ↦ ⇑t.weights :=
  (isClosedEmbedding_toFun_comp_weights ℝ M).measurableEmbedding

@[fun_prop]
theorem measurable_weights_apply (m : M) : Measurable fun t : StdSimplex ℝ M ↦ t.weights m :=
  (continuous_weights_apply ℝ m).measurable

/-! ### Probability vectors as probability measures -/

variable [Fintype M] [MeasurableSpace M]

/-- A probability vector on a finite type, as a probability measure. -/
noncomputable def toProbabilityMeasure (t : StdSimplex ℝ M) : ProbabilityMeasure M :=
  ⟨∑ a, ENNReal.ofReal (t.weights a) • Measure.dirac a,
    Measure.isProbabilityMeasure_finsetSum_ofReal_smul_dirac (fun a ↦ t.nonneg a)
      t.total_of_fintype⟩

theorem coe_toProbabilityMeasure (t : StdSimplex ℝ M) :
    (t.toProbabilityMeasure : Measure M) = ∑ a, ENNReal.ofReal (t.weights a) • Measure.dirac a :=
  rfl

@[simp]
theorem toProbabilityMeasure_apply_singleton [MeasurableSingletonClass M] (t : StdSimplex ℝ M)
    (a : M) : (t.toProbabilityMeasure : Measure M) {a} = ENNReal.ofReal (t.weights a) :=
  Measure.finsetSum_smul_dirac_singleton

/-- The probability measure of a probability vector depends measurably on the vector. -/
@[fun_prop]
theorem measurable_toProbabilityMeasure : Measurable (toProbabilityMeasure (M := M)) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_)
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  fun_prop

end Convexity.StdSimplex
