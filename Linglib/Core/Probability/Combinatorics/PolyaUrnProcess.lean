/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Probability.Combinatorics.PolyaUrn
public import Linglib.Core.Probability.Distributions.Dirichlet
public import Linglib.Core.Probability.Exchangeable.Mixture

/-!
# The Pólya urn as a Dirichlet mixture

The draws of a Pólya urn with positive weights `θ` are a mixture, under the Dirichlet distribution
with parameters `θ`, of independent and identically distributed draws from a probability vector.
This holds for the first `n` draws and for the whole sequence, which is therefore exchangeable,
and its directing random measure has that Dirichlet law.

## Main definitions

* `ProbabilityTheory.polyaUrnProcess hθ`: the law of the whole sequence of draws.

## Main results

* `ProbabilityTheory.polyaUrn_eq_iid_comp`: the first `n` draws are a Dirichlet mixture of
  independent draws.
* `ProbabilityTheory.polyaUrnProcess_map_restrict`: the first `n` draws have the law
  `polyaUrn θ n`.
* `ProbabilityTheory.polyaUrnProcess_eq_iid_comp`: the sequence is a Dirichlet mixture of
  independent and identically distributed sequences.
* `ProbabilityTheory.exchangeable_polyaUrnProcess`: the draws are exchangeable.
* `ProbabilityTheory.map_directingMeasure_polyaUrnProcess`: the directing random measure has the
  Dirichlet law.

## References

* [pitman-2006]
* [kallenberg-2005]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Convexity

namespace ProbabilityTheory

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [DecidableEq α] [Nonempty α] {θ : α → ℝ}

open Finset in
/-- The probability that the Pólya urn draws a sequence is the probability of drawing it
independently from a Dirichlet-distributed probability vector, the mixture form of
[pitman-2006] Exercise 2.2.2. -/
theorem polyaUrn_singleton_eq_lintegral_dirichlet (hθ : ∀ i, 0 < θ i) {n : ℕ} (s : Fin n → α) :
    polyaUrn θ n {s} = ∫⁻ t, ∏ i, ENNReal.ofReal (t.weights (s i)) ∂dirichlet θ := by
  rw [polyaUrn_singleton fun i ↦ (hθ i).le, ← lintegral_prod_pow_dirichlet hθ]
  refine lintegral_congr fun t ↦ (prod_congr rfl fun c _ ↦ ?_).trans
    (prod_fiberwise univ s fun i ↦ ENNReal.ofReal (t.weights (s i)))
  exact (prod_eq_pow_card fun i hi ↦ by rw [(mem_filter.1 hi).2]).symm

/-- The law of the first `n` draws of the Pólya urn is the Dirichlet mixture of the laws of `n`
independent draws from a probability vector. -/
theorem polyaUrn_eq_iid_comp (hθ : ∀ i, 0 < θ i) (n : ℕ) :
    polyaUrn θ n =
      Kernel.iid (Fin n) α ∘ₘ (dirichlet θ).map StdSimplex.toProbabilityMeasure := by
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [polyaUrn_singleton_eq_lintegral_dirichlet hθ, Measure.bind_apply
    (measurableSet_singleton s) (Kernel.aemeasurable _), lintegral_map
    (Kernel.measurable_coe _ (measurableSet_singleton s)) (by fun_prop)]
  simp

/-- The law of the whole sequence of draws of the Pólya urn. -/
noncomputable def polyaUrnProcess (hθ : ∀ i, 0 < θ i) : Measure (ℕ → α) :=
  haveI := isMarkovKernel_polyaUrnRule hθ
  seqTrajectory (polyaUrnRule θ)

/-- The law of the whole sequence of draws of the Pólya urn is a probability measure. -/
instance (hθ : ∀ i, 0 < θ i) : IsProbabilityMeasure (polyaUrnProcess hθ) := by
  have := isMarkovKernel_polyaUrnRule hθ
  unfold polyaUrnProcess
  infer_instance

/-- The first `n` draws of the whole sequence have the law of `n` draws. -/
theorem polyaUrnProcess_map_restrict (hθ : ∀ i, 0 < θ i) (n : ℕ) :
    (polyaUrnProcess hθ).map (fun x (i : Fin n) ↦ x i) = polyaUrn θ n := by
  have := isMarkovKernel_polyaUrnRule hθ
  cases n with
  | zero =>
    rw [polyaUrn, seqLaw_zero,
      Subsingleton.elim (fun (x : ℕ → α) (i : Fin 0) ↦ x i) fun _ ↦ default, Measure.map_const,
      measure_univ, one_smul]
  | succ n => exact seqTrajectory_map_frestrictLe n

/-- The whole sequence of draws of the Pólya urn is a Dirichlet mixture of independent and
identically distributed sequences. -/
theorem polyaUrnProcess_eq_iid_comp (hθ : ∀ i, 0 < θ i) :
    polyaUrnProcess hθ =
      Kernel.iid ℕ α ∘ₘ (dirichlet θ).map StdSimplex.toProbabilityMeasure := by
  have := isProbabilityMeasure_dirichlet hθ
  refine ext_of_map_fin fun n ↦ ?_
  rw [polyaUrnProcess_map_restrict, polyaUrn_eq_iid_comp hθ, Measure.map_comp _ _ (by fun_prop),
    Kernel.iid_map_fin]

/-- The draws of the Pólya urn are exchangeable. -/
theorem exchangeable_polyaUrnProcess (hθ : ∀ i, 0 < θ i) :
    Exchangeable (fun i (x : ℕ → α) ↦ x i) (polyaUrnProcess hθ) :=
  exchangeable_of_map_eq_iid_comp aemeasurable_id
    (Measure.map_id.trans (polyaUrnProcess_eq_iid_comp hθ))

/-- The directing random measure of the Pólya urn has the Dirichlet law. -/
theorem map_directingMeasure_polyaUrnProcess (hθ : ∀ i, 0 < θ i) :
    (polyaUrnProcess hθ).map (directingMeasure (fun i (x : ℕ → α) ↦ x i) (polyaUrnProcess hθ)) =
      (dirichlet θ).map StdSimplex.toProbabilityMeasure := by
  have := isProbabilityMeasure_dirichlet hθ
  exact (eq_map_of_hasCondDistrib_iid (polyaUrnProcess_eq_iid_comp hθ) measurable_directingMeasure
    ((exchangeable_polyaUrnProcess hθ).contractable.hasCondDistrib_directingMeasure
      measurable_pi_apply)).symm

end ProbabilityTheory
