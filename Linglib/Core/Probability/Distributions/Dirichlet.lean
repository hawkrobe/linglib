/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Constructions.Pi
public import Linglib.Core.Probability.Distributions.Beta
public import Linglib.Core.Probability.Combinatorics.PolyaUrn
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

/-!
# The Dirichlet distribution

This file defines the Dirichlet distribution with positive parameters `θ`, a probability measure
on the standard simplex `Convexity.StdSimplex ℝ ι` of probability vectors on the finite type `ι`,
and computes its moments. The moment `∫ ∏ i, p i ^ x i` is the probability that the Pólya urn with
weights `θ` draws a given sequence with counts `x`, so the draws of the urn are a Dirichlet mixture
of independent draws.

## Main definitions

* `ProbabilityTheory.dirichletFin n θ`: the Dirichlet distribution on `Fin n → ℝ`.
* `ProbabilityTheory.dirichlet θ`: the Dirichlet distribution on `Convexity.StdSimplex ℝ ι`.

## Main statements

* `ProbabilityTheory.lintegral_prod_pow_dirichlet`: the moments are Pólya urn probabilities.
* `ProbabilityTheory.isProbabilityMeasure_dirichlet`: the Dirichlet distribution is a probability
  measure.
* `ProbabilityTheory.polyaUrn_singleton_eq_lintegral_dirichlet`: the probability that the Pólya
  urn draws a sequence, as a Dirichlet integral.
* `ProbabilityTheory.polyaUrn_eq_bind_dirichlet`: the law of the draws of the Pólya urn is a
  Dirichlet mixture of the laws of independent draws.

## Implementation notes

The standard simplex carries the Borel σ-algebra of its topology, which for finite `ι` is induced
by the embedding of the weights into `ι → ℝ`. The distribution is built on `Fin n → ℝ` by
stick-breaking: the first coordinate is beta-distributed with parameters `θ 0` and the sum of the
other parameters, and the other coordinates are `1 - p 0` times an independent Dirichlet vector
with the other parameters. It lives on the probability vectors, and is pulled back to the simplex
along an enumeration `Fintype.equivFin ι`, on which the moments do not depend.

## References

* [pitman-2006]
-/

@[expose] public section

open MeasureTheory Finset

namespace Convexity.StdSimplex

theorem exists_weights_eq_iff {R X : Type*} [PartialOrder R] [Semiring R] [Fintype X]
    {f : X → R} : (∃ t : StdSimplex R X, ⇑t.weights = f) ↔ (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 := by
  simpa using Set.ext_iff.1 (range_toFun_comp_weights (R := R) (X := X)) f

/-! ### The Borel σ-algebra on the standard simplex -/

noncomputable instance instMeasurableSpace {M : Type*} : MeasurableSpace (StdSimplex ℝ M) :=
  borel _

instance {M : Type*} : BorelSpace (StdSimplex ℝ M) := ⟨rfl⟩

theorem measurableEmbedding_weights (M : Type*) [Finite M] :
    MeasurableEmbedding fun t : StdSimplex ℝ M ↦ ⇑t.weights :=
  (isClosedEmbedding_toFun_comp_weights ℝ M).measurableEmbedding

@[fun_prop]
theorem measurable_weights_apply {M : Type*} (m : M) :
    Measurable fun t : StdSimplex ℝ M ↦ t.weights m :=
  (continuous_weights_apply ℝ m).measurable

end Convexity.StdSimplex

namespace ProbabilityTheory

open Convexity

/-! ### Stick-breaking on `Fin n` -/

theorem measurable_fin_cons_one_sub_smul {n : ℕ} :
    Measurable fun vq : ℝ × (Fin n → ℝ) ↦
      (Fin.cons vq.1 ((1 - vq.1) • vq.2) : Fin (n + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; fun_prop
  | succ j => simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]; fun_prop

/-- The Dirichlet distribution on `Fin n → ℝ` with parameters `θ`, by stick-breaking. -/
noncomputable def dirichletFin : (n : ℕ) → (Fin n → ℝ) → Measure (Fin n → ℝ)
  | 0, _ => Measure.dirac 0
  | 1, _ => Measure.dirac 1
  | n + 2, θ =>
    ((betaMeasure (θ 0) (∑ i : Fin (n + 1), θ i.succ)).prod (dirichletFin (n + 1) (Fin.tail θ))).map
      fun vq ↦ Fin.cons vq.1 ((1 - vq.1) • vq.2)

theorem sFinite_dirichletFin : ∀ (n : ℕ) (θ : Fin n → ℝ), SFinite (dirichletFin n θ)
  | 0, _ => by rw [dirichletFin]; infer_instance
  | 1, _ => by rw [dirichletFin]; infer_instance
  | n + 2, θ => by
    have := sFinite_dirichletFin (n + 1) (Fin.tail θ)
    rw [dirichletFin]
    infer_instance

instance {n : ℕ} {θ : Fin n → ℝ} : SFinite (dirichletFin n θ) :=
  sFinite_dirichletFin n θ

theorem lintegral_prod_pow_dirichletFin : ∀ {n : ℕ} {θ : Fin n → ℝ}, (∀ i, 0 < θ i) →
    ∀ x : Fin n → ℕ,
      ∫⁻ p, ∏ i, ENNReal.ofReal (p i) ^ x i ∂dirichletFin n θ = ENNReal.ofReal (polyaUrnProb θ x)
  | 0, θ, _, x => by simp [dirichletFin, polyaUrnProb]
  | 1, θ, hθ, x => by
    rw [dirichletFin, lintegral_dirac' _ (by fun_prop)]
    simp [polyaUrnProb, (ascPochhammer_pos (x 0) _ (hθ 0)).ne']
  | n + 2, θ, hθ, x => by
    have hR : 0 < ∑ i : Fin (n + 1), θ i.succ := sum_pos (fun i _ ↦ hθ _) univ_nonempty
    have hle : ∀ᵐ z ∂(betaMeasure (θ 0) (∑ i : Fin (n + 1), θ i.succ)).prod
        (dirichletFin (n + 1) (Fin.tail θ)), z.1 ≤ 1 :=
      Measure.quasiMeasurePreserving_fst.ae
        ((ae_mem_Ioo_betaMeasure _ _).mono fun v hv ↦ hv.2.le)
    have hB := lintegral_pow_mul_one_sub_pow_betaMeasure (hθ 0) hR (x 0)
      (∑ i : Fin (n + 1), x i.succ)
    calc ∫⁻ p, ∏ i, ENNReal.ofReal (p i) ^ x i ∂dirichletFin (n + 2) θ
        = ∫⁻ z, ∏ i, ENNReal.ofReal ((Fin.cons z.1 ((1 - z.1) • z.2) : Fin (n + 2) → ℝ) i) ^ x i
            ∂(betaMeasure (θ 0) (∑ i : Fin (n + 1), θ i.succ)).prod
              (dirichletFin (n + 1) (Fin.tail θ)) := by
          rw [dirichletFin, lintegral_map (by fun_prop) measurable_fin_cons_one_sub_smul]
      _ = ∫⁻ z, (ENNReal.ofReal z.1 ^ x 0 *
              ENNReal.ofReal (1 - z.1) ^ ∑ i : Fin (n + 1), x i.succ) *
            ∏ i, ENNReal.ofReal (z.2 i) ^ Fin.tail x i
            ∂(betaMeasure (θ 0) (∑ i : Fin (n + 1), θ i.succ)).prod
              (dirichletFin (n + 1) (Fin.tail θ)) := by
          refine lintegral_congr_ae (hle.mono fun z hz ↦ ?_)
          simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply,
            smul_eq_mul, ENNReal.ofReal_mul (sub_nonneg.2 hz), mul_pow, prod_mul_distrib,
            prod_pow_eq_pow_sum, Fin.tail, mul_assoc]
      _ = (∫⁻ v, ENNReal.ofReal v ^ x 0 * ENNReal.ofReal (1 - v) ^ ∑ i : Fin (n + 1), x i.succ
              ∂betaMeasure (θ 0) (∑ i : Fin (n + 1), θ i.succ)) *
            ∫⁻ q, ∏ i, ENNReal.ofReal (q i) ^ Fin.tail x i ∂dirichletFin (n + 1) (Fin.tail θ) :=
          lintegral_prod_mul (f := fun v : ℝ ↦ ENNReal.ofReal v ^ x 0 *
              ENNReal.ofReal (1 - v) ^ ∑ i : Fin (n + 1), x i.succ)
            (g := fun q : Fin (n + 1) → ℝ ↦ ∏ i, ENNReal.ofReal (q i) ^ Fin.tail x i) (by fun_prop)
            (Measurable.aemeasurable (by fun_prop))
      _ = ENNReal.ofReal (polyaUrnProb θ x) := by
          rw [hB, lintegral_prod_pow_dirichletFin (θ := Fin.tail θ) (fun i ↦ hθ i.succ),
            ← ENNReal.ofReal_mul (div_pos (mul_pos (ascPochhammer_pos _ _ (hθ 0))
              (ascPochhammer_pos _ _ hR)) (ascPochhammer_pos _ _ (add_pos (hθ 0) hR))).le,
            polyaUrnProb_eq_mul_tail hθ]

theorem ae_exists_weights_eq_dirichletFin : ∀ {n : ℕ} (θ : Fin n → ℝ), n ≠ 0 →
    ∀ᵐ p ∂dirichletFin n θ, ∃ t : StdSimplex ℝ (Fin n), ⇑t.weights = p
  | 0, _, h => absurd rfl h
  | 1, _, _ => by
    rw [dirichletFin]
    exact (ae_dirac_iff (StdSimplex.measurableEmbedding_weights _).measurableSet_range).2
      (StdSimplex.exists_weights_eq_iff.2 ⟨fun _ ↦ zero_le_one, by simp⟩)
  | n + 2, θ, _ => by
    rw [dirichletFin]
    refine (ae_map_iff measurable_fin_cons_one_sub_smul.aemeasurable
      (StdSimplex.measurableEmbedding_weights _).measurableSet_range).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioo_betaMeasure _ _),
      Measure.quasiMeasurePreserving_snd.ae
        (ae_exists_weights_eq_dirichletFin (Fin.tail θ) n.succ_ne_zero)] with z hv hq
    rw [StdSimplex.exists_weights_eq_iff] at hq ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using hv.1.le
      | succ j => simpa using mul_nonneg (sub_nonneg.2 hv.2.le) (hq.1 j)
    · simp [Fin.sum_univ_succ, ← mul_sum, hq.2]

/-! ### The Dirichlet distribution on a finite type -/

variable {ι : Type*} [Fintype ι]

/-- The Dirichlet distribution with parameters `θ` on the probability vectors over `ι`. -/
noncomputable def dirichlet (θ : ι → ℝ) : Measure (StdSimplex ℝ ι) :=
  ((dirichletFin _ (θ ∘ (Fintype.equivFin ι).symm)).map fun q ↦ q ∘ Fintype.equivFin ι).comap
    fun t ↦ ⇑t.weights

/-- The weights of a Dirichlet-distributed point have the stick-breaking law. -/
theorem map_weights_dirichlet [Nonempty ι] (θ : ι → ℝ) :
    (dirichlet θ).map (fun t : StdSimplex ℝ ι ↦ ⇑t.weights) =
      (dirichletFin _ (θ ∘ (Fintype.equivFin ι).symm)).map fun q ↦ q ∘ Fintype.equivFin ι := by
  rw [dirichlet, (StdSimplex.measurableEmbedding_weights ι).map_comap,
    Measure.restrict_eq_self_of_ae_mem]
  refine (ae_map_iff (Measurable.aemeasurable (by fun_prop))
    (StdSimplex.measurableEmbedding_weights ι).measurableSet_range).2 ?_
  filter_upwards [ae_exists_weights_eq_dirichletFin _ Fintype.card_ne_zero] with q hq
  rw [StdSimplex.exists_weights_eq_iff] at hq ⊢
  exact ⟨fun i ↦ hq.1 _, (Equiv.sum_comp (Fintype.equivFin ι) q).trans hq.2⟩

/-- The moments of the Dirichlet distribution are the probabilities of the Pólya urn with the same
weights. -/
theorem lintegral_prod_pow_dirichlet [Nonempty ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) (x : ι → ℕ) :
    ∫⁻ t, ∏ i, ENNReal.ofReal (t.weights i) ^ x i ∂dirichlet θ =
      ENNReal.ofReal (polyaUrnProb θ x) := by
  rw [← (StdSimplex.measurableEmbedding_weights ι).lintegral_map
      fun p ↦ ∏ i, ENNReal.ofReal (p i) ^ x i,
    map_weights_dirichlet, lintegral_map (by fun_prop) (by fun_prop),
    ← polyaUrnProb_comp_equiv θ (Fintype.equivFin ι).symm,
    ← lintegral_prod_pow_dirichletFin (θ := θ ∘ (Fintype.equivFin ι).symm) (fun j ↦ hθ _)]
  exact lintegral_congr fun q ↦ Fintype.prod_equiv (Fintype.equivFin ι) _ _ fun i ↦ by simp

theorem isProbabilityMeasure_dirichlet [Nonempty ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) :
    IsProbabilityMeasure (dirichlet θ) :=
  ⟨by simpa using lintegral_prod_pow_dirichlet hθ 0⟩

/-- The probability that the Pólya urn draws a sequence is the probability of drawing it
independently from a Dirichlet-distributed probability vector, the mixture form of
[pitman-2006] Exercise 2.2.2. -/
theorem polyaUrn_singleton_eq_lintegral_dirichlet {α : Type*} [DecidableEq α] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] {θ : α → ℝ}
    (hθ : ∀ i, 0 < θ i) {n : ℕ} (s : Fin n → α) :
    polyaUrn θ n {s} = ∫⁻ t, ∏ i, ENNReal.ofReal (t.weights (s i)) ∂dirichlet θ := by
  rw [polyaUrn_singleton fun i ↦ (hθ i).le, ← lintegral_prod_pow_dirichlet hθ]
  refine lintegral_congr fun t ↦ (prod_congr rfl fun c _ ↦ ?_).trans
    (prod_fiberwise univ s fun i ↦ ENNReal.ofReal (t.weights (s i)))
  exact (prod_eq_pow_card fun i hi ↦ by rw [(mem_filter.1 hi).2]).symm

section Mixture

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

instance (t : StdSimplex ℝ α) :
    IsFiniteMeasure (∑ a, ENNReal.ofReal (t.weights a) • Measure.dirac a) :=
  ⟨by simp [ENNReal.sum_lt_top]⟩

/-- Independent draws from a probability vector give a sequence the product of the weights of
its terms. -/
theorem pi_sum_weights_smul_dirac_singleton (t : StdSimplex ℝ α) {n : ℕ} (s : Fin n → α) :
    (Measure.pi fun _ : Fin n ↦ ∑ a, ENNReal.ofReal (t.weights a) • Measure.dirac a) {s} =
      ∏ i, ENNReal.ofReal (t.weights (s i)) := by
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [Measure.finsetSum_smul_dirac_singleton]

/-- The law of `n` independent draws from a probability vector depends measurably on the
vector. -/
theorem measurable_pi_sum_weights_smul_dirac (n : ℕ) :
    Measurable fun t : StdSimplex ℝ α ↦
      Measure.pi fun _ : Fin n ↦ ∑ a, ENNReal.ofReal (t.weights a) • Measure.dirac a := by
  refine Measure.measurable_of_measurable_coe _ fun S _ ↦ ?_
  have hS : (S.toFinite.toFinset : Set (Fin n → α)) = S := S.toFinite.coe_toFinset
  generalize S.toFinite.toFinset = F at hS
  have (t : StdSimplex ℝ α) : (Measure.pi fun _ : Fin n ↦
      ∑ a, ENNReal.ofReal (t.weights a) • Measure.dirac a) S =
      ∑ s ∈ F, ∏ i, ENNReal.ofReal (t.weights (s i)) := by
    rw [← hS, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun s _ ↦ pi_sum_weights_smul_dirac_singleton t s
  simp only [this]
  fun_prop

variable [DecidableEq α] [Nonempty α] {θ : α → ℝ}

/-- The law of the first `n` draws of the Pólya urn is the Dirichlet mixture of the laws of `n`
independent draws from a probability vector. -/
theorem polyaUrn_eq_bind_dirichlet (hθ : ∀ i, 0 < θ i) (n : ℕ) :
    polyaUrn θ n = (dirichlet θ).bind fun t ↦
      Measure.pi fun _ : Fin n ↦ ∑ a, ENNReal.ofReal (t.weights a) • Measure.dirac a := by
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [polyaUrn_singleton_eq_lintegral_dirichlet hθ, Measure.bind_apply
    (measurableSet_singleton s) (measurable_pi_sum_weights_smul_dirac n).aemeasurable]
  exact lintegral_congr fun t ↦ (pi_sum_weights_smul_dirac_singleton t s).symm

/-- As a mixture of laws of independent draws, the law of the draws of the Pólya urn is
exchangeable. -/
example (hθ : ∀ i, 0 < θ i) (n : ℕ) :
    SMulInvariantMeasure (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → α) (polyaUrn θ n) :=
  polyaUrn_eq_bind_dirichlet hθ n ▸ smulInvariantMeasure_bind
    (measurable_pi_sum_weights_smul_dirac n).aemeasurable (.of_forall fun _ ↦ inferInstance)

end Mixture

end ProbabilityTheory
