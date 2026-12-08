/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Analysis.SpecialFunctions.Gamma.Basic
public import Linglib.Core.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The probability function of the Pólya urn

For weights `θ` and counts `x` on a finite type of colours, `polyaUrnProb θ x` is the ratio of
rising factorials `∏ c, (θ c)_(x c) / (∑ c, θ c)_(∑ c, x c)`. It is the probability that the Pólya
urn with weights `θ` draws a given sequence with counts `x`, and the moment `∫ ∏ c, p c ^ x c` of
the Dirichlet distribution with parameters `θ`.

## Main definitions

* `ProbabilityTheory.polyaUrnProb`: the ratio of rising factorials.

## Main results

* `ProbabilityTheory.polyaUrnProb_add`: conjugacy, the probability of the counts `x + y` is the
  probability of `x` times the probability of `y` under the weights `θ + x`.
* `ProbabilityTheory.polyaUrnProb_eq_prod_Gamma_div`: the ratio in Gamma functions, the
  Dirichlet-multinomial formula.

## References

* [pitman-2006]
-/

@[expose] public section

open Finset

namespace ProbabilityTheory

variable {α : Type*} [Fintype α] (θ : α → ℝ)

/-- The probability that the urn with weights `θ` draws a given sequence with counts `x`. -/
noncomputable def polyaUrnProb (x : α → ℕ) : ℝ :=
  (∏ c, (ascPochhammer ℝ (x c)).eval (θ c)) / (ascPochhammer ℝ (∑ c, x c)).eval (∑ c, θ c)

@[simp]
theorem polyaUrnProb_zero : polyaUrnProb θ 0 = 1 := by
  simp [polyaUrnProb]

theorem polyaUrnProb_single [DecidableEq α] (c : α) :
    polyaUrnProb θ (Pi.single c 1) = θ c / ∑ i, θ i := by
  rw [polyaUrnProb, Fintype.prod_eq_single c fun i hi ↦ by simp [hi]]
  simp

/-- The probability of the counts `x + y` is the probability of `x` times the probability of `y`
under the urn whose weights are raised by `x`. -/
theorem polyaUrnProb_add (x y : α → ℕ) :
    polyaUrnProb θ (x + y) = polyaUrnProb θ x * polyaUrnProb (θ + fun c ↦ (x c : ℝ)) y := by
  have hasc (a : ℝ) (m k : ℕ) : (ascPochhammer ℝ (m + k)).eval a =
      (ascPochhammer ℝ m).eval a * (ascPochhammer ℝ k).eval (a + m) := by
    rw [← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
  simp only [polyaUrnProb, Pi.add_apply, sum_add_distrib, hasc, prod_mul_distrib, Nat.cast_sum]
  rw [div_mul_div_comm]

/-- Drawing colour `c` after the counts `x` multiplies the probability by the share of `c` in the
weights `θ + x`. -/
theorem polyaUrnProb_add_single [DecidableEq α] (x : α → ℕ) (c : α) :
    polyaUrnProb θ (x + Pi.single c 1) =
      polyaUrnProb θ x * ((θ c + x c) / (∑ i, θ i + ∑ i, (x i : ℝ))) := by
  rw [polyaUrnProb_add, polyaUrnProb_single]
  simp [sum_add_distrib]

theorem polyaUrnProb_comp_equiv {β : Type*} [Fintype β] (e : β ≃ α) (x : α → ℕ) :
    polyaUrnProb (θ ∘ e) (x ∘ e) = polyaUrnProb θ x := by
  simp only [polyaUrnProb, Function.comp_apply, Equiv.sum_comp]
  exact congrArg (· / _) (Equiv.prod_comp e fun c ↦ (ascPochhammer ℝ (x c)).eval (θ c))

variable {θ}

theorem polyaUrnProb_nonneg (hθ : ∀ i, 0 ≤ θ i) (x : α → ℕ) : 0 ≤ polyaUrnProb θ x :=
  div_nonneg (prod_nonneg fun i _ ↦ ascPochhammer_nonneg _ (hθ i))
    (ascPochhammer_nonneg _ (sum_nonneg fun i _ ↦ hθ i))

theorem polyaUrnProb_pos (hθ : ∀ i, 0 < θ i) (x : α → ℕ) : 0 < polyaUrnProb θ x := by
  refine div_pos (prod_pos fun i _ ↦ ascPochhammer_pos _ _ (hθ i)) ?_
  cases isEmpty_or_nonempty α
  · simp
  · exact ascPochhammer_pos _ _ (sum_pos (fun i _ ↦ hθ i) univ_nonempty)

/-- Merging all colours but the first gives a two-colour urn, and given its counts the remaining
colours are drawn from their own urn. -/
theorem polyaUrnProb_eq_mul_tail {n : ℕ} {θ : Fin (n + 2) → ℝ} (hθ : ∀ i, 0 < θ i)
    (x : Fin (n + 2) → ℕ) :
    polyaUrnProb θ x = (ascPochhammer ℝ (x 0)).eval (θ 0) *
        (ascPochhammer ℝ (∑ i : Fin (n + 1), x i.succ)).eval (∑ i : Fin (n + 1), θ i.succ) /
        (ascPochhammer ℝ (x 0 + ∑ i : Fin (n + 1), x i.succ)).eval
          (θ 0 + ∑ i : Fin (n + 1), θ i.succ) *
      polyaUrnProb (Fin.tail θ) (Fin.tail x) := by
  have hR : 0 < ∑ i : Fin (n + 1), θ i.succ := sum_pos (fun i _ ↦ hθ _) univ_nonempty
  have h₁ := (ascPochhammer_pos (∑ i : Fin (n + 1), x i.succ) _ hR).ne'
  have h₂ := (ascPochhammer_pos (x 0 + ∑ i : Fin (n + 1), x i.succ) _ (add_pos (hθ 0) hR)).ne'
  rw [polyaUrnProb, polyaUrnProb, Fin.prod_univ_succ, Fin.sum_univ_succ x, Fin.sum_univ_succ θ]
  simp only [Fin.tail]
  field_simp

/-- The probability of a sequence with counts `x` in Gamma functions: each rising factorial
`(a)_m` of `polyaUrnProb` is the ratio `Γ(a + m) / Γ(a)`. -/
theorem polyaUrnProb_eq_prod_Gamma_div [Nonempty α] (hθ : ∀ c, 0 < θ c) (x : α → ℕ) :
    polyaUrnProb θ x = (∏ c, Real.Gamma (θ c + x c) / Real.Gamma (θ c)) /
      (Real.Gamma (∑ c, θ c + (∑ c, x c : ℕ)) / Real.Gamma (∑ c, θ c)) := by
  have hne {a : ℝ} (ha : 0 < a) (k : ℕ) : a ≠ -k := ((neg_nonpos.2 k.cast_nonneg).trans_lt ha).ne'
  rw [polyaUrnProb, Real.Gamma_add_nat_div_Gamma_eq _
    (hne (sum_pos (fun c _ ↦ hθ c) univ_nonempty))]
  exact congrArg (· / _) (prod_congr rfl fun c _ ↦
    (Real.Gamma_add_nat_div_Gamma_eq _ (hne (hθ c))).symm)

end ProbabilityTheory
