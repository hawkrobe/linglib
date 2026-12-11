/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Analysis.SpecialFunctions.Gamma.Basic
public import Linglib.Core.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The probability function of the Pólya urn

For weights `θ` and counts `x` on a finite type of colours, `polyaUrnProb θ x` is the ratio of
rising factorials `∏ c, (θ c)_(x c) / (∑ c, θ c)_(∑ c, x c)`. It is the probability that the Pólya
urn with weights `θ` draws a given sequence with counts `x`, and the moment `∫ ∏ c, p c ^ x c` of
the Dirichlet distribution with parameters `θ`.

## Main definitions

* `ProbabilityTheory.polyaUrnProb`: the ratio of rising factorials.
* `ProbabilityTheory.polyaUrnCountProb`: the probability of the counts, `polyaUrnProb` times the
  multinomial coefficient.

## Main results

* `ProbabilityTheory.polyaUrnProb_add`: conjugacy, the probability of the counts `x + y` is the
  probability of `x` times the probability of `y` under the weights `θ + x`.
* `ProbabilityTheory.polyaUrnProb_eq_prod_Gamma_div`: the ratio in Gamma functions, the
  Dirichlet-multinomial formula.
* `ProbabilityTheory.polyaUrnCountProb_one`: with weight one on every colour the counts are
  uniformly distributed.
* `ProbabilityTheory.polyaUrnCountProb_add_single_lt_iff`: with equal weights `a`, one more draw
  of the more frequent colour is the more probable exactly when `a < 1`.

## References

* [pitman-2006]
-/

@[expose] public section

open Finset
open scoped Nat

namespace ProbabilityTheory

section Prob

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

theorem polyaUrnProb_nonneg (hθ : ∀ i, 0 ≤ θ i) (x : α → ℕ) : 0 ≤ polyaUrnProb θ x := by
  have h (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ (ascPochhammer ℝ n).eval a := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [ascPochhammer_eval_zero]; positivity
    · exact (ascPochhammer_pos n a ha).le
  exact div_nonneg (prod_nonneg fun i _ ↦ h _ (hθ i)) (h _ (sum_nonneg fun i _ ↦ hθ i))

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

end Prob

/-! ### The probability of the counts -/

section CountProb

variable {α : Type*} [DecidableEq α] [Fintype α] (θ : α → ℝ)

/-- The probability that the urn with weights `θ` draws some sequence with counts `x`: the
Dirichlet-multinomial probability of the counts. -/
noncomputable def polyaUrnCountProb (x : α → ℕ) : ℝ :=
  Nat.multinomial univ x * polyaUrnProb θ x

theorem polyaUrnCountProb_add_single_mul (x : α → ℕ) (b : α) :
    polyaUrnCountProb θ (x + Pi.single b 1) * (x b + 1) =
      polyaUrnCountProb θ x * (∑ c, (x c : ℝ) + 1) *
        ((θ b + x b) / (∑ i, θ i + ∑ i, (x i : ℝ))) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.multinomial_add_single_mul (mem_univ b) x)
  push_cast at h
  rw [polyaUrnCountProb, polyaUrnCountProb, polyaUrnProb_add_single]
  linear_combination (polyaUrnProb θ x * ((θ b + x b) / (∑ i, θ i + ∑ i, (x i : ℝ)))) * h

omit [DecidableEq α] in
/-- With weight one on every colour, all count vectors of the same total are equally likely. -/
theorem polyaUrnCountProb_one (x : α → ℕ) :
    polyaUrnCountProb (fun _ ↦ 1) x =
      (∑ c, x c)! / (ascPochhammer ℝ (∑ c, x c)).eval (Fintype.card α : ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.multinomial_spec univ x)
  push_cast at h
  rw [polyaUrnCountProb, polyaUrnProb, ← h]
  simp [ascPochhammer_eval_one, mul_div_assoc, mul_comm]


variable {θ}

omit [DecidableEq α] in
theorem polyaUrnCountProb_pos (hθ : ∀ i, 0 < θ i) (x : α → ℕ) : 0 < polyaUrnCountProb θ x :=
  mul_pos (Nat.cast_pos.2 (Nat.multinomial_pos _ _)) (polyaUrnProb_pos hθ x)

/-- With the same weight `a` on every colour, one more draw of the colour with more draws is more
probable than one more draw of the colour with fewer exactly when `a < 1`. -/
theorem polyaUrnCountProb_add_single_lt_iff [Nonempty α] {a : ℝ} (ha : 0 < a) {x : α → ℕ}
    {b c : α} (h : x c < x b) :
    polyaUrnCountProb (fun _ ↦ a) (x + Pi.single c 1) <
      polyaUrnCountProb (fun _ ↦ a) (x + Pi.single b 1) ↔ a < 1 := by
  have hD : 0 < ∑ _i : α, a + ∑ i, (x i : ℝ) :=
    add_pos_of_pos_of_nonneg (sum_pos (fun _ _ ↦ ha) univ_nonempty)
      (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hK : 0 < polyaUrnCountProb (fun _ ↦ a) x * (∑ c, (x c : ℝ) + 1) /
      (∑ _i : α, a + ∑ i, (x i : ℝ)) :=
    div_pos (mul_pos (polyaUrnCountProb_pos (fun _ ↦ ha) x)
      (add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) one_pos)) hD
  have hW (d : α) : polyaUrnCountProb (fun _ ↦ a) (x + Pi.single d 1) =
      polyaUrnCountProb (fun _ ↦ a) x * (∑ c, (x c : ℝ) + 1) /
        (∑ _i : α, a + ∑ i, (x i : ℝ)) * ((a + x d) / (x d + 1)) := by
    have hd : (0 : ℝ) < x d + 1 := by positivity
    have := polyaUrnCountProb_add_single_mul (fun _ ↦ a) x d
    field_simp at this ⊢
    linear_combination this
  have hxb : (0 : ℝ) < x b + 1 := by positivity
  have hxc : (0 : ℝ) < x c + 1 := by positivity
  have hlt : (x c : ℝ) < x b := by exact_mod_cast h
  rw [hW, hW, mul_lt_mul_iff_right₀ hK, div_lt_div_iff₀ hxc hxb]
  constructor <;> intro h' <;> nlinarith

end CountProb

end ProbabilityTheory
