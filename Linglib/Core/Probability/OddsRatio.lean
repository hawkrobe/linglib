/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Odds ratios

For a table `f : X → Y → ℝ`, we define the odds ratio at two rows `x`, `x'` and two columns `y`,
`y'` as `f x y * f x' y' / (f x y' * f x' y)`: the odds of `y` against `y'` in row `x`, over the
same odds in row `x'`. It measures how strongly the table associates `x` with `y` and `x'` with
`y'`.

The odds ratio is unchanged when the rows or the columns of the table are multiplied by nonzero
factors and when the table is transposed, and raising every entry to a power raises it to that
power.

## Main definitions

* `ProbabilityTheory.oddsRatio`: the odds ratio of a table.

## Main results

* `ProbabilityTheory.oddsRatio_mul_left`, `ProbabilityTheory.oddsRatio_mul_right`: rescaling rows
  or columns keeps the odds ratio.
* `ProbabilityTheory.oddsRatio_rpow`: the odds ratio of the entrywise power is the power of the
  odds ratio.
* `ProbabilityTheory.one_lt_oddsRatio_iff`: for two rows that sum to one on a pair of columns, the
  odds ratio exceeds one exactly when the first row has the larger entry in the first column.
-/

@[expose] public section

namespace ProbabilityTheory

variable {X Y : Type*} {f : X → Y → ℝ} {x x' : X} {y y' : Y}

/-- The odds ratio of a table: the odds of `y` against `y'` in row `x`, over the odds of `y`
against `y'` in row `x'`. -/
noncomputable def oddsRatio (f : X → Y → ℝ) (x x' : X) (y y' : Y) : ℝ :=
  f x y * f x' y' / (f x y' * f x' y)

theorem oddsRatio_nonneg (hf : ∀ x y, 0 ≤ f x y) : 0 ≤ oddsRatio f x x' y y' :=
  div_nonneg (mul_nonneg (hf _ _) (hf _ _)) (mul_nonneg (hf _ _) (hf _ _))

/-- The odds ratio of the transposed table. -/
theorem oddsRatio_flip : oddsRatio (flip f) y y' x x' = oddsRatio f x x' y y' := by
  simp only [oddsRatio, flip, mul_comm (f x' y)]

/-- Rescaling the rows keeps the odds ratio. -/
theorem oddsRatio_mul_left (c : X → ℝ) (hx : c x ≠ 0) (hx' : c x' ≠ 0) :
    oddsRatio (fun x y ↦ c x * f x y) x x' y y' = oddsRatio f x x' y y' := by
  simp only [oddsRatio]
  rw [mul_mul_mul_comm (c x) (f x y), mul_mul_mul_comm (c x) (f x y'),
    mul_div_mul_left _ _ (mul_ne_zero hx hx')]

/-- Rescaling the columns keeps the odds ratio. -/
theorem oddsRatio_mul_right (e : Y → ℝ) (hy : e y ≠ 0) (hy' : e y' ≠ 0) :
    oddsRatio (fun x y ↦ f x y * e y) x x' y y' = oddsRatio f x x' y y' := by
  simp only [oddsRatio]
  rw [mul_mul_mul_comm (f x y) (e y), mul_mul_mul_comm (f x y') (e y'), mul_comm (e y') (e y),
    mul_div_mul_right _ _ (mul_ne_zero hy hy')]

/-- The odds ratio of the entrywise power of a nonnegative table is the power of its odds
ratio. -/
theorem oddsRatio_rpow (hf : ∀ x y, 0 ≤ f x y) (α : ℝ) :
    oddsRatio (fun x y ↦ f x y ^ α) x x' y y' = oddsRatio f x x' y y' ^ α := by
  simp only [oddsRatio]
  rw [Real.div_rpow (mul_nonneg (hf _ _) (hf _ _)) (mul_nonneg (hf _ _) (hf _ _)),
    Real.mul_rpow (hf _ _) (hf _ _), Real.mul_rpow (hf _ _) (hf _ _)]

/-- Two rows that sum to one on the columns `y`, `y'` have an odds ratio above one exactly when
the first has the larger entry at `y`. -/
theorem one_lt_oddsRatio_iff (h : f x y + f x y' = 1) (h' : f x' y + f x' y' = 1)
    (hy' : 0 < f x y') (hy : 0 < f x' y) : 1 < oddsRatio f x x' y y' ↔ f x' y < f x y := by
  rw [oddsRatio, one_lt_div (mul_pos hy' hy), eq_sub_of_add_eq' h, eq_sub_of_add_eq' h']
  constructor <;> intro <;> nlinarith

end ProbabilityTheory
