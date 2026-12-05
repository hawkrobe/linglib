/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Odds ratios

For a family of measures `κ : X → Measure Y`, we define the odds ratio at two indices `x`, `x'` and
two points `y`, `y'` as `κ x {y} * κ x' {y'} / (κ x {y'} * κ x' {y})`: the odds of `y` against `y'`
under `κ x`, over the same odds under `κ x'`. It measures how strongly the family associates `x`
with `y` and `x'` with `y'`.

The odds ratio is unchanged when the rows or the columns of the table `κ x {y}` are rescaled, so
it is the same for a family and for any family obtained from it by reweighting points and
normalizing.

## Main definitions

* `ProbabilityTheory.oddsRatio`: the odds ratio of a family of measures.

## Main results

* `ProbabilityTheory.oddsRatio_eq_of_real_singleton_eq`: the odds ratio of a family whose table is
  a table `a` with rescaled rows and columns is the odds ratio of `a`.
* `ProbabilityTheory.one_lt_oddsRatio_iff`: for two probability measures on a pair of points, the
  odds ratio exceeds one exactly when the first gives the first point more mass.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace Y] {κ : X → Measure Y} {x x' : X} {y y' : Y}

/-- The odds ratio of a family of measures: the odds of `y` against `y'` under `κ x`, over the
odds of `y` against `y'` under `κ x'`. -/
noncomputable def oddsRatio (κ : X → Measure Y) (x x' : X) (y y' : Y) : ℝ :=
  (κ x).real {y} * (κ x').real {y'} / ((κ x).real {y'} * (κ x').real {y})

theorem oddsRatio_nonneg : 0 ≤ oddsRatio κ x x' y y' := by
  unfold oddsRatio
  positivity

theorem oddsRatio_swap_left (κ : X → Measure Y) (x x' : X) (y y' : Y) :
    oddsRatio κ x' x y y' = (oddsRatio κ x x' y y')⁻¹ := by
  rw [oddsRatio, oddsRatio, inv_div, mul_comm, mul_comm ((κ x').real {y'})]

theorem oddsRatio_swap_right (κ : X → Measure Y) (x x' : X) (y y' : Y) :
    oddsRatio κ x x' y' y = (oddsRatio κ x x' y y')⁻¹ := by
  rw [oddsRatio, oddsRatio, inv_div]

/-- The odds ratio is unchanged by rescaling rows and columns: if the mass `κ x` gives `y` is
`e y * a x y / N x`, with `a` vanishing wherever the row factor `N` does, the odds ratio of `κ` is
that of the table `a`. -/
theorem oddsRatio_eq_of_real_singleton_eq {a : X → Y → ℝ} {e : Y → ℝ} {N : X → ℝ}
    (h : ∀ x y, (κ x).real {y} = e y * a x y / N x) (hy : e y ≠ 0) (hy' : e y' ≠ 0)
    (hx : N x = 0 → a x y = 0) (hx' : N x' = 0 → a x' y' = 0) :
    oddsRatio κ x x' y y' = a x y * a x' y' / (a x y' * a x' y) := by
  simp only [oddsRatio, h]
  rcases eq_or_ne (N x) 0 with h0 | h0
  · simp [hx h0]
  rcases eq_or_ne (N x') 0 with h0' | h0'
  · simp [hx' h0']
  rw [show e y * a x y / N x * (e y' * a x' y' / N x') =
        a x y * a x' y' * (e y * e y') / (N x * N x') by ring,
    show e y' * a x y' / N x * (e y * a x' y / N x') =
        a x y' * a x' y * (e y * e y') / (N x * N x') by ring,
    div_div_div_cancel_right₀ (mul_ne_zero h0 h0'), mul_div_mul_right _ _ (mul_ne_zero hy hy')]

/-- Two measures that are probability measures on the pair `y`, `y'` have an odds ratio above one
exactly when the first gives `y` more mass than the second. -/
theorem one_lt_oddsRatio_iff (h : (κ x).real {y} + (κ x).real {y'} = 1)
    (h' : (κ x').real {y} + (κ x').real {y'} = 1) (hy' : (κ x).real {y'} ≠ 0)
    (hy : (κ x').real {y} ≠ 0) :
    1 < oddsRatio κ x x' y y' ↔ (κ x').real {y} < (κ x).real {y} := by
  have h₁ : 0 < (κ x).real {y'} := measureReal_nonneg.lt_of_ne' hy'
  have h₂ : 0 < (κ x').real {y} := measureReal_nonneg.lt_of_ne' hy
  rw [oddsRatio, one_lt_div (mul_pos h₁ h₂), eq_sub_of_add_eq' h, eq_sub_of_add_eq' h']
  constructor <;> intro <;> nlinarith

end ProbabilityTheory
