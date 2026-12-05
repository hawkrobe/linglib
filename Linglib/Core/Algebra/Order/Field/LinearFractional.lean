/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Monotonicity of linear fractional maps

A linear fractional map `x ↦ (a + x * b) / (c + x * d)` with `0 < c` and `0 ≤ d` is strictly
increasing on the nonnegative elements of a linear ordered field when `a * d < b * c`.
-/

@[expose] public section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b c d x y : K}

/-- A linear fractional map with positive determinant is strictly increasing on the nonnegative
elements. -/
theorem add_mul_div_add_mul_lt (hc : 0 < c) (hd : 0 ≤ d) (hdet : a * d < b * c) (hx : 0 ≤ x)
    (hxy : x < y) : (a + x * b) / (c + x * d) < (a + y * b) / (c + y * d) := by
  rw [div_lt_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [mul_pos (sub_pos.2 hdet) (sub_pos.2 hxy)]
