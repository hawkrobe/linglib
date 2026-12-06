/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Powers of extended nonnegative reals to a sum

A power of an extended nonnegative real to a sum of nonnegative exponents is the product of the
powers, the counterpart of mathlib's `Real.rpow_sum_of_nonneg`.

`[UPSTREAM]` candidate for `Mathlib/Analysis/SpecialFunctions/Pow/NNReal.lean`, beside
`ENNReal.rpow_add_of_nonneg`.
-/

public section

open scoped ENNReal

namespace ENNReal

theorem rpow_sum_of_nonneg {ι : Type*} (x : ℝ≥0∞) {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, 0 ≤ f i) : x ^ ∑ i ∈ s, f i = ∏ i ∈ s, x ^ f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons, Finset.prod_cons, ← ih h.2,
      rpow_add_of_nonneg _ _ h.1 (Finset.sum_nonneg h.2)]

end ENNReal
