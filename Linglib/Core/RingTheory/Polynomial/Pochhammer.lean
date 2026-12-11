/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The rising factorial at a sum of indices, and its order

The rising factorial `(x)ₙ = x (x + 1) ⋯ (x + n - 1)` splits at a sum of indices as
`(x)ₘ₊ₙ = (x)ₘ (x + m)ₙ`. On the nonnegative elements of an ordered semiring it is monotone in
`x`, strictly once `n ≠ 0` in a strict ordered semiring, so that `(x)ₘ (x)ₙ ≤ (x)ₘ₊ₙ`. A product
of rising factorials `(x i)_(c i)` with `0 ≤ x i ≤ y` is therefore at most the rising factorial of
`y` at the sum of the indices, strictly when two of the indices are nonzero or when some
`x i < y` has a nonzero index.

## Main results

* `ascPochhammer_add_eval`: `(x)ₘ₊ₙ = (x)ₘ (x + m)ₙ`.
* `monotoneOn_ascPochhammer_eval`, `strictMonoOn_ascPochhammer_eval`: monotonicity on `[0, ∞)`.
* `ascPochhammer_eval_mul_le`: `(x)ₘ (x)ₙ ≤ (x)ₘ₊ₙ` for `0 ≤ x`.
* `prod_ascPochhammer_eval_le`: `∏ i ∈ s, (x i)_(c i) ≤ (y)_(∑ i ∈ s, c i)` for `0 ≤ x i ≤ y`.

[UPSTREAM] candidate for `Mathlib.RingTheory.Polynomial.Pochhammer`.
-/

public section

open Polynomial

theorem ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (n : ℕ) (r : R) :
    (ascPochhammer R n).eval r = ∏ j ∈ Finset.range n, (r + j) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- The rising factorial at a sum of indices: `(x)ₘ₊ₙ = (x)ₘ (x + m)ₙ`. -/
theorem ascPochhammer_add_eval {S : Type*} [Semiring S] (m n : ℕ) (x : S) :
    (ascPochhammer S (m + n)).eval x =
      (ascPochhammer S m).eval x * (ascPochhammer S n).eval (x + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, Nat.cast_add, mul_assoc,
      add_assoc]

section OrderedSemiring

variable {S : Type*} [Semiring S] [PartialOrder S] [IsOrderedRing S] {x : S}

theorem ascPochhammer_nonneg (n : ℕ) {s : S} (h : 0 ≤ s) : 0 ≤ (ascPochhammer S n).eval s := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (add_nonneg h n.cast_nonneg)

/-- `ascPochhammer S n` is monotone on `[0, ∞)`. -/
theorem monotoneOn_ascPochhammer_eval (n : ℕ) :
    MonotoneOn (ascPochhammer S n).eval (Set.Ici 0) := by
  intro x hx y hy hxy
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [ascPochhammer_succ_eval]
    exact mul_le_mul ih (add_le_add_left hxy _) (add_nonneg hx n.cast_nonneg)
      (ascPochhammer_nonneg n hy)

theorem ascPochhammer_eval_mul_le (hx : 0 ≤ x) (m n : ℕ) :
    (ascPochhammer S m).eval x * (ascPochhammer S n).eval x ≤
      (ascPochhammer S (m + n)).eval x := by
  rw [ascPochhammer_add_eval]
  exact mul_le_mul_of_nonneg_left (monotoneOn_ascPochhammer_eval n hx
    (add_nonneg hx m.cast_nonneg) (le_add_of_nonneg_right m.cast_nonneg))
    (ascPochhammer_nonneg m hx)

end OrderedSemiring

section StrictOrderedSemiring

variable {S : Type*} [Semiring S] [PartialOrder S] [IsStrictOrderedRing S] {x : S}

/-- `ascPochhammer S n` is strictly monotone on `[0, ∞)` when `n ≠ 0`. -/
theorem strictMonoOn_ascPochhammer_eval {n : ℕ} (hn : n ≠ 0) :
    StrictMonoOn (ascPochhammer S n).eval (Set.Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp_rw [ascPochhammer_succ_eval]
  exact mul_lt_mul' (monotoneOn_ascPochhammer_eval n hx hy hxy.le) (add_lt_add_left hxy _)
    (add_nonneg hx n.cast_nonneg) (ascPochhammer_pos n y (hx.trans_lt hxy))

theorem ascPochhammer_eval_mul_lt (hx : 0 < x) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (ascPochhammer S m).eval x * (ascPochhammer S n).eval x <
      (ascPochhammer S (m + n)).eval x := by
  rw [ascPochhammer_add_eval]
  exact mul_lt_mul_of_pos_left (strictMonoOn_ascPochhammer_eval hn hx.le
    (add_nonneg hx.le m.cast_nonneg) (lt_add_of_pos_right x (Nat.cast_pos.2 hm.bot_lt)))
    (ascPochhammer_pos m x hx)

end StrictOrderedSemiring

section OrderedCommSemiring

variable {S : Type*} [CommSemiring S] [PartialOrder S] [IsOrderedRing S]
  {ι : Type*} {s : Finset ι} {c : ι → ℕ} {x : ι → S} {y : S}

/-- A product of rising factorials of elements of `[0, y]` is at most the rising factorial of `y`
at the sum of the indices. -/
theorem prod_ascPochhammer_eval_le (hx : ∀ i ∈ s, 0 ≤ x i) (hxy : ∀ i ∈ s, x i ≤ y) :
    ∏ i ∈ s, (ascPochhammer S (c i)).eval (x i) ≤ (ascPochhammer S (∑ i ∈ s, c i)).eval y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hx hxy
    have hy : 0 ≤ y := hx.1.trans hxy.1
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (mul_le_mul (monotoneOn_ascPochhammer_eval _ hx.1 hy hxy.1) (ih hx.2 hxy.2)
      (Finset.prod_nonneg fun j hj ↦ ascPochhammer_nonneg _ (hx.2 j hj))
      (ascPochhammer_nonneg _ hy)).trans (ascPochhammer_eval_mul_le hy _ _)

end OrderedCommSemiring

section StrictOrderedCommSemiring

variable {S : Type*} [CommSemiring S] [PartialOrder S] [IsStrictOrderedRing S]
  {ι : Type*} {s : Finset ι} {c : ι → ℕ} {x : ι → S} {y : S}

private theorem mul_prod_erase_ascPochhammer_eval_le [DecidableEq ι] (hx : ∀ i ∈ s, 0 ≤ x i)
    (hxy : ∀ i ∈ s, x i ≤ y) {i : ι} (hi : i ∈ s) :
    ∏ j ∈ s, (ascPochhammer S (c j)).eval (x j) ≤
      (ascPochhammer S (c i)).eval (x i) * (ascPochhammer S (∑ j ∈ s.erase i, c j)).eval y := by
  rw [← Finset.mul_prod_erase s _ hi]
  exact mul_le_mul_of_nonneg_left
    (prod_ascPochhammer_eval_le (fun j hj ↦ hx j (Finset.mem_of_mem_erase hj))
      fun j hj ↦ hxy j (Finset.mem_of_mem_erase hj)) (ascPochhammer_nonneg _ (hx i hi))

/-- The product of rising factorials is strictly below the rising factorial at the sum of the
indices when two of the indices are nonzero. -/
theorem prod_ascPochhammer_eval_lt (hx : ∀ i ∈ s, 0 ≤ x i) (hxy : ∀ i ∈ s, x i ≤ y) (hy : 0 < y)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hci : c i ≠ 0) (hcj : c j ≠ 0) :
    ∏ i ∈ s, (ascPochhammer S (c i)).eval (x i) < (ascPochhammer S (∑ i ∈ s, c i)).eval y := by
  classical
  have hS : ∑ k ∈ s.erase i, c k ≠ 0 := fun h ↦
    hcj (Finset.sum_eq_zero_iff.1 h j (Finset.mem_erase.2 ⟨hij.symm, hj⟩))
  rw [← Finset.add_sum_erase s c hi]
  exact (mul_prod_erase_ascPochhammer_eval_le hx hxy hi).trans_lt <|
    (mul_le_mul_of_nonneg_right (monotoneOn_ascPochhammer_eval _ (hx i hi) hy.le (hxy i hi))
      (ascPochhammer_nonneg _ hy.le)).trans_lt (ascPochhammer_eval_mul_lt hy hci hS)

/-- The product of rising factorials is strictly below the rising factorial at the sum of the
indices when some element with a nonzero index is below the bound. -/
theorem prod_ascPochhammer_eval_lt_of_lt (hx : ∀ i ∈ s, 0 ≤ x i) (hxy : ∀ i ∈ s, x i ≤ y)
    {i : ι} (hi : i ∈ s) (hci : c i ≠ 0) (hiy : x i < y) :
    ∏ i ∈ s, (ascPochhammer S (c i)).eval (x i) < (ascPochhammer S (∑ i ∈ s, c i)).eval y := by
  classical
  have hy : 0 < y := (hx i hi).trans_lt hiy
  rw [← Finset.add_sum_erase s c hi]
  exact (mul_prod_erase_ascPochhammer_eval_le hx hxy hi).trans_lt <|
    (mul_lt_mul_of_pos_right (strictMonoOn_ascPochhammer_eval hci (hx i hi) hy.le hiy)
      (ascPochhammer_pos _ y hy)).trans_le (ascPochhammer_eval_mul_le hy.le _ _)

end StrictOrderedCommSemiring
