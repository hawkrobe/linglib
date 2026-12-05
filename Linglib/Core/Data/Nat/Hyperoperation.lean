module

public import Mathlib.Data.Nat.Hyperoperation

/-!
# Hyperoperations

[UPSTREAM] From level 2 on, a hyperoperation of a positive number at a positive count is positive.
-/

public section

theorem hyperoperation_ge_two_ne_zero (n : ℕ) {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    hyperoperation (n + 2) m (k + 1) ≠ 0 := by
  induction n generalizing k with
  | zero => rw [hyperoperation_two]; exact Nat.mul_ne_zero hm k.succ_ne_zero
  | succ n ih =>
    induction k with
    | zero => rwa [hyperoperation_ge_two_eq_self]
    | succ k ihk =>
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero ihk
      rw [hyperoperation_recursion, hj]
      exact ih j
