/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.Ring

/-!
# The multinomial coefficient after one more item

Raising one index `b` of a multinomial coefficient by one multiplies it by the new total over the
new value at `b`: `multinomial s (f + single b 1) * (f b + 1) = (∑ f + 1) * multinomial s f`.

[UPSTREAM] candidate for `Mathlib.Data.Nat.Choose.Multinomial`.
-/

public section

open Finset Nat

theorem Nat.multinomial_add_single_mul {α : Type*} [DecidableEq α] {s : Finset α} {b : α}
    (hb : b ∈ s) (f : α → ℕ) :
    multinomial s (f + Pi.single b 1) * (f b + 1) = (∑ c ∈ s, f c + 1) * multinomial s f := by
  have h := multinomial_spec s (f + Pi.single b 1)
  have hprod : ∏ c ∈ s, ((f + Pi.single b 1 : α → ℕ) c)! = (f b + 1) * ∏ c ∈ s, (f c)! := by
    rw [← mul_prod_erase s _ hb, ← mul_prod_erase s (fun c ↦ (f c)!) hb, ← mul_assoc]
    congr 1
    · simp [Nat.factorial_succ]
    · exact prod_congr rfl fun c hc ↦ by simp [(mem_erase.1 hc).1]
  have hsum : ∑ c ∈ s, (f + Pi.single b 1 : α → ℕ) c = ∑ c ∈ s, f c + 1 := by
    simp [sum_add_distrib, hb]
  rw [hprod, hsum, Nat.factorial_succ, ← multinomial_spec s f] at h
  have hpos : 0 < ∏ c ∈ s, (f c)! := prod_pos fun c _ ↦ Nat.factorial_pos (f c)
  exact Nat.eq_of_mul_eq_mul_left hpos (by
    rw [show ∀ P M B : ℕ, P * (M * B) = B * P * M from fun _ _ _ ↦ by ring, h, mul_left_comm])
