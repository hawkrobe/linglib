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
  have hf : ∀ c ∈ s.erase b, (f + Pi.single b 1 : α → ℕ) c = f c := fun c hc ↦ by
    simp [(mem_erase.1 hc).1]
  have h := add_one_mul_choose_eq (f b + ∑ c ∈ s.erase b, f c) (f b)
  have hb' := notMem_erase b s
  rw [← insert_erase hb, multinomial_insert hb', multinomial_insert hb', sum_insert hb',
    multinomial_congr hf, sum_congr rfl hf, Pi.add_apply, Pi.single_eq_same,
    add_right_comm (f b) 1, ← mul_assoc _ _ (multinomial _ _), h]
  ring
