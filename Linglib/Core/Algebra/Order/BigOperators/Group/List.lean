/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.List.Perm.Subperm

/-!
# Prefix sums of a sorted list

In an ordered additive commutative monoid, the first `k` entries of a list in increasing order have
the least sum among the sublists of `k` entries of any of its permutations. In particular every
prefix sum of the sorted list is at most the corresponding prefix sum of a permutation.

## Main results

* `List.Pairwise.sum_take_le_sum_of_subperm`: a prefix of a sorted list sums to at most any list of
  the same length drawn from it.
* `List.Pairwise.sum_take_le_sum_take_of_perm`: the prefix sums of a sorted list are at most those
  of a permutation.
-/

public section

namespace List

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {s t : List M}

theorem Pairwise.sum_take_le_sum_of_subperm (hs : s.Pairwise (· ≤ ·)) (h : t <+~ s) :
    (s.take t.length).sum ≤ t.sum := by
  classical
  induction s generalizing t with
  | nil => simp [subperm_nil.1 h]
  | cons a s ih =>
    rw [pairwise_cons] at hs
    rcases t with _ | ⟨b, t⟩
    · simp
    have he : (b :: t).erase a <+~ s := by simpa using h.erase a
    rw [length_cons, take_succ_cons, sum_cons]
    by_cases ha : a ∈ b :: t
    · have := ih hs.2 he
      rw [length_erase_of_mem ha] at this
      rw [(perm_cons_erase ha).sum_eq, sum_cons]
      exact add_le_add_right (by simpa using this) a
    · rw [erase_of_not_mem ha] at he
      rw [sum_cons]
      exact add_le_add (hs.1 b (he.subset mem_cons_self)) (ih hs.2 (subperm_cons_self.trans he))

theorem Pairwise.sum_take_le_sum_take_of_perm (hs : s.Pairwise (· ≤ ·)) (h : s ~ t) (i : ℕ) :
    (s.take i).sum ≤ (t.take i).sum := by
  have := hs.sum_take_le_sum_of_subperm ((take_sublist i t).subperm.trans h.symm.subperm)
  rwa [length_take, ← h.length_eq, ← take_take, take_length] at this

end List
