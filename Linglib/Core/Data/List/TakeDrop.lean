/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.TakeDrop

/-!
# Lemmas about `List.take` and `List.drop`

An element of `l.take n` is an entry of `l` at an index below `n`, and an element of `l.drop n`
is an entry from `n` on. Two lists have the same `take n` exactly when they agree at every index
below `n`. They then have the same `take m` for every `m ≤ n`, and appending to each a list from
a second such pair gives two lists with the same `take n` again.

## Main results

* `List.mem_take_iff_getElem?`, `List.mem_drop_iff_getElem?`: an element of `l.take n` or of
  `l.drop n` is an entry of `l` at an index below `n`, or from `n` on.
* `List.take_eq_take_iff_getElem?`, `List.drop_eq_drop_iff_getElem?`: two lists have the same
  `take n` or the same `drop n` exactly when they agree at every index below `n`, or from `n` on.
* `List.take_append_congr`: the first `n` elements of a concatenation are determined by the first
  `n` elements of each part.
-/

public section

namespace List

variable {α : Type*} {l l₁ l₂ : List α} {a : α} {m n : ℕ}

/-! ### Elements -/

theorem mem_take_iff_getElem? : a ∈ l.take n ↔ ∃ i < n, l[i]? = some a := by
  simp [mem_iff_getElem?, getElem?_take]

theorem mem_drop_iff_getElem? : a ∈ l.drop n ↔ ∃ i ≥ n, l[i]? = some a := by
  simp only [mem_iff_getElem?, getElem?_drop]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨n + i, Nat.le_add_right n i, h⟩,
    fun ⟨i, hn, h⟩ ↦ ⟨i - n, by rwa [Nat.add_sub_cancel' hn]⟩⟩

theorem lt_length_of_mem_drop (h : a ∈ l.drop n) : n < l.length :=
  Nat.not_le.mp (drop_eq_nil_iff.not.mp (ne_nil_of_mem h))

/-! ### Lists with the same prefix or suffix -/

theorem take_eq_take_iff_getElem? : l₁.take n = l₂.take n ↔ ∀ k < n, l₁[k]? = l₂[k]? := by
  refine ⟨fun h k hk ↦ by rw [← getElem?_take_of_lt hk, h, getElem?_take_of_lt hk],
    fun h ↦ ext_getElem? fun k ↦ ?_⟩
  rcases Nat.lt_or_ge k n with hk | hk
  · simpa only [getElem?_take_of_lt hk] using h k hk
  · simp [getElem?_take_eq_none hk]

theorem drop_eq_drop_iff_getElem? : l₁.drop n = l₂.drop n ↔ ∀ k, n ≤ k → l₁[k]? = l₂[k]? := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ext_getElem? fun k ↦ by
    simpa only [getElem?_drop] using h (n + k) (Nat.le_add_right n k)⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← getElem?_drop, h, getElem?_drop]

theorem take_eq_take_of_le (h : l₁.take m = l₂.take m) (hnm : n ≤ m) :
    l₁.take n = l₂.take n := by
  rw [← Nat.min_eq_left hnm, ← take_take, h, take_take]

theorem drop_eq_drop_of_le (h : l₁.drop m = l₂.drop m) (hmn : m ≤ n) :
    l₁.drop n = l₂.drop n := by
  rw [← Nat.add_sub_cancel' hmn, ← drop_drop, h, drop_drop]

/-- The first `n` elements of a concatenation are determined by the first `n` elements of each
part. -/
theorem take_append_congr {l₁' l₂' : List α} (h₁ : l₁.take n = l₁'.take n)
    (h₂ : l₂.take n = l₂'.take n) : (l₁ ++ l₂).take n = (l₁' ++ l₂').take n := by
  have key (a b : List α) : (a ++ b).take n = (a.take n ++ b.take n).take n := by
    simp [take_append, take_take, ← Nat.sub_eq_sub_min]
  rw [key, key l₁', h₁, h₂]

/-- A list shorter than `n` is the only list with its first `n` elements. -/
theorem eq_of_take_eq_of_length_lt (h : l₁.take n = l₂.take n) (hn : l₁.length < n) : l₁ = l₂ := by
  have hlen := congrArg length h
  rw [length_take, length_take] at hlen
  rwa [take_of_length_le (Nat.le_of_lt hn), take_of_length_le (by omega)] at h

end List
