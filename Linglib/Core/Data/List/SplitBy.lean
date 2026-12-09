/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.SplitBy

/-!
# Splitting a list by two relations

`List.splitBy r l` cuts `l` between each pair of adjacent elements `x`, `y` with `r x y` false.
`Mathlib/Data/List/SplitBy.lean` characterizes the result for one relation. This file describes
it one element at a time and by the positions of the cuts, and compares the results for two
relations: splitting by `s` and then splitting each piece by `r` cuts wherever either relation is
false. [UPSTREAM] candidate for that file.

## Main results

* `List.splitBy_cons_cons_of_pos`, `List.splitBy_cons_cons_of_neg`: `splitBy r (a :: b :: l)`
  adds `a` to the first piece of `splitBy r (b :: l)` when `r a b`, and begins a new piece
  otherwise.
* `List.splitBy_congr`: relations that agree on the adjacent elements of a list split it alike.
* `List.splitBy_flatten_eq_flatMap`: a list of nonempty lists whose junctions are cut is split
  piece by piece.
* `List.flatMap_splitBy_splitBy`: splitting by `s` and then by `r` splits by their conjunction.
* `List.exists_sum_take_splitBy_eq_succ`: a piece of `splitBy r l` begins at position `i + 1`
  exactly when `r l[i] l[i + 1]` is false.
-/

public section

namespace List

variable {α β : Type*} {r s : α → α → Bool} {a b : α} {l : List α}

theorem splitBy_cons_cons_of_neg (h : r a b = false) :
    (a :: b :: l).splitBy r = [a] :: (b :: l).splitBy r :=
  splitBy_append_cons (l := [a]) l (by simpa using h)

theorem splitBy_cons_cons_of_pos (h : r a b) :
    (a :: b :: l).splitBy r = ((b :: l).splitBy r).modifyHead (a :: ·) := by
  obtain ⟨hf, hn, hc, hc'⟩ := splitBy_eq_iff.1 (rfl : (b :: l).splitBy r = _)
  generalize (b :: l).splitBy r = L at *
  match L with
  | [] => simp at hf
  | [] :: t => simp at hn
  | (c :: g) :: t =>
    obtain ⟨rfl, rfl⟩ : b = c ∧ l = g ++ t.flatten := by simpa using hf
    rw [splitBy_eq_iff]
    refine ⟨by simp, by simpa using hn, ?_, ?_⟩
    · simp only [modifyHead_cons, mem_cons, forall_eq_or_imp] at hc ⊢
      exact ⟨isChain_cons_cons.2 ⟨h, hc.1⟩, hc.2⟩
    · cases t with
      | nil => simp
      | cons d t => simpa [isChain_cons_cons] using hc'

/-- Relations that agree on the adjacent elements of a list split it alike. -/
theorem splitBy_congr (h : l.IsChain fun x y ↦ r x y = s x y) : l.splitBy r = l.splitBy s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [isChain_cons_cons] at h
      cases hr : r a b
      · rw [splitBy_cons_cons_of_neg hr, splitBy_cons_cons_of_neg (h.1 ▸ hr), ih h.2]
      · rw [splitBy_cons_cons_of_pos hr, splitBy_cons_cons_of_pos (h.1 ▸ hr), ih h.2]

theorem splitBy_map (f : β → α) (r : α → α → Bool) (l : List β) :
    (l.map f).splitBy r = (l.splitBy fun x y ↦ r (f x) (f y)).map (map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases hr : r (f a) (f b)
      · rw [map_cons, map_cons, splitBy_cons_cons_of_neg hr, ← map_cons, ih,
          splitBy_cons_cons_of_neg (r := fun x y ↦ r (f x) (f y)) hr]; rfl
      · rw [map_cons, map_cons, splitBy_cons_cons_of_pos hr, ← map_cons, ih,
          splitBy_cons_cons_of_pos (r := fun x y ↦ r (f x) (f y)) hr]
        cases (b :: l).splitBy fun x y ↦ r (f x) (f y) <;> rfl

/-- A list of nonempty lists, the last element of each unrelated to the first of the next, is
split piece by piece. -/
theorem splitBy_flatten_eq_flatMap {L : List (List α)} (hn : [] ∉ L)
    (hc : L.IsChain fun a b ↦ ∃ ha hb, r (a.getLast ha) (b.head hb) = false) :
    L.flatten.splitBy r = L.flatMap (splitBy r) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [mem_cons, not_or] at hn
    rw [flatten_cons, flatMap_cons, splitBy_append, ih hn.2 hc.tail]
    cases L with
    | nil => simp
    | cons b L =>
      obtain ⟨ha, hb, h⟩ := (isChain_cons_cons.1 hc).1
      intro x hx y hy
      rw [flatten_cons, head?_append_of_ne_nil _ hb] at hy
      rwa [← getLast_of_mem_getLast? hx, ← head_of_mem_head? hy]

/-- Splitting by `s` and then splitting each piece by `r` splits by the conjunction of `r` and
`s`. -/
theorem flatMap_splitBy_splitBy (r s : α → α → Bool) (l : List α) :
    (l.splitBy s).flatMap (splitBy r) = l.splitBy fun x y ↦ r x y && s x y := by
  conv_rhs => rw [← flatten_splitBy s l]
  rw [splitBy_flatten_eq_flatMap (nil_notMem_splitBy s l)
    ((isChain_getLast_head_splitBy s l).imp fun _ _ ⟨ha, hb, h⟩ ↦ ⟨ha, hb, by simp [h]⟩)]
  exact flatMap_congr fun g hg ↦ splitBy_congr <|
    (isChain_of_mem_splitBy hg).imp fun x y h ↦ by simp [h]

/-- Splitting by a coarser relation and then by a finer one splits by the finer one. -/
theorem flatMap_splitBy_splitBy_of_imp (h : ∀ x y, r x y → s x y) (l : List α) :
    (l.splitBy s).flatMap (splitBy r) = l.splitBy r := by
  rw [flatMap_splitBy_splitBy]
  exact congrArg (splitBy · l) <| funext₂ fun x y ↦ by have := h x y; cases hr : r x y <;> simp_all

/-! ### The positions at which the pieces begin -/

theorem exists_sum_take_splitBy_eq_zero :
    (∃ j < (l.splitBy r).length, (((l.splitBy r).map length).take j).sum = 0) ↔ l ≠ [] :=
  ⟨fun ⟨_, hj, _⟩ ↦ splitBy_ne_nil.1 (ne_nil_of_length_pos (Nat.zero_lt_of_lt hj)),
    fun h ↦ ⟨0, length_pos_iff.2 (splitBy_ne_nil.2 h), by simp⟩⟩

private theorem exists_sum_take_cons_eq_succ {c : List α} {L : List (List α)} {n : ℕ} :
    (∃ j < (c :: L).length, (((c :: L).map length).take j).sum = n + 1) ↔
      ∃ j < L.length, c.length + ((L.map length).take j).sum = n + 1 :=
  ⟨fun ⟨j, hj, e⟩ ↦ by
    cases j with
    | zero => simp at e
    | succ j => exact ⟨j, by simpa using hj, by simpa using e⟩,
  fun ⟨j, hj, e⟩ ↦ ⟨j + 1, by simpa using hj, by simpa using e⟩⟩

/-- A piece of `splitBy r l` begins at position `i + 1` exactly when `r` does not relate the
elements of `l` at positions `i` and `i + 1`. -/
theorem exists_sum_take_splitBy_eq_succ {i : ℕ} :
    (∃ j < (l.splitBy r).length, (((l.splitBy r).map length).take j).sum = i + 1) ↔
      ∃ x y, l[i]? = some x ∧ l[i + 1]? = some y ∧ r x y = false := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp [show splitBy r [a] = [[a]] from rfl]
    | cons b l =>
      cases hr : r a b
      · rw [splitBy_cons_cons_of_neg hr, exists_sum_take_cons_eq_succ]
        simp only [length_singleton, Nat.add_comm 1, Nat.add_right_cancel_iff]
        cases i with
        | zero => simpa [hr] using exists_sum_take_splitBy_eq_zero (r := r) (l := b :: l)
        | succ i => simpa using ih
      · rw [splitBy_cons_cons_of_pos hr]
        obtain ⟨h, P, hP⟩ := exists_cons_of_ne_nil (splitBy_ne_nil (r := r).2 (cons_ne_nil b l))
        have hh : h ≠ [] := ne_nil_of_mem_splitBy (hP ▸ mem_cons_self)
        rw [hP, modifyHead_cons, exists_sum_take_cons_eq_succ]
        cases i with
        | zero =>
          have := length_pos_iff.2 hh
          simp only [length_cons, getElem?_cons_zero, getElem?_cons_succ, Option.some.injEq]
          exact iff_of_false (fun ⟨j, _, e⟩ ↦ by omega) fun ⟨x, y, hx, hy, h⟩ ↦ by simp_all
        | succ i =>
          have := ih (i := i)
          rw [hP, exists_sum_take_cons_eq_succ] at this
          simpa [Nat.add_right_comm _ 1] using this

end List
