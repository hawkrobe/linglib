/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Pairwise

/-!
# Position in a list ordered by an asymmetric relation

In a list `l` that is pairwise related by an asymmetric relation `R`, the members related to the
entry `l[i]` are those before it, and the members `l[i]` is related to are those after it. So the
number of members of `l` satisfying `p` that stand before `l[i]` in the relation is a count over
`l.take i`, and the number after it a count over `l.drop (i + 1)`.

## Main results

* `List.Pairwise.rel_getElem_iff_mem_take`, `List.Pairwise.getElem_rel_iff_mem_drop`: the members
  related to an entry are the earlier entries, and those it is related to are the later ones.
* `List.Pairwise.card_filter_rel_getElem`, `List.Pairwise.card_filter_getElem_rel`: the two counts.
* `List.Nodup.pairwise_idxOf_lt`: a list without duplicates is ordered by position in it.
-/

public section

namespace List

variable {α : Type*} {R : α → α → Prop} [Std.Asymm R] {l : List α} {a : α} {i : ℕ}

theorem Pairwise.nodup_of_asymm (h : l.Pairwise R) : l.Nodup :=
  h.imp fun hab ↦ by
    rintro rfl
    exact asymm hab hab

theorem Pairwise.rel_getElem_iff_mem_take (h : l.Pairwise R) (hi : i < l.length) (ha : a ∈ l) :
    R a l[i] ↔ a ∈ l.take i := by
  refine ⟨fun hR ↦ ?_, fun ha' ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := getElem_of_mem ha
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩
    · exact absurd hR (asymm hR)
    · exact absurd hR (asymm (pairwise_iff_getElem.1 h i j hi hj hij))
  · obtain ⟨j, hj, rfl⟩ := mem_take_iff_getElem.1 ha'
    exact pairwise_iff_getElem.1 h j i (by omega) hi (by omega)

theorem Pairwise.getElem_rel_iff_mem_drop (h : l.Pairwise R) (hi : i < l.length) (ha : a ∈ l) :
    R l[i] a ↔ a ∈ l.drop (i + 1) := by
  refine ⟨fun hR ↦ ?_, fun ha' ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := getElem_of_mem ha
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact absurd hR (asymm (pairwise_iff_getElem.1 h j i hj hi hji))
    · exact absurd hR (asymm hR)
    · exact mem_drop_iff_getElem.2 ⟨j - (i + 1), by omega, by simp [Nat.add_sub_cancel' hij]⟩
  · obtain ⟨j, hj, rfl⟩ := mem_drop_iff_getElem.1 ha'
    exact pairwise_iff_getElem.1 h i (i + 1 + j) hi (by omega) (by omega)

variable [DecidableEq α] [DecidableRel R] (p : α → Prop) [DecidablePred p]

/-- In a list ordered by `R`, the members satisfying `p` that are related to an entry are counted
before it. -/
theorem Pairwise.card_filter_rel_getElem (h : l.Pairwise R) (hi : i < l.length) :
    ((l.toFinset.filter p).filter (R · l[i])).card = (l.take i).countP p := by
  rw [← (h.nodup_of_asymm.sublist (take_sublist i l)).card_eq_countP, Finset.filter_comm]
  congr 2
  ext a
  simp only [Finset.mem_filter, mem_toFinset]
  exact ⟨fun ⟨ha, hR⟩ ↦ (h.rel_getElem_iff_mem_take hi ha).1 hR,
    fun ha ↦ ⟨mem_of_mem_take ha, (h.rel_getElem_iff_mem_take hi (mem_of_mem_take ha)).2 ha⟩⟩

/-- In a list ordered by `R`, the members satisfying `p` that an entry is related to are counted
after it. -/
theorem Pairwise.card_filter_getElem_rel (h : l.Pairwise R) (hi : i < l.length) :
    ((l.toFinset.filter p).filter (R l[i] ·)).card = (l.drop (i + 1)).countP p := by
  rw [← (h.nodup_of_asymm.sublist (drop_sublist (i + 1) l)).card_eq_countP, Finset.filter_comm]
  congr 2
  ext a
  simp only [Finset.mem_filter, mem_toFinset]
  exact ⟨fun ⟨ha, hR⟩ ↦ (h.getElem_rel_iff_mem_drop hi ha).1 hR,
    fun ha ↦ ⟨mem_of_mem_drop ha, (h.getElem_rel_iff_mem_drop hi (mem_of_mem_drop ha)).2 ha⟩⟩

omit [Std.Asymm R] [DecidableRel R] in
/-- A list without duplicates is ordered by position in it. -/
theorem Nodup.pairwise_idxOf_lt (h : l.Nodup) : l.Pairwise (l.idxOf ⁻¹'o (· < ·)) :=
  pairwise_iff_getElem.2 fun i j hi hj hij ↦ by
    simpa only [Order.Preimage, h.idxOf_getElem] using hij

end List
