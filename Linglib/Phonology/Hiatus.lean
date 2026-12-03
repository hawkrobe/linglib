module

public import Linglib.Phonology.OptimalityTheory.Constraint.ForbiddenFactors
public import Linglib.Phonology.Segmental.Defs
public import Linglib.Core.Data.List.InsertIdx
public import Mathlib.Data.List.Chain

/-!
# Vowel hiatus

Hiatus is the adjacency of two vowels in separate syllables, which many languages repair where a
vowel-final morph meets a vowel-initial one by elision, glide formation, merger, diphthongization
or epenthesis. A form has a hiatus at a position when that position and the next both hold vowels.
Eliding either vowel, merging the two into one, and inserting a consonant between them each remove
that hiatus and no other, so the constraint against hiatus does not choose among these repairs.

## Main definitions

* `Phonology.Hiatus.Free`: no two adjacent segments of a form are both vowels.
* `Phonology.Hiatus.count`: the number of adjacent vowel pairs of a form, the violations of the
  constraint against hiatus.
* `Phonology.Hiatus.At`: a form has a hiatus at a position.

## Main results

* `Phonology.Hiatus.not_free_iff_exists_at`: a form is not free of hiatus exactly when it has a
  hiatus at some position.
* `Phonology.Hiatus.At.count_eraseIdx`, `Phonology.Hiatus.At.count_eraseIdx_succ`,
  `Phonology.Hiatus.At.count_set_eraseIdx`, `Phonology.Hiatus.At.count_insertIdx`: elision of
  the first vowel, elision of the second, merger and epenthesis each lower the count by one.

## Implementation notes

Forms carry no syllable boundaries, so `Hiatus.count` also counts a vowel sequence within one
syllable, such as a diphthong. Glide formation and diphthong formation, which turn on
syllabification, are not defined.

A repair is the operation on lists that it performs at the position of the hiatus: elision of
the first vowel is `List.eraseIdx k`, elision of the second `List.eraseIdx (k + 1)`, epenthesis
`List.insertIdx (k + 1)`, and merger into `v` the form `(fm.eraseIdx k).set k v`. Merger into the
second vowel has the form of elision of the first; the two remain different correspondences,
which violate UNIFORMITY and MAX respectively.

## References

* [casali-1997]
* [casali-2011]
-/

@[expose] public section

namespace Phonology.Hiatus

open OptimalityTheory

/-- A form is free of hiatus when no two adjacent segments are both vowels. -/
abbrev Free (fm : List Segment) : Prop :=
  fm.IsChain fun a b ↦ ¬(a.IsVowel ∧ b.IsVowel)

/-- `count fm` is the number of adjacent vowel pairs in the form, the violations of the markedness
constraint against hiatus. Since a form has no syllable boundaries, this is not quite NOHIATUS in
tableau (30) of [casali-2011], which the diphthong candidate [.kua.bo.] does not violate. -/
abbrev count : Constraint (List Segment) :=
  Constraint.ofForbiddenPairs fun a b ↦ a.IsVowel ∧ b.IsVowel

/-- The categorical ban and the violation count agree. -/
theorem free_iff_count_eq_zero (fm : List Segment) : Free fm ↔ count fm = 0 :=
  Constraint.ofForbiddenPairs_eq_zero_iff.symm

/-! ### Hiatus at a position -/

/-- `At fm k` holds when the form `fm` has a hiatus at position `k`: the segments at `k` and at
`k + 1` are both vowels. -/
def At (fm : List Segment) (k : ℕ) : Prop :=
  ∃ a ∈ fm[k]?, ∃ b ∈ fm[k + 1]?, a.IsVowel ∧ b.IsVowel

instance (fm : List Segment) (k : ℕ) : Decidable (At fm k) :=
  inferInstanceAs (Decidable (∃ a ∈ fm[k]?, ∃ b ∈ fm[k + 1]?, a.IsVowel ∧ b.IsVowel))

variable {fm l r : List Segment} {a b c v : Segment} {k : ℕ}

@[simp] theorem at_append_cons_cons :
    At (l ++ a :: b :: r) l.length ↔ a.IsVowel ∧ b.IsVowel := by
  simp [At]

/-- A form has a hiatus at `k` exactly when it is `l ++ a :: b :: r` with `l` of length `k` and
`a` and `b` vowels. -/
theorem at_iff_exists_append :
    At fm k ↔ ∃ l a b r, fm = l ++ a :: b :: r ∧ l.length = k ∧ a.IsVowel ∧ b.IsVowel := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hb
    refine ⟨fm.take k, a, fm[k + 1], fm.drop (k + 2), ?_, by simp; omega, hab⟩
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 ha
    rw [← List.drop_eq_getElem_cons hk, ← List.drop_eq_getElem_cons hk', List.take_append_drop]
  · rintro ⟨l, a, b, r, rfl, rfl, hab⟩
    exact at_append_cons_cons.2 hab

theorem At.lt_length (h : At fm k) : k + 1 < fm.length := by
  obtain ⟨_, _, b, hb, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hb).1

/-- A form is not free of hiatus exactly when it has a hiatus at some position. -/
theorem not_free_iff_exists_at : ¬ Free fm ↔ ∃ k, At fm k := by
  rw [Free, List.isChain_iff_forall_rel_of_append_cons_cons]
  constructor
  · intro h
    push Not at h
    obtain ⟨a, b, l₁, l₂, rfl, ha, hb⟩ := h
    exact ⟨l₁.length, at_append_cons_cons.2 ⟨ha, hb⟩⟩
  · rintro ⟨k, hk⟩ h
    obtain ⟨l, a, b, r, rfl, -, hab⟩ := at_iff_exists_append.1 hk
    exact h rfl hab

/-! ### The repairs remove the hiatus -/

private theorem count_append_cons_cons (l r : List Segment) (ha : a.IsVowel) (hb : b.IsVowel) :
    count (l ++ a :: b :: r) = count (l ++ [a]) + count (b :: r) + 1 := by
  simp [Constraint.ofForbiddenPairs_append_cons_cons, ha, hb, Nat.add_right_comm]

private theorem count_append_cons (l r : List Segment) (ha : a.IsVowel) (hb : b.IsVowel)
    (hv : v.IsVowel) : count (l ++ v :: r) = count (l ++ [a]) + count (b :: r) := by
  unfold count
  rw [Constraint.ofForbiddenPairs_split,
    Constraint.ofForbiddenPairs_congr_last _ (a := v) (b := a) (by simp [hv, ha]),
    Constraint.ofForbiddenPairs_congr_head _ (a := v) (b := b) (by simp [hv, hb])]

/-- Merger of the two vowels into a vowel removes the hiatus and no other. -/
theorem At.count_set_eraseIdx (h : At fm k) (hv : v.IsVowel) :
    count ((fm.eraseIdx k).set k v) + 1 = count fm := by
  obtain ⟨l, a, b, r, rfl, rfl, ha, hb⟩ := at_iff_exists_append.1 h
  rw [count_append_cons_cons l r ha hb, ← count_append_cons l r ha hb hv]
  simp [List.eraseIdx_append_of_length_le]

/-- Elision of the first vowel removes the hiatus and no other. -/
theorem At.count_eraseIdx (h : At fm k) : count (fm.eraseIdx k) + 1 = count fm := by
  obtain ⟨l, a, b, r, rfl, rfl, ha, hb⟩ := at_iff_exists_append.1 h
  rw [count_append_cons_cons l r ha hb, ← count_append_cons l r ha hb hb]
  simp [List.eraseIdx_append_of_length_le]

/-- Elision of the second vowel removes the hiatus and no other. -/
theorem At.count_eraseIdx_succ (h : At fm k) : count (fm.eraseIdx (k + 1)) + 1 = count fm := by
  obtain ⟨l, a, b, r, rfl, rfl, ha, hb⟩ := at_iff_exists_append.1 h
  rw [count_append_cons_cons l r ha hb, ← count_append_cons l r ha hb ha]
  simp [List.eraseIdx_append_of_length_le]

/-- Insertion of a consonant between the two vowels removes the hiatus and no other. -/
theorem At.count_insertIdx (h : At fm k) (hc : ¬ c.IsVowel) :
    count (fm.insertIdx (k + 1) c) + 1 = count fm := by
  obtain ⟨l, a, b, r, rfl, rfl, ha, hb⟩ := at_iff_exists_append.1 h
  rw [count_append_cons_cons l r ha hb]
  simp [List.insertIdx_append_of_length_le, List.insertIdx_succ_cons,
    Constraint.ofForbiddenPairs_append_cons_cons, hc]

end Phonology.Hiatus
