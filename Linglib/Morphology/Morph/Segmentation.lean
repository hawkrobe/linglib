/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Morphology.Morph.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Segmentations of a form into morphs

A segmentation of a form is the sequence of its morphs, each with its kind and its segments. It
assigns every position of the form the morph it lies in, and so sorts the positions into classes
that phonology refers to: the positions in a root, those that begin a morph, those that begin a
word, and those that are the only segment of their morph.

## Main definitions

* `Morphology.Segmentation`: the kinds and the segments of the morphs of a form, in order.
* `Morphology.Segmentation.form`: the form, the concatenation of the segments of the morphs.
* `Morphology.Segmentation.start`: the position at which a morph begins.
* `Morphology.Segmentation.InMorph`: a position lies in a morph.
* `Morphology.Segmentation.InRoot`, `Morphology.Segmentation.BeginsMorph`,
  `Morphology.Segmentation.IsSole`, `Morphology.Segmentation.BeginsWordAt`: the classes of
  positions.

## Main results

* `Morphology.Segmentation.InMorph.unique`: a position lies in at most one morph.
* `Morphology.Segmentation.BeginsWordAt.beginsMorph`: a position that begins a word begins a
  morph.
* `Morphology.Segmentation.BeginsWordAt.anti`: a position that begins a word at a looser
  attachment begins one at a tighter attachment.

## Implementation notes

Positions are natural numbers, and a position past the end of the form lies in no morph and in no
class. The lengths of the morphs are a composition of the length of the form when no morph is
empty, and `start` is then mathlib's `Composition.sizeUpTo`; a morph is not required to be
nonempty, and an empty one contains no position.

A morph begins a word at an attachment when it is the first or is not joined at that attachment
to the morph before it, the relation `Morph.wordsAt` splits a sequence of morphs by.

## References

* [haspelmath-2020]
-/

@[expose] public section

namespace Morphology

/-- A segmentation of a form into morphs: the kind and the segments of each morph, in order. -/
abbrev Segmentation (α : Type*) := List (Morph.Kind × List α)

namespace Segmentation

variable {α : Type*} (ms ns : Segmentation α) {m : Morph.Kind × List α} {i j k : ℕ}
  {l l' : Morph.Attachment}

/-- `ms.form` is the form that `ms` segments, the concatenation of the segments of its morphs. -/
def form : List α := ms.flatMap Prod.snd

@[simp] theorem form_nil : form ([] : Segmentation α) = [] := rfl

@[simp] theorem form_cons : form (m :: ms) = m.2 ++ ms.form := rfl

@[simp] theorem form_append : form (ms ++ ns) = ms.form ++ ns.form := List.flatMap_append

/-! ### The position at which a morph begins -/

/-- `ms.start i` is the position at which the `i`th morph begins, the number of segments in the
morphs before it. -/
def start (i : ℕ) : ℕ := ((ms.map (·.2.length)).take i).sum

@[simp] theorem start_zero : ms.start 0 = 0 := by simp [start]

@[simp] theorem start_nil : start ([] : Segmentation α) i = 0 := by simp [start]

@[simp] theorem start_cons_succ : start (m :: ms) (i + 1) = m.2.length + ms.start i := by
  simp [start]

theorem start_mono : Monotone ms.start := List.monotone_sum_take _

theorem start_succ (h : ms[i]? = some m) : ms.start (i + 1) = ms.start i + m.2.length := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp [start, List.sum_take_succ _ _ (show i < (ms.map (·.2.length)).length by simpa using hi)]

theorem start_of_length_le (h : ms.length ≤ i) : ms.start i = ms.form.length := by
  simp [start, form, List.take_of_length_le (show (ms.map (·.2.length)).length ≤ i by simpa using h),
    List.length_flatMap]

@[simp] theorem start_length : ms.start ms.length = ms.form.length :=
  ms.start_of_length_le le_rfl

theorem start_le_length_form (i : ℕ) : ms.start i ≤ ms.form.length := by
  rcases le_total i ms.length with h | h
  · exact ms.start_length ▸ ms.start_mono h
  · exact (ms.start_of_length_le h).le

@[simp] theorem start_append_length_add :
    (ms ++ ns).start (ms.length + i) = ms.form.length + ns.start i := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.cons_append, List.length_cons, Nat.add_right_comm, start_cons_succ, ih]
    simp [Nat.add_assoc]

@[simp] theorem start_append_length : (ms ++ ns).start ms.length = ms.form.length := by
  simpa using ms.start_append_length_add ns (i := 0)

/-! ### The morph a position lies in -/

/-- `ms.InMorph i k` holds when position `k` of the form lies in the `i`th morph. -/
def InMorph (i k : ℕ) : Prop := ms.start i ≤ k ∧ k < ms.start (i + 1)

instance : Decidable (ms.InMorph i k) := inferInstanceAs (Decidable (_ ∧ _))

variable {ms}

theorem InMorph.lt_length (h : ms.InMorph i k) : i < ms.length := by
  by_contra hi
  have h₁ := ms.start_of_length_le (Nat.le_of_not_gt hi)
  have h₂ := ms.start_of_length_le (i := i + 1) (by omega)
  have := h.1.trans_lt h.2
  omega

theorem InMorph.lt_length_form (h : ms.InMorph i k) : k < ms.form.length :=
  h.2.trans_le (ms.start_le_length_form _)

/-- A position lies in at most one morph. -/
theorem InMorph.unique (h : ms.InMorph i k) (h' : ms.InMorph j k) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd (h.2.trans_le ((ms.start_mono hlt).trans h'.1)) (lt_irrefl _)
  · exact absurd (h'.2.trans_le ((ms.start_mono hlt).trans h.1)) (lt_irrefl _)

theorem InMorph.exists_and_iff (h : ms.InMorph i k) {Q : ℕ → Prop} :
    (∃ j, ms.InMorph j k ∧ Q j) ↔ Q i :=
  ⟨fun ⟨_, hj, hq⟩ ↦ h.unique hj ▸ hq, fun hq ↦ ⟨i, h, hq⟩⟩

theorem exists_inMorph_and_iff_bounded {Q : ℕ → Prop} :
    (∃ i, ms.InMorph i k ∧ Q i) ↔ ∃ i < ms.length, ms.InMorph i k ∧ Q i :=
  ⟨fun ⟨i, h, hq⟩ ↦ ⟨i, h.lt_length, h, hq⟩, fun ⟨i, _, h⟩ ↦ ⟨i, h⟩⟩

/-- A nonempty morph contains the position at which it begins. -/
theorem inMorph_start (h : ms.start i < ms.start (i + 1)) : ms.InMorph i (ms.start i) :=
  ⟨le_rfl, h⟩

/-- A nonempty morph contains the position before the next morph begins. -/
theorem inMorph_start_succ_sub_one (h : ms.start i < ms.start (i + 1)) :
    ms.InMorph i (ms.start (i + 1) - 1) :=
  ⟨by omega, by omega⟩

variable (ms)

/-! ### Classes of positions -/

/-- `ms.InRoot k` holds when position `k` lies in a root. -/
def InRoot (k : ℕ) : Prop := ∃ i, ms.InMorph i k ∧ ∃ m ∈ ms[i]?, m.1 = .root

/-- `ms.BeginsMorph k` holds when position `k` is the first of its morph. -/
def BeginsMorph (k : ℕ) : Prop := ∃ i, ms.InMorph i k ∧ k = ms.start i

/-- `ms.IsSole k` holds when position `k` is the only one of its morph. -/
def IsSole (k : ℕ) : Prop := ∃ i, ms.InMorph i k ∧ ms.start (i + 1) = ms.start i + 1

/-- `ms.JoinedAt l i` holds when the `i`th morph and the morph before it are in one word at the
attachment `l`. -/
def JoinedAt (l : Morph.Attachment) (i : ℕ) : Prop :=
  ∃ a ∈ (ms.take i).getLast?, ∃ b ∈ ms[i]?, a.1.JoinsAt l b.1

/-- `ms.BeginsWordAt l k` holds when position `k` is the first of a word at the attachment `l`:
the first of a morph that is not joined at `l` to the morph before it. -/
def BeginsWordAt (l : Morph.Attachment) (k : ℕ) : Prop :=
  ∃ i, ms.InMorph i k ∧ k = ms.start i ∧ ¬ ms.JoinedAt l i

instance : DecidablePred ms.InRoot := fun _ ↦
  decidable_of_iff _ exists_inMorph_and_iff_bounded.symm

instance : DecidablePred ms.BeginsMorph := fun _ ↦
  decidable_of_iff _ exists_inMorph_and_iff_bounded.symm

instance : DecidablePred ms.IsSole := fun _ ↦
  decidable_of_iff _ exists_inMorph_and_iff_bounded.symm

instance : Decidable (ms.JoinedAt l i) :=
  inferInstanceAs (Decidable (∃ a ∈ (ms.take i).getLast?, ∃ b ∈ ms[i]?, a.1.JoinsAt l b.1))

instance : DecidablePred (ms.BeginsWordAt l) := fun _ ↦
  decidable_of_iff _ exists_inMorph_and_iff_bounded.symm

variable {ms}

@[simp] theorem not_joinedAt_zero : ¬ ms.JoinedAt l 0 := by simp [JoinedAt]

theorem JoinedAt.mono (h : l ≤ l') : ms.JoinedAt l i → ms.JoinedAt l' i :=
  fun ⟨a, ha, b, hb, hj⟩ ↦ ⟨a, ha, b, hb, hj.mono h⟩

@[simp] theorem joinedAt_append_length {ms ns : Segmentation α} :
    (ms ++ m :: ns).JoinedAt l ms.length ↔ ∃ a ∈ ms.getLast?, a.1.JoinsAt l m.1 := by
  simp [JoinedAt]

@[simp] theorem joinedAt_append_length_succ {ms ns : Segmentation α}
    {a b : Morph.Kind × List α} :
    (ms ++ a :: b :: ns).JoinedAt l (ms.length + 1) ↔ a.1.JoinsAt l b.1 := by
  simp [JoinedAt, List.take_append]

theorem InMorph.inRoot_iff (h : ms.InMorph i k) : ms.InRoot k ↔ ∃ m ∈ ms[i]?, m.1 = .root :=
  h.exists_and_iff

theorem InMorph.beginsMorph_iff (h : ms.InMorph i k) : ms.BeginsMorph k ↔ k = ms.start i :=
  h.exists_and_iff (Q := fun j ↦ k = ms.start j)

theorem InMorph.isSole_iff (h : ms.InMorph i k) :
    ms.IsSole k ↔ ms.start (i + 1) = ms.start i + 1 :=
  h.exists_and_iff (Q := fun j ↦ ms.start (j + 1) = ms.start j + 1)

theorem InMorph.beginsWordAt_iff (h : ms.InMorph i k) :
    ms.BeginsWordAt l k ↔ k = ms.start i ∧ ¬ ms.JoinedAt l i :=
  h.exists_and_iff (Q := fun j ↦ k = ms.start j ∧ ¬ ms.JoinedAt l j)

/-- A position that begins a word begins a morph. -/
theorem BeginsWordAt.beginsMorph : ms.BeginsWordAt l k → ms.BeginsMorph k :=
  fun ⟨i, h, hk, _⟩ ↦ ⟨i, h, hk⟩

/-- Words at a tighter attachment are shorter, so a position that begins a word at a looser
attachment begins one at a tighter attachment. -/
theorem BeginsWordAt.anti (h : l ≤ l') : ms.BeginsWordAt l' k → ms.BeginsWordAt l k :=
  fun ⟨i, hi, hk, hj⟩ ↦ ⟨i, hi, hk, fun hj' ↦ hj (hj'.mono h)⟩

/-- A position that is the only one of its morph begins it. -/
theorem IsSole.beginsMorph : ms.IsSole k → ms.BeginsMorph k :=
  fun ⟨i, h, hs⟩ ↦ ⟨i, h, by have := h.1; have := h.2; omega⟩

end Segmentation

end Morphology
