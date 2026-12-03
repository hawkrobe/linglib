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
word, and those that are the only segment of their morph. The words of a segmentation are a
coarser segmentation of the same form, and a position begins a word exactly when it begins a
morph of that one.

## Main definitions

* `Morphology.Segmentation`: the kinds and the segments of the morphs of a form, in order.
* `Morphology.Segmentation.form`: the form, the concatenation of the segments of the morphs.
* `Morphology.Segmentation.start`, `Morphology.Segmentation.last`: the positions at which a morph
  begins and ends.
* `Morphology.Segmentation.InMorph`: a position lies in a morph.
* `Morphology.Segmentation.InRoot`, `Morphology.Segmentation.BeginsMorph`,
  `Morphology.Segmentation.IsSole`, `Morphology.Segmentation.BeginsWordAt`: the classes of
  positions.
* `Morphology.Segmentation.wordsAt`: the segmentation of the form into its words.

## Main results

* `Morphology.Segmentation.InMorph.unique`: a position lies in at most one morph.
* `Morphology.Segmentation.BeginsWordAt.beginsMorph`: a position that begins a word begins a
  morph.
* `Morphology.Segmentation.BeginsWordAt.anti`: a position that begins a word at a looser
  attachment begins one at a tighter attachment.
* `Morphology.Segmentation.beginsMorph_wordsAt`: where no morph is empty, the positions that
  begin a morph of the segmentation into words are those that begin a word.

## Implementation notes

Positions are natural numbers, and a position past the end of the form lies in no morph and in no
class. The lengths of the morphs are a composition of the length of the form when no morph is
empty, and `start` is then mathlib's `Composition.sizeUpTo`; a morph is not required to be
nonempty, and an empty one contains no position.

A morph begins a word at an attachment when it is the first or is not joined at that attachment
to the morph before it, the relation `Morph.wordsAt` splits a sequence of morphs by. A word of
`wordsAt` has the kind of a root when it contains one and of a free form otherwise, so the
positions in a root of the segmentation into words are those in a lexical word.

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

variable {ms} in
/-- A nonempty morph ends after it begins. -/
theorem start_lt_start_succ (hm : ms[i]? = some m) (hne : m.2 ≠ []) :
    ms.start i < ms.start (i + 1) := by
  have := List.length_pos_iff.2 hne
  rw [ms.start_succ hm]
  omega

theorem start_of_length_le (h : ms.length ≤ i) : ms.start i = ms.form.length := by
  have h' : (ms.map (·.2.length)).length ≤ i := by simpa using h
  simp [start, form, List.take_of_length_le h', List.length_flatMap]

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
def JoinedAt (l : Morph.Attachment) : ℕ → Prop
  | 0 => False
  | i + 1 => ∃ a ∈ ms[i]?, ∃ b ∈ ms[i + 1]?, a.1.JoinsAt l b.1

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
  match i with
  | 0 => inferInstanceAs (Decidable False)
  | i + 1 => inferInstanceAs (Decidable (∃ a ∈ ms[i]?, ∃ b ∈ ms[i + 1]?, a.1.JoinsAt l b.1))

instance : DecidablePred (ms.BeginsWordAt l) := fun _ ↦
  decidable_of_iff _ exists_inMorph_and_iff_bounded.symm

variable {ms}

@[simp] theorem not_joinedAt_zero : ¬ ms.JoinedAt l 0 := id

theorem joinedAt_succ :
    ms.JoinedAt l (i + 1) ↔ ∃ a ∈ ms[i]?, ∃ b ∈ ms[i + 1]?, a.1.JoinsAt l b.1 := Iff.rfl

theorem joinedAt_succ_of_getElem? {m₁ m₂ : Morph.Kind × List α} (h₁ : ms[i]? = some m₁)
    (h₂ : ms[i + 1]? = some m₂) : ms.JoinedAt l (i + 1) ↔ m₁.1.JoinsAt l m₂.1 := by
  simp [joinedAt_succ, h₁, h₂]

theorem JoinedAt.lt_length (h : ms.JoinedAt l i) : i < ms.length := by
  cases i with
  | zero => exact h.elim
  | succ i =>
    obtain ⟨_, _, b, hb, _⟩ := h
    exact (List.getElem?_eq_some_iff.1 hb).1

theorem JoinedAt.mono (h : l ≤ l') : ms.JoinedAt l i → ms.JoinedAt l' i := by
  cases i with
  | zero => exact id
  | succ i => exact fun ⟨a, ha, b, hb, hj⟩ ↦ ⟨a, ha, b, hb, hj.mono h⟩

@[simp] theorem joinedAt_append_length {ms ns : Segmentation α} :
    (ms ++ m :: ns).JoinedAt l ms.length ↔ ∃ a ∈ ms.getLast?, a.1.JoinsAt l m.1 := by
  induction ms using List.reverseRecOn with
  | nil => simp
  | append_singleton ms a _ => simp [joinedAt_succ]

@[simp] theorem joinedAt_append_length_succ {ms ns : Segmentation α}
    {a b : Morph.Kind × List α} :
    (ms ++ a :: b :: ns).JoinedAt l (ms.length + 1) ↔ a.1.JoinsAt l b.1 := by
  simp [joinedAt_succ]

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


/-! ### The first and the last position of a morph -/

variable (ms) in
/-- `ms.last i` is the position of the last segment of the `i`th morph. -/
def last (i : ℕ) : ℕ := ms.start (i + 1) - 1

section Ends

variable (hm : ms[i]? = some m) (hne : m.2 ≠ [])
include hm hne

theorem inMorph_start_of_ne_nil : ms.InMorph i (ms.start i) :=
  inMorph_start (start_lt_start_succ hm hne)

theorem inMorph_last : ms.InMorph i (ms.last i) :=
  inMorph_start_succ_sub_one (start_lt_start_succ hm hne)

theorem inRoot_start : ms.InRoot (ms.start i) ↔ m.1 = .root := by
  rw [(inMorph_start_of_ne_nil hm hne).inRoot_iff]; simp [hm]

theorem beginsMorph_start : ms.BeginsMorph (ms.start i) :=
  (inMorph_start_of_ne_nil hm hne).beginsMorph_iff.2 rfl

theorem isSole_start : ms.IsSole (ms.start i) ↔ m.2.length = 1 := by
  rw [(inMorph_start_of_ne_nil hm hne).isSole_iff, ms.start_succ hm]; simp

/-- The first position of a morph begins a word when the morph is not joined to the one before
it. -/
theorem beginsWordAt_start : ms.BeginsWordAt l (ms.start i) ↔ ¬ ms.JoinedAt l i := by
  rw [(inMorph_start_of_ne_nil hm hne).beginsWordAt_iff]; simp

theorem inRoot_last : ms.InRoot (ms.last i) ↔ m.1 = .root := by
  rw [(inMorph_last hm hne).inRoot_iff]; simp [hm]

/-- The last position of a morph begins it when the morph has one segment. -/
theorem beginsMorph_last : ms.BeginsMorph (ms.last i) ↔ m.2.length = 1 := by
  have := List.length_pos_iff.2 hne
  rw [(inMorph_last hm hne).beginsMorph_iff, last, ms.start_succ hm]; omega

theorem isSole_last : ms.IsSole (ms.last i) ↔ m.2.length = 1 := by
  rw [(inMorph_last hm hne).isSole_iff, ms.start_succ hm]; simp

/-- The last position of a morph begins a word when the morph has one segment and is not joined
to the one before it. -/
theorem beginsWordAt_last :
    ms.BeginsWordAt l (ms.last i) ↔ m.2.length = 1 ∧ ¬ ms.JoinedAt l i := by
  have := List.length_pos_iff.2 hne
  rw [(inMorph_last hm hne).beginsWordAt_iff, last, ms.start_succ hm]
  exact and_congr_left fun _ ↦ by omega

end Ends

/-! ### Words -/

/-- Where no morph is empty, the positions that begin a morph are those at which a morph
begins. -/
theorem beginsMorph_iff_exists_start (h : ∀ m ∈ ms, m.2 ≠ []) :
    ms.BeginsMorph k ↔ ∃ i < ms.length, k = ms.start i :=
  ⟨fun ⟨i, hi, hk⟩ ↦ ⟨i, hi.lt_length, hk⟩,
    fun ⟨i, hi, hk⟩ ↦ ⟨i, hk ▸ inMorph_start (start_lt_start_succ (List.getElem?_eq_getElem hi)
      (h _ (List.getElem_mem hi))), hk⟩⟩

theorem beginsWordAt_iff_exists_start (h : ∀ m ∈ ms, m.2 ≠ []) :
    ms.BeginsWordAt l k ↔ ∃ i < ms.length, k = ms.start i ∧ ¬ ms.JoinedAt l i :=
  ⟨fun ⟨i, hi, hk⟩ ↦ ⟨i, hi.lt_length, hk⟩,
    fun ⟨i, hi, hk, hj⟩ ↦ ⟨i, hk ▸ inMorph_start (start_lt_start_succ (List.getElem?_eq_getElem hi)
      (h _ (List.getElem_mem hi))), hk, hj⟩⟩

variable (ms)

/-- The kind of a word: that of a root when one of its morphs is a root, and that of a free form
otherwise. -/
def wordKind (w : Segmentation α) : Morph.Kind := if ∃ m ∈ w, m.1 = .root then .root else .free

/-- `ms.wordsAt l` is the segmentation of the form into its words at the attachment `l`, the
maximal runs of morphs joined at `l`, a word with a root counting as a root. -/
def wordsAt (l : Morph.Attachment) : Segmentation α :=
  (ms.splitBy fun a b ↦ decide (a.1.JoinsAt l b.1)).map fun w ↦ (wordKind w, form w)

variable {ms}

private theorem form_map_form (L : List (Segmentation α)) (g : Segmentation α → Morph.Kind) :
    form (L.map fun w ↦ (g w, form w)) = form L.flatten := by
  induction L <;> simp_all

@[simp] theorem form_wordsAt : (ms.wordsAt l).form = ms.form := by
  rw [wordsAt, form_map_form, List.flatten_splitBy]

/-- A block of a coarser segmentation begins where its first morph does. -/
theorem start_map_form (L : List (Segmentation α)) (g : Segmentation α → Morph.Kind) (j : ℕ) :
    start (L.map fun w ↦ (g w, form w)) j =
      start L.flatten ((L.map List.length).take j).sum := by
  induction L generalizing j with
  | nil => simp
  | cons w L ih => cases j <;> simp [ih]

private theorem lt_length_and_not_joinedAt_iff {L : List (Segmentation α)} (hn : [] ∉ L)
    (hc : ∀ w ∈ L, w.IsChain fun a b ↦ decide (a.1.JoinsAt l b.1) = true)
    (hc' : L.IsChain fun v w ↦ ∃ hv hw, decide ((v.getLast hv).1.JoinsAt l (w.head hw).1) = false) :
    i < L.flatten.length ∧ ¬ JoinedAt L.flatten l i ↔
      ∃ j < L.length, i = ((L.map List.length).take j).sum := by
  induction L generalizing i with
  | nil => simp
  | cons w L ih =>
    have hw : w ≠ [] := fun h ↦ hn (h ▸ List.mem_cons_self)
    have ih := fun i ↦ ih (i := i) (fun h ↦ hn (List.mem_cons_of_mem _ h))
      (fun v hv ↦ hc v (List.mem_cons_of_mem _ hv)) hc'.tail
    have hlen := List.length_pos_iff.2 hw
    have key : ∀ i', (∃ j < (w :: L).length,
          w.length + i' = (((w :: L).map List.length).take j).sum) ↔
        ∃ j < L.length, i' = ((L.map List.length).take j).sum := fun i' ↦
      ⟨by
        rintro ⟨j, hj, e⟩
        cases j with
        | zero => rw [List.take_zero, List.sum_nil] at e; omega
        | succ j => exact ⟨j, by simpa using hj, by simpa using e⟩,
      fun ⟨j, hj, e⟩ ↦ ⟨j + 1, by simpa using hj, by simp [e]⟩⟩
    rcases lt_or_ge i w.length with hi | hi
    · cases i with
      | zero => exact iff_of_true ⟨by simp; omega, not_joinedAt_zero⟩ ⟨0, by simp, by simp⟩
      | succ i =>
        refine iff_of_false (fun h ↦ h.2 ?_) ?_
        · have := (List.isChain_iff_getElem.1 (hc w List.mem_cons_self)) i hi
          exact ⟨w[i], by simp [List.getElem?_append_left (Nat.lt_of_succ_lt hi)], w[i + 1],
            by simp [List.getElem?_append_left hi], by simpa using this⟩
        · rintro ⟨j, hj, e⟩
          cases j with
          | zero => simp at e
          | succ j => simp at e; omega
    · obtain ⟨i', rfl⟩ : ∃ i', i = w.length + i' := ⟨i - w.length, by omega⟩
      rw [key, ← ih]
      cases i' with
      | zero =>
        refine and_congr (by simp) (iff_of_true ?_ not_joinedAt_zero)
        cases L with
        | nil => exact fun h ↦ absurd h.lt_length (by simp)
        | cons v L =>
          obtain ⟨hv, hv', h⟩ := (List.isChain_cons_cons.1 hc').1
          obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hv'
          simpa [List.getLast?_eq_some_getLast hv] using of_decide_eq_false h
      | succ i' =>
        refine and_congr (by simp) (not_congr ?_)
        rw [← Nat.add_assoc, joinedAt_succ, joinedAt_succ, Nat.add_assoc]
        simp [List.getElem?_append_right]


/-- A position begins a morph of the segmentation into words exactly when it begins a word. -/
theorem beginsMorph_wordsAt (h : ∀ m ∈ ms, m.2 ≠ []) :
    (ms.wordsAt l).BeginsMorph k ↔ ms.BeginsWordAt l k := by
  obtain ⟨L, hL⟩ : ∃ L, ms.splitBy (fun a b ↦ decide (a.1.JoinsAt l b.1)) = L := ⟨_, rfl⟩
  obtain ⟨rfl, hn, hc, hc'⟩ := List.splitBy_eq_iff.1 hL
  have hne : ∀ m ∈ L.map fun w ↦ (wordKind w, form w), m.2 ≠ [] := by
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ w hw rfl
    obtain ⟨m, w, rfl⟩ := List.exists_cons_of_ne_nil (ne_of_mem_of_not_mem hw hn)
    simpa using fun hm ↦ absurd hm (h m (List.mem_flatten.2 ⟨_, hw, List.mem_cons_self⟩))
  rw [wordsAt, hL, beginsMorph_iff_exists_start hne, beginsWordAt_iff_exists_start h]
  simp only [start_map_form, List.length_map]
  exact ⟨fun ⟨j, hj, hk⟩ ↦
      have := (lt_length_and_not_joinedAt_iff hn hc hc').2 ⟨j, hj, rfl⟩
      ⟨_, this.1, hk, this.2⟩,
    fun ⟨i, hi, hk, hj⟩ ↦
      have ⟨j, hj, e⟩ := (lt_length_and_not_joinedAt_iff hn hc hc').1 ⟨hi, hj⟩
      ⟨j, hj, e ▸ hk⟩⟩

end Segmentation

end Morphology
