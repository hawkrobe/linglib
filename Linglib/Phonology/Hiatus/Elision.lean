module

public import Linglib.Phonology.Hiatus
public import Linglib.Morphology.Morph.Segmentation

/-!
# Hiatus between two morphs

Where the final vowel of one morph meets the initial vowel of the next, eliding either removes the
hiatus, and which one goes depends on the positions the two vowels occupy in the segmented form:
whether each lies in a root, begins a morph, begins a word, or is the whole of its morph. This file
defines a hiatus between two adjacent morphs of a segmented form and reads these positions of its
two vowels off the kinds and the lengths of the two morphs and the morph before them.

## Main definitions

* `Phonology.Hiatus.Context`: a hiatus between two adjacent morphs of a segmented form.
* `Phonology.Hiatus.Context.morphs`: the segmented form.
* `Phonology.Hiatus.Context.toJuncture`: the juncture at which the two vowels meet in the form.

## Main results

* `Phonology.Hiatus.Context.beginsWordAt_v1Idx`: the first vowel begins a word when it is the whole
  of a morph that is not joined to the morph before it.
* `Phonology.Hiatus.Context.beginsWordAt_v2Idx`: the second vowel begins a word when its morph is
  not joined to the first.

## References

* [casali-1997]
* [haspelmath-2020]
-/

@[expose] public section

namespace Phonology.Hiatus

open Morphology

/-- A context is a hiatus between two adjacent morphs of a segmented form: a morph `leftBody ++ [v1]`
that ends in a vowel, a morph `v2 :: rightBody` that begins with one, and the morphs before and
after them. -/
structure Context where
  /-- The morphs before the first. -/
  before : Segmentation Segment
  /-- The kind of the first morph. -/
  leftKind : Morph.Kind
  /-- The first morph without its final vowel. -/
  leftBody : List Segment
  /-- The final vowel of the first morph. -/
  v1 : Segment
  /-- The initial vowel of the second morph. -/
  v2 : Segment
  /-- The second morph without its initial vowel. -/
  rightBody : List Segment
  /-- The kind of the second morph. -/
  rightKind : Morph.Kind
  /-- The morphs after the second. -/
  after : Segmentation Segment
  /-- The final segment of the first morph is a vowel. -/
  v1_isVowel : v1.IsVowel
  /-- The initial segment of the second morph is a vowel. -/
  v2_isVowel : v2.IsVowel

namespace Context

variable (c : Context) {l : Morph.Attachment}

/-- `c.morphs` is the segmented form in which the two vowels meet. -/
def morphs : Segmentation Segment :=
  c.before ++ (c.leftKind, c.leftBody ++ [c.v1]) :: (c.rightKind, c.v2 :: c.rightBody) :: c.after

/-- `c.toJuncture` is the juncture at which the two vowels meet in the form. -/
def toJuncture : Juncture where
  leftBody := c.before.form ++ c.leftBody
  v1 := c.v1
  v2 := c.v2
  rightBody := c.rightBody ++ c.after.form
  v1_isVowel := c.v1_isVowel
  v2_isVowel := c.v2_isVowel

/-- `c.v1Idx` is the position of the first vowel in the form. -/
abbrev v1Idx : ℕ := c.toJuncture.v1Idx

/-- `c.v2Idx` is the position of the second vowel in the form. -/
abbrev v2Idx : ℕ := c.toJuncture.v2Idx

/-- `c.Joined l` holds when the first morph and the morph before it are in one word at the
attachment `l`. -/
def Joined (l : Morph.Attachment) : Prop := ∃ b ∈ c.before.getLast?, b.1.JoinsAt l c.leftKind

instance : Decidable (c.Joined l) :=
  inferInstanceAs (Decidable (∃ b ∈ c.before.getLast?, b.1.JoinsAt l c.leftKind))

variable {c}

@[simp] theorem form_morphs : c.morphs.form = c.toJuncture.input := by
  simp [morphs, toJuncture, Juncture.input]

theorem start_morphs_length : c.morphs.start c.before.length = c.before.form.length :=
  Segmentation.start_append_length ..

theorem start_morphs_length_add_one : c.morphs.start (c.before.length + 1) = c.v2Idx := by
  simp [morphs, toJuncture, Juncture.v2Idx, Nat.add_assoc]

theorem start_morphs_length_add_two :
    c.morphs.start (c.before.length + 2) = c.v2Idx + (c.rightBody.length + 1) := by
  simp [morphs, toJuncture, Juncture.v2Idx, Nat.add_assoc]

/-- The first vowel lies in the first of the two morphs. -/
theorem inMorph_v1Idx : c.morphs.InMorph c.before.length c.v1Idx := by
  simp [Segmentation.InMorph, start_morphs_length, start_morphs_length_add_one, toJuncture,
    Juncture.v1Idx, Juncture.v2Idx]

/-- The second vowel lies in the second of the two morphs. -/
theorem inMorph_v2Idx : c.morphs.InMorph (c.before.length + 1) c.v2Idx := by
  simp [Segmentation.InMorph, start_morphs_length_add_one, start_morphs_length_add_two]

/-! ### The first vowel -/

@[simp] theorem inRoot_v1Idx : c.morphs.InRoot c.v1Idx ↔ c.leftKind = .root := by
  rw [inMorph_v1Idx.inRoot_iff]; simp [morphs]

/-- The first vowel begins its morph when it is the whole of it. -/
@[simp] theorem beginsMorph_v1Idx : c.morphs.BeginsMorph c.v1Idx ↔ c.leftBody = [] := by
  rw [inMorph_v1Idx.beginsMorph_iff, start_morphs_length]; simp [toJuncture, Juncture.v1Idx]

@[simp] theorem isSole_v1Idx : c.morphs.IsSole c.v1Idx ↔ c.leftBody = [] := by
  rw [inMorph_v1Idx.isSole_iff, start_morphs_length, start_morphs_length_add_one]
  simp [toJuncture, Juncture.v2Idx, Nat.add_assoc]

/-- The first vowel begins a word when it is the whole of its morph and that morph is not joined
to the morph before it. -/
@[simp] theorem beginsWordAt_v1Idx :
    c.morphs.BeginsWordAt l c.v1Idx ↔ c.leftBody = [] ∧ ¬ c.Joined l := by
  rw [inMorph_v1Idx.beginsWordAt_iff, start_morphs_length]
  simp [toJuncture, Juncture.v1Idx, morphs, Joined]

/-! ### The second vowel -/

@[simp] theorem inRoot_v2Idx : c.morphs.InRoot c.v2Idx ↔ c.rightKind = .root := by
  rw [inMorph_v2Idx.inRoot_iff]; simp [morphs]

@[simp] theorem beginsMorph_v2Idx : c.morphs.BeginsMorph c.v2Idx :=
  inMorph_v2Idx.beginsMorph_iff.2 start_morphs_length_add_one.symm

@[simp] theorem isSole_v2Idx : c.morphs.IsSole c.v2Idx ↔ c.rightBody = [] := by
  rw [inMorph_v2Idx.isSole_iff, start_morphs_length_add_one, start_morphs_length_add_two]
  simp

/-- The second vowel begins a word when its morph is not joined to the first. -/
@[simp] theorem beginsWordAt_v2Idx :
    c.morphs.BeginsWordAt l c.v2Idx ↔ ¬ c.leftKind.JoinsAt l c.rightKind := by
  rw [inMorph_v2Idx.beginsWordAt_iff, start_morphs_length_add_one]; simp [morphs]

end Context

end Phonology.Hiatus
