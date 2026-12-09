/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Autosegmental.Basic

/-!
# Adding and erasing an association line

Spreading an autosegment adds an association line, and delinking erases one. Both edits keep the
words of a representation and change one line, read in both orientations; a line out of range,
or one within a tier, is not added.

## Main definitions

* `AR.addLine X i j p q`: `X` with a line from position `p` of tier `i` to position `q` of
  tier `j`.
* `AR.eraseLine X i j p q`: `X` without that line.

## Implementation notes

Each edit is the representation generated from the words by a relation on positions, the lines
of the original with one line added or taken away. Symmetry and range then come from the general
construction instead of a case split on the pair of tiers each edit touches.
-/

@[expose] public section

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*} [DecidableEq ι] (X : AR τ) (i j : ι) (p q : ℕ)

/-- The representation with one more line, from position `p` of tier `i` to position `q` of tier
`j`; a line out of range or within a tier is not added. -/
def addLine : AR τ :=
  fromRel X.word fun i' j' p' q' ↦ X.Link i' j' p' q' ∨ i' = i ∧ j' = j ∧ p' = p ∧ q' = q

/-- The representation without the line from position `p` of tier `i` to position `q` of tier
`j`. -/
def eraseLine : AR τ :=
  fromRel X.word fun i' j' p' q' ↦ X.Link i' j' p' q' ∧ ¬ (i' = i ∧ j' = j ∧ p' = p ∧ q' = q) ∧
    ¬ (i' = j ∧ j' = i ∧ p' = q ∧ q' = p)

@[simp] theorem word_addLine : (X.addLine i j p q).word = X.word := rfl

@[simp] theorem word_eraseLine : (X.eraseLine i j p q).word = X.word := rfl

variable {X i j p q} {i' j' : ι} {p' q' : ℕ}

theorem link_addLine : (X.addLine i j p q).Link i' j' p' q' ↔ X.Link i' j' p' q' ∨
    i ≠ j ∧ p < (X.word i).length ∧ q < (X.word j).length ∧
      (i' = i ∧ j' = j ∧ p' = p ∧ q' = q ∨ i' = j ∧ j' = i ∧ p' = q ∧ q' = p) := by
  simp only [addLine, link_fromRel]
  grind [Link.ne, Link.lt_left, Link.lt_right, Link.symm]

theorem link_eraseLine : (X.eraseLine i j p q).Link i' j' p' q' ↔ X.Link i' j' p' q' ∧
    ¬ (i' = i ∧ j' = j ∧ p' = p ∧ q' = q) ∧ ¬ (i' = j ∧ j' = i ∧ p' = q ∧ q' = p) := by
  simp only [eraseLine, link_fromRel]
  grind [Link.ne, Link.lt_left, Link.lt_right, Link.symm]

end Autosegmental.AR
