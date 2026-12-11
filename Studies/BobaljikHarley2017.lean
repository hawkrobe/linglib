/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Morphology.DistributedMorphology.PhrasalLocality
public import Studies.Harley2014

/-!
# Bobaljik & Harley (2017): Suppletion is local

Bobaljik's locality condition lets a trigger condition the Vocabulary Item of a head when no
maximal projection is crossed going from the head to the trigger. Bobaljik and Harley refine it:
no phrasal projection at all may be crossed. This file states both on the tree with which the
chapter summarizes its proposal, a head Y with a complement and a specifier, under a head X with
a specifier of its own.

With Y in its base position the refined condition lets its complement condition it and nothing
else, and the original condition lets the specifier of Y's phrase condition it too, so the two
differ exactly on that specifier. When X lowers onto Y the domain of Y is unchanged and X joins
it. When Y raises to X the original condition makes the specifier of X local to Y and the refined
condition does not, which is the chapter's argument for the refinement.

In the Hiaki clause the two conditions agree: the root is conditioned from within its own phrase,
which holds the internal argument, the root's sister, and not the external argument.

## Implementation notes

* The chapter takes no stand on how a complex head is formed, and draws the operation as
  lowering. The file states the raising and the lowering structure separately. Under raising the
  refined domain of Y is the intermediate projection of X, which contains the specifier of Y's
  phrase.
* The summary tree is stated with X as Voice and Y as the root, the categories of its Hiaki
  instance, and with D terminals for the three phrasal triggers.
* The Hiaki clause is that of `Studies/Harley2014.lean`, whose insertion site reads the sisters
  of the root.

## TODO

The applicative rows of `Data/Examples/BobaljikHarley2017.json`, the diagnostic that the
suppletive intransitives are unaccusative, are not yet paired with a prediction.

## References

* [bobaljik-harley-2017]
* [bobaljik-2012]
* [harley-2014]
-/

@[expose] public section

namespace BobaljikHarley2017

open PhraseStructure PhraseStructure.Tree DistributedMorphology

/-! ### The summary tree -/

/-- A phrasal trigger, a DP. -/
def dp : Tree Cat Unit := .terminal (.head .D) ()

/-- (20): `[XP ZP [X' X [YP WP [Y' Y SP]]]]`, with ZP at `[0]`, X at `[1, 0]`, WP at `[1, 1, 0]`,
Y at `[1, 1, 1, 0]` and SP at `[1, 1, 1, 1]`. -/
def tree : Tree Cat Unit :=
  .node (.head .Voice) [dp, .node (.head .Voice)
    [.terminal (.head .Voice) (), .node .root [dp, .node .root [.terminal .root (), dp]]]]

/-- (20) with X lowered onto Y, which stays at `[1, 1, 1, 0, 0]` with X beside it. -/
def lowered : Tree Cat Unit :=
  .node (.head .Voice) [dp, .node (.head .Voice)
    [.trace 0 (.head .Voice), .node .root [dp, .node .root
      [.adjoin .root [.terminal .root (), .terminal (.head .Voice) ()], dp]]]]

/-- (20) with Y raised to X, where it stands at `[1, 0, 0]`. -/
def raised : Tree Cat Unit :=
  .node (.head .Voice) [dp, .node (.head .Voice)
    [.adjoin (.head .Voice) [.terminal .root (), .terminal (.head .Voice) ()],
      .node .root [dp, .node .root [.trace 0 .root, dp]]]]

variable {β : GornAddress}

/-- (1′) on (20): the triggers that may condition Y are those within Y′, so SP and neither WP,
X nor ZP. -/
theorem mayCondition'_tree_iff : MayCondition' tree ⟨[1, 1, 1, 0]⟩ β ↔ ⟨[1, 1, 1]⟩ ≤ β :=
  mayCondition'_iff_le (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- (1) on (20): the triggers that may condition Y are those within YP, so SP and WP. -/
theorem mayCondition_tree_iff : MayCondition tree ⟨[1, 1, 1, 0]⟩ β ↔ ⟨[1, 1]⟩ ≤ β :=
  mayCondition_iff_le (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

-- (19): the two formulations differ on the specifier of the head's own phrase
theorem mayCondition_wp : MayCondition tree ⟨[1, 1, 1, 0]⟩ ⟨[1, 1, 0]⟩ ∧
    ¬ MayCondition' tree ⟨[1, 1, 1, 0]⟩ ⟨[1, 1, 0]⟩ := by
  rw [mayCondition_tree_iff, mayCondition'_tree_iff]; decide

-- lowering leaves the domain of Y as it was, and X is now within it
theorem mayCondition'_lowered_iff :
    MayCondition' lowered ⟨[1, 1, 1, 0, 0]⟩ β ↔ ⟨[1, 1, 1]⟩ ≤ β :=
  mayCondition'_iff_le (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

-- under (1′) the raised Y is conditioned from within X′
theorem mayCondition'_raised_iff : MayCondition' raised ⟨[1, 0, 0]⟩ β ↔ ⟨[1]⟩ ≤ β :=
  mayCondition'_iff_le (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

-- under (1) everything in XP may condition the raised Y
theorem mayCondition_raised : MayCondition raised ⟨[1, 0, 0]⟩ β :=
  (mayCondition_iff_le (m := ⊥) bot_le (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)).2 bot_le

/-- Head movement would make the specifier of the landing phrase local under (1); under (1′) it
stays outside the domain of the raised head. -/
theorem mayCondition_zp_raised : MayCondition raised ⟨[1, 0, 0]⟩ ⟨[0]⟩ ∧
    ¬ MayCondition' raised ⟨[1, 0, 0]⟩ ⟨[0]⟩ :=
  ⟨mayCondition_raised, fun h ↦ absurd (mayCondition'_raised_iff.1 h) (by decide)⟩

/-! ### The Hiaki clause -/

section Hiaki

open Harley2014 Clause

variable (c : Arguments Number) (r : Root)

-- (13), (14): under (1′) the root is conditioned from within √P
theorem mayCondition'_clause_iff : MayCondition' (clause c r) rootPos β ↔ ⟨[0, 0]⟩ ≤ β := by
  rcases hi : c .internal with _ | n <;> rcases he : c .external with _ | m <;>
    simp only [clause, hi, he] <;>
    exact mayCondition'_iff_le (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl)

-- and under (1) as well
theorem mayCondition_clause_iff : MayCondition (clause c r) rootPos β ↔ ⟨[0, 0]⟩ ≤ β := by
  rcases hi : c .internal with _ | n <;> rcases he : c .external with _ | m <;>
    simp only [clause, hi, he] <;>
    exact mayCondition_iff_le (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem isHeadAt_rootPos : IsHeadAt (clause c r) rootPos := by
  rcases hi : c .internal with _ | n <;> rcases he : c .external with _ | m <;>
    simp only [clause, hi, he] <;> exact of_decide_eq_true rfl

/-- The sisters of the root, which its insertion site reads, may condition it under the refined
condition, and the specifier of Voice may not even under the original one. -/
theorem mayCondition'_sister_and_not_mayCondition_specifier :
    (∀ β ∈ sistersAt (clause c r) rootPos, MayCondition' (clause c r) rootPos β) ∧
      ¬ MayCondition (clause c r) rootPos ⟨[1]⟩ :=
  ⟨fun _ ↦ mayCondition'_of_mem_sistersAt (isHeadAt_rootPos c r),
    fun h ↦ absurd ((mayCondition_clause_iff c r).1 h) (by decide)⟩

end Hiaki

end BobaljikHarley2017
