/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.GroupTheory.FreeGroup.Center`, after `IsFreeGroup.commute_trans`.
-/
module

public import Mathlib.GroupTheory.FreeGroup.Center

/-!
# The free monoid in the free group

The free monoid on `α` embeds in the free group on `α` by the monoid homomorphism sending each
letter to the corresponding generator. The image of a word is represented by the same word with
every letter uninverted, which is reduced, so the embedding is injective. Commutation in a free group is transitive through any element other than `1`, and
through the embedding so is commutation in a free monoid: two words that commute with a third
nonempty word commute with each other.

## Main definitions

* `FreeMonoid.toFreeGroup`: the embedding of the free monoid into the free group.

## Main results

* `FreeMonoid.toFreeGroup_injective`: the embedding is injective.
* `FreeMonoid.commute_trans`: commutation in a free monoid is transitive through an element
  other than `1`.
-/

@[expose] public section

namespace FreeMonoid

variable {α : Type*}

/-- The embedding of the free monoid into the free group on the same letters. -/
def toFreeGroup : FreeMonoid α →* FreeGroup α := lift FreeGroup.of

@[simp] theorem toFreeGroup_of (x : α) : toFreeGroup (of x) = FreeGroup.of x := rfl

theorem toFreeGroup_eq_mk (w : FreeMonoid α) :
    toFreeGroup w = FreeGroup.mk (w.toList.map (·, true)) := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul x w ih => rw [map_mul, ih, toFreeGroup_of, FreeGroup.of, FreeGroup.mul_mk]; rfl

theorem toWord_toFreeGroup [DecidableEq α] (w : FreeMonoid α) :
    (toFreeGroup w).toWord = w.toList.map (·, true) := by
  rw [toFreeGroup_eq_mk, FreeGroup.toWord_mk]
  refine FreeGroup.IsReduced.reduce_eq ?_
  simpa [FreeGroup.IsReduced, List.isChain_map] using
    (List.pairwise_of_forall fun _ _ ↦ trivial).isChain

theorem toFreeGroup_injective : Function.Injective (@toFreeGroup α) := by
  classical
  intro v w h
  have := congrArg FreeGroup.toWord h
  rw [toWord_toFreeGroup, toWord_toFreeGroup] at this
  exact toListEquiv.injective ((List.map_injective_iff.2 fun _ _ h ↦ by simpa using h) this)

/-- In a free monoid, commutation is transitive through an element other than `1`. -/
theorem commute_trans {a b c : FreeMonoid α} (h₁ : Commute a b) (h₂ : Commute b c) (hb : b ≠ 1) :
    Commute a c := by
  have hb' : toFreeGroup b ≠ 1 := fun h ↦ hb (toFreeGroup_injective (h.trans (map_one _).symm))
  exact toFreeGroup_injective <| by
    simpa only [map_mul] using (IsFreeGroup.commute_trans (h₁.map _) (h₂.map _) hb').eq

end FreeMonoid
