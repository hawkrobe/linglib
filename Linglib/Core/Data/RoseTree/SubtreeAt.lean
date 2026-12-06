/-
Copyright (c) 2026 The Linglib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linglib contributors
-/
module

public import Linglib.Core.Data.RoseTree.Get
public import Linglib.Core.Data.RoseTree.Subtree

/-!
# Subtrees at the addresses of a rose tree

The subtree relation of `RoseTree/Subtree.lean` and navigation by Gorn address of
`RoseTree/Get.lean` describe the same trees: `s` is a subtree of `t` exactly when `s` is the tree
found at some address inside `t`.

## Main results

* `RoseTree.isSubtree_iff_exists_getElem?`: the subtrees of a tree are the trees at its
  positions.
-/

@[expose] public section

namespace RoseTree

variable {α : Type*}

/-- The subtrees of `t` are exactly the trees found at addresses inside `t`. -/
theorem isSubtree_iff_exists_getElem? {s t : RoseTree α} :
    IsSubtree s t ↔ ∃ p : GornAddress, t[p]? = some s := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨1, rfl⟩
    | head hc _ ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
      exact ⟨p * .of i, by simp [getElem?_mul, hp, hi]⟩
  · rintro ⟨p, hp⟩
    induction p generalizing t with
    | one => cases hp; exact .refl _
    | of_mul i p ih =>
      obtain ⟨c, hc, hp⟩ := getElem?_of_mul_eq_some_iff.1 hp
      exact (ih hp).tail (List.mem_of_getElem? hc)

theorem IsSubtree.of_getElem? {t s : RoseTree α} {p : GornAddress} (h : t[p]? = some s) :
    IsSubtree s t :=
  isSubtree_iff_exists_getElem?.2 ⟨p, h⟩

end RoseTree
