/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.Multiset.ZeroCons
public import Linglib.Core.Data.RoseTree.Get
public import Linglib.Syntax.Minimalist.SyntacticObject.Basic

/-!
# The trees of planar syntactic objects

A planar syntactic object on the leaves `α` has an ordered tree over `Option α`: a leaf carries its
item and a Merge carries nothing. A planar object is determined by its tree, and the subtree at an
address is the tree of the planar object there, so dominance, precedence and command on the
positions of `p.toRoseTree` are those of the tree.

## Main definitions

* `Minimalist.PlanarSyntacticObject.toRoseTree`: the ordered tree of a planar object.
* `Minimalist.PlanarSyntacticObject.daughters`: the two daughters of a Merge, in order.
* `Minimalist.PlanarSyntacticObject.subAt?`: the planar object at an address.

## Implementation notes

* There is no map back from trees: a function on the trees of objects is written on the objects,
  by recursion on the free magma.
* A syntactic object has no tree of its own. Its terms and their containment are defined on the
  free commutative magma, and positions belong to a planar object.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

open RoseTree

variable {α : Type}

namespace PlanarSyntacticObject

/-- The ordered tree of a planar object: a leaf carries its item, a Merge carries nothing. -/
def toRoseTree : PlanarSyntacticObject α → RoseTree (Option α)
  | .of a => .node (some a) []
  | .mul l r => .node none [toRoseTree l, toRoseTree r]

@[simp] theorem toRoseTree_of (a : α) :
    toRoseTree (FreeMagma.of a : PlanarSyntacticObject α) = .node (some a) [] := rfl

@[simp] theorem toRoseTree_mul (l r : PlanarSyntacticObject α) :
    (l * r).toRoseTree = .node none [l.toRoseTree, r.toRoseTree] := rfl

theorem toRoseTree_injective :
    Function.Injective (toRoseTree : PlanarSyntacticObject α → _) := by
  intro p
  induction p using FreeMagma.recOnMul with
  | ih1 x =>
    intro q h
    cases q with
    | of y => exact congrArg FreeMagma.of (by simpa [toRoseTree] using h)
    | mul l r => simp [toRoseTree] at h
  | ih2 l r hl hr =>
    intro q h
    cases q with
    | of y => simp [toRoseTree] at h
    | mul l' r' =>
      obtain ⟨h₁, h₂⟩ : toRoseTree l = toRoseTree l' ∧ toRoseTree r = toRoseTree r' := by
        simpa [toRoseTree] using h
      rw [hl h₁, hr h₂]; rfl

/-- The daughters of a planar object: none of a leaf, two of a Merge. -/
def daughters : PlanarSyntacticObject α → List (PlanarSyntacticObject α)
  | .of _ => []
  | .mul l r => [l, r]

@[simp] theorem daughters_of (a : α) :
    daughters (FreeMagma.of a : PlanarSyntacticObject α) = [] := rfl

@[simp] theorem daughters_mul (l r : PlanarSyntacticObject α) : (l * r).daughters = [l, r] := rfl

/-- The daughters of the tree are the trees of the daughters. -/
theorem children_toRoseTree (p : PlanarSyntacticObject α) :
    p.toRoseTree.children = p.daughters.map toRoseTree := by
  cases p <;> rfl

/-- A vertex of the tree of a planar object has no daughters or two. -/
theorem length_children_toRoseTree (p : PlanarSyntacticObject α) :
    p.toRoseTree.children.length = 0 ∨ p.toRoseTree.children.length = 2 := by
  cases p
  · exact .inl rfl
  · exact .inr rfl

/-- The planar object at an address of a planar object. -/
def subAt? (p : PlanarSyntacticObject α) (q : GornAddress) : Option (PlanarSyntacticObject α) :=
  go p q.toList
where
  /-- The planar object reached by following a list of daughter indices. -/
  go : PlanarSyntacticObject α → List ℕ → Option (PlanarSyntacticObject α)
  | p, [] => some p
  | .mul l _, 0 :: q => go l q
  | .mul _ r, 1 :: q => go r q
  | _, _ => none

/-- The subtree at an address is the tree of the planar object there. -/
theorem getElem?_toRoseTree (p : PlanarSyntacticObject α) (q : GornAddress) :
    p.toRoseTree[q]? = (p.subAt? q).map toRoseTree := by
  obtain ⟨q⟩ := q
  induction p generalizing q with
  | of a => rcases q with _ | ⟨_ | _ | n, q⟩ <;> rfl
  | mul l r ihl ihr =>
    rcases q with _ | ⟨_ | _ | n, q⟩
    · rfl
    · exact (ihl q).trans rfl
    · exact (ihr q).trans rfl
    · rfl

end PlanarSyntacticObject

end Minimalist
