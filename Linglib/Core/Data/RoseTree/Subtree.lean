/-
Copyright (c) 2026 The Linglib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linglib contributors
-/
module

public import Linglib.Core.Data.RoseTree.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Relation

/-!
# Subtrees of a rose tree

A tree `s` is a subtree of `t` when it is rooted at a node of `t`, that is, when it is reached
from `t` by descending through children. We define the relation as the reflexive transitive
closure of "is a child of" and show that the preorder list `t.subtrees` enumerates it.

Listing the subtrees carries the subtree relation to the infix relation on lists: `s` is a
subtree of `t` exactly when `s.subtrees` is a contiguous block of `t.subtrees`. The relation is
therefore a partial order, and the node count, the node values and the frontier of a subtree are
bounded by, or are blocks of, those of the tree. The subtrees are also the trees found at the
addresses of the tree, as `RoseTree/Get.lean` shows.

## Main definitions

* `RoseTree.IsSubtree`: the subtree relation.

## Main results

* `RoseTree.mem_subtrees`: the listed subtrees are exactly the subtrees.
* `RoseTree.isSubtree_iff_subtrees_isInfix`: `s` is a subtree of `t` if and only if `s.subtrees`
  is an infix of `t.subtrees`.
* `RoseTree.isSubtree_map_iff`: the subtrees of a relabelled tree are the relabelled subtrees.
* `RoseTree.IsSubtree.values_isInfix`, `RoseTree.IsSubtree.leafList_isInfix`: the node values and
  the frontier of a subtree are infixes of those of the tree.

## Implementation notes

The relation is not registered as `≤`, as the prefix, suffix and infix relations on lists are
not. A child is in general not covered by its parent in this order, since equal trees occur at
several nodes: in `node a [s, node b [s]]` the tree `node b [s]` lies strictly between the child
`s` and the root. Orders on the nodes of one tree are stated on its addresses.
-/

@[expose] public section

namespace RoseTree

variable {α β : Type*} {r s t c : RoseTree α}

/-- `IsSubtree s t` holds when `s` is the subtree of `t` rooted at one of its nodes, reached from
`t` by descending through children. -/
def IsSubtree (s t : RoseTree α) : Prop := Relation.ReflTransGen (fun c u ↦ c ∈ u.children) s t

@[refl]
theorem IsSubtree.refl (t : RoseTree α) : IsSubtree t t := Relation.ReflTransGen.refl

theorem IsSubtree.trans (h₁ : IsSubtree r s) (h₂ : IsSubtree s t) : IsSubtree r t :=
  Relation.ReflTransGen.trans h₁ h₂

theorem IsSubtree.of_mem_children (h : c ∈ t.children) : IsSubtree c t :=
  Relation.ReflTransGen.single h

theorem isSubtree_node_iff {a : α} {cs : List (RoseTree α)} :
    IsSubtree s (node a cs) ↔ s = node a cs ∨ ∃ c ∈ cs, IsSubtree s c := by
  rw [IsSubtree, Relation.ReflTransGen.cases_tail_iff]
  simp only [children_node, eq_comm (a := node a cs)]
  exact or_congr_right ⟨fun ⟨c, h, hc⟩ ↦ ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ ↦ ⟨c, h, hc⟩⟩

@[simp] theorem isSubtree_leaf_iff {a : α} : IsSubtree s (leaf a) ↔ s = leaf a := by
  simp [isSubtree_node_iff]

/-! ### The list of subtrees -/

/-- The listed subtrees are exactly the subtrees. -/
@[simp] theorem mem_subtrees : s ∈ t.subtrees ↔ IsSubtree s t := by
  induction t with
  | node a cs ih =>
    rw [subtrees_node, List.mem_cons, List.mem_flatMap, isSubtree_node_iff]
    exact or_congr_right (exists_congr fun c ↦ and_congr_right fun hc ↦ ih c hc)

theorem self_mem_subtrees (t : RoseTree α) : t ∈ t.subtrees := mem_subtrees.mpr (.refl t)

instance [DecidableEq α] (s t : RoseTree α) : Decidable (IsSubtree s t) :=
  decidable_of_iff _ mem_subtrees

/-- The subtrees of a subtree are a contiguous block of the subtrees of the tree. -/
theorem IsSubtree.subtrees_isInfix (h : IsSubtree s t) : s.subtrees <:+: t.subtrees := by
  induction h with
  | refl => exact List.infix_rfl
  | @tail u t _ hc ih =>
    obtain ⟨a, cs⟩ := t
    rw [subtrees_node]
    exact ih.trans (List.infix_cons (List.infix_flatMap_of_mem hc subtrees))

/-- A tree is a subtree of another if and only if its subtrees are a contiguous block of the
other's. -/
theorem isSubtree_iff_subtrees_isInfix : IsSubtree s t ↔ s.subtrees <:+: t.subtrees :=
  ⟨IsSubtree.subtrees_isInfix, fun h ↦ mem_subtrees.1 (h.subset s.self_mem_subtrees)⟩

/-! ### Relabelling -/

/-- The subtrees of a relabelled tree are the relabelled subtrees. -/
theorem isSubtree_map_iff {f : α → β} {s : RoseTree β} :
    IsSubtree s (t.map f) ↔ ∃ s', IsSubtree s' t ∧ s'.map f = s := by
  simp [← mem_subtrees, subtrees_map]

/-- Relabelling preserves the subtree relation. -/
theorem IsSubtree.map (f : α → β) (h : IsSubtree s t) : IsSubtree (s.map f) (t.map f) :=
  isSubtree_map_iff.2 ⟨s, h, rfl⟩

/-! ### Size, height and the order -/

theorem IsSubtree.numNodes_le (h : IsSubtree s t) : s.numNodes ≤ t.numNodes := by
  simpa using h.subtrees_isInfix.length_le

theorem IsSubtree.height_le (h : IsSubtree s t) : s.height ≤ t.height := by
  induction h with
  | refl => exact le_rfl
  | tail _ hc ih => exact ih.trans (height_lt_of_mem hc).le

theorem IsSubtree.eq_of_numNodes_le (h : IsSubtree s t) (hn : t.numNodes ≤ s.numNodes) : s = t := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, hsc, hc⟩
  · rfl
  · exact absurd ((IsSubtree.numNodes_le hsc).trans_lt (numNodes_lt_of_mem hc)) (not_lt.2 hn)

theorem IsSubtree.antisymm (h₁ : IsSubtree s t) (h₂ : IsSubtree t s) : s = t :=
  h₁.eq_of_numNodes_le h₂.numNodes_le

instance : IsPartialOrder (RoseTree α) IsSubtree where
  refl := .refl
  trans _ _ _ := .trans
  antisymm _ _ := IsSubtree.antisymm

/-! ### Values and the frontier -/

/-- The node values of a subtree are a contiguous block of the node values of the tree. -/
theorem IsSubtree.values_isInfix (h : IsSubtree s t) : s.values <:+: t.values := by
  simpa using h.subtrees_isInfix.map value

/-- The frontier lists the values of the subtrees that are leaves. -/
theorem leafList_eq_map_filter_subtrees (t : RoseTree α) :
    t.leafList = (t.subtrees.filter (·.children.isEmpty)).map value := by
  induction t with
  | node a cs ih =>
    rcases cs with _ | ⟨c, cs⟩
    · simp
    · rw [leafList_node_cons, subtrees_node, List.filter_cons_of_neg (by simp),
        List.filter_flatMap, List.map_flatMap, List.flatMap_def]
      exact congrArg _ (List.map_congr_left ih)

/-- The frontier of a subtree is a contiguous block of the frontier of the tree. -/
theorem IsSubtree.leafList_isInfix (h : IsSubtree s t) : s.leafList <:+: t.leafList := by
  simpa only [leafList_eq_map_filter_subtrees] using (h.subtrees_isInfix.filter _).map value

theorem IsSubtree.numLeaves_le (h : IsSubtree s t) : s.numLeaves ≤ t.numLeaves :=
  h.leafList_isInfix.length_le

end RoseTree
