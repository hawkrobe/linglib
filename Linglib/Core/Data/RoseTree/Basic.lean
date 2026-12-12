/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.Nat

/-!
# Rose trees

A rose tree over `α` is a root carrying a value in `α` with an ordered list of child subtrees, the
n-ary counterpart of mathlib's `BinaryTree`. A leaf is `node a []`. The children are a `List`,
which keeps the type computable.

The type is nested through `List`, so its recursor takes one motive for trees and one for lists.
`RoseTree.rec'` is the induction principle with the single hypothesis `∀ c ∈ cs, motive c`, and
`RoseTree.fold` is the catamorphism from which `map`, the counts and the frontier are defined.

## Main definitions

* `RoseTree`, `RoseTree.value`, `RoseTree.children`, `RoseTree.leaf`: the type, its projections
  and its leaves.
* `RoseTree.rec'`, `RoseTree.fold`: induction and the catamorphism.
* `RoseTree.map`: relabelling.
* `RoseTree.numNodes`, `RoseTree.numLeaves`, `RoseTree.height`, `RoseTree.arity`: the counts.
* `RoseTree.subtrees`: the subtrees in preorder, one per node.
* `RoseTree.values`, `RoseTree.localTrees`, `RoseTree.leafList`: the node values in preorder, each
  node's value with the values of its children, and the frontier.
-/

@[expose] public section


/-- A rose tree has a root `value : α` and an ordered list of child subtrees. A leaf is
`node a []`. -/
inductive RoseTree (α : Type*) where
  | node (value : α) (children : List (RoseTree α))
  deriving Repr

compile_inductive% RoseTree

namespace RoseTree

variable {α : Type*} {β : Type*} {γ : Type*}

/-! ### Projections -/

/-- The value at the root. -/
def value : RoseTree α → α
  | .node a _ => a

/-- The ordered list of child subtrees at the root. -/
def children : RoseTree α → List (RoseTree α)
  | .node _ cs => cs

@[simp] theorem value_node (a : α) (cs : List (RoseTree α)) : (node a cs).value = a := rfl

@[simp] theorem children_node (a : α) (cs : List (RoseTree α)) :
    (node a cs).children = cs := rfl

/-- A leaf is a root with no children. -/
abbrev leaf (a : α) : RoseTree α := .node a []

/-! ### Decidable equality

`deriving DecidableEq` does not fire through the nested `List` occurrence (as of Lean v4.36.0), so
the instance is built by mutual recursion on the tree and its child list. -/

section DecidableEq
variable [DecidableEq α]

mutual

/-- Decidable equality on trees (mutual with the child-list case). -/
protected def decEq : (t s : RoseTree α) → Decidable (t = s)
  | node a cs, node b ds =>
    if hab : a = b then
      match RoseTree.decEqList cs ds with
      | isTrue h => isTrue (by rw [hab, h])
      | isFalse h => isFalse fun he ↦ by injection he with _ hcd; exact h hcd
    else
      isFalse fun he ↦ by injection he with hab' _; exact hab hab'

/-- Decidable equality on child lists (mutual with the tree case). -/
protected def decEqList : (ts ss : List (RoseTree α)) → Decidable (ts = ss)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
  | c :: cs, d :: ds =>
    match RoseTree.decEq c d with
    | isFalse h => isFalse fun he ↦ by injection he with hcd _; exact h hcd
    | isTrue h =>
      match RoseTree.decEqList cs ds with
      | isTrue h2 => isTrue (by rw [h, h2])
      | isFalse h2 => isFalse fun he ↦ by injection he with _ htl; exact h2 htl

end

instance instDecidableEq : DecidableEq (RoseTree α) := RoseTree.decEq

end DecidableEq

/-! ### The recursion principle -/

/-- Induction on a rose tree proves `motive t` for all `t` from `motive (node a cs)` given
`motive c` for every child `c ∈ cs`. -/
@[elab_as_elim, induction_eliminator]
def rec' {motive : RoseTree α → Sort*}
    (node : ∀ (a : α) (cs : List (RoseTree α)),
      (∀ c ∈ cs, motive c) → motive (RoseTree.node a cs)) :
    ∀ t, motive t
  | .node a cs => node a cs fun c _ ↦ rec' node c

/-! ### Catamorphism

The structural operations (`map`, `numNodes`, `height`, …) are folds, and their equations at a
node come from `fold_node`. -/

mutual
/-- The catamorphism replaces each `node a cs` by `f a (folded children)`. -/
def fold (f : α → List β → β) : RoseTree α → β
  | .node a cs => f a (foldList f cs)
/-- `foldList` folds across a list of children. -/
def foldList (f : α → List β → β) : List (RoseTree α) → List β
  | [] => []
  | c :: cs => fold f c :: foldList f cs
end

theorem foldList_eq (f : α → List β → β) (cs : List (RoseTree α)) :
    foldList f cs = cs.map (fold f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [show foldList f (c :: cs) = fold f c :: foldList f cs from rfl,
      ih, List.map_cons]

@[simp] theorem fold_node (f : α → List β → β) (a : α) (cs : List (RoseTree α)) :
    fold f (node a cs) = f a (cs.map (fold f)) := by
  rw [show fold f (node a cs) = f a (foldList f cs) from rfl, foldList_eq]

theorem fold_hom (h : β → γ) {f : α → List β → β} {g : α → List γ → γ}
    (hfg : ∀ a ps, h (f a ps) = g a (ps.map h)) (t : RoseTree α) :
    h (fold f t) = fold g t := by
  induction t with
  | node a cs ih =>
    rw [fold_node, fold_node, hfg, List.map_map]
    exact congrArg (g a) (List.map_congr_left fun c hc ↦ ih c hc)

/-- A relation that two algebras respect, taking children related in order to related results,
holds between the two folds of a tree. -/
theorem rel_fold (R : β → γ → Prop) {f : α → List β → β} {g : α → List γ → γ}
    (hfg : ∀ a xs ys, List.Forall₂ R xs ys → R (f a xs) (g a ys)) (t : RoseTree α) :
    R (fold f t) (fold g t) := by
  induction t with
  | node a cs ih =>
    rw [fold_node, fold_node]
    exact hfg a _ _ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 ih)))

/-- Folding with the constructor rebuilds the tree. -/
@[simp] theorem fold_node_eq_self (t : RoseTree α) : fold node t = t := by
  induction t with
  | node a cs ih => rw [fold_node, List.map_congr_left ih, List.map_id']

/-! ### Functoriality -/

/-- Relabel every node by `f`, preserving shape. -/
def map (f : α → β) : RoseTree α → RoseTree β :=
  fold fun a cs ↦ RoseTree.node (f a) cs

@[simp] theorem map_node (f : α → β) (a : α) (cs : List (RoseTree α)) :
    map f (node a cs) = node (f a) (cs.map (map f)) := by
  simp only [map, fold_node]

@[simp] theorem map_id (t : RoseTree α) : map id t = t := fold_node_eq_self t

theorem map_map (g : β → γ) (f : α → β) (t : RoseTree α) : map g (map f t) = map (g ∘ f) t :=
  fold_hom (map g) (fun a ps ↦ map_node g (f a) ps) t

/-- A fold of a relabelled tree is the fold by the algebra at the new labels. -/
theorem fold_map (f : α → β) (g : β → List γ → γ) (t : RoseTree α) :
    fold g (map f t) = fold (fun a ↦ g (f a)) t :=
  fold_hom (fold g) (fun a ps ↦ fold_node g (f a) ps) t

@[simp] theorem value_map (f : α → β) (t : RoseTree α) : (map f t).value = f t.value := by
  cases t; simp

theorem map_injective {f : α → β} (hf : Function.Injective f) : Function.Injective (map f) := by
  cases isEmpty_or_nonempty α with
  | inl h => exact fun t _ _ ↦ (h.false t.value).elim
  | inr _ =>
    obtain ⟨g, hg⟩ := hf.hasLeftInverse
    exact Function.LeftInverse.injective (g := map g) fun t ↦ by
      rw [map_map, hg.comp_eq_id, map_id]

/-! ### Counting -/

/-- The number of nodes. A leaf counts as `1`. -/
def numNodes : RoseTree α → ℕ :=
  fold fun _ ns ↦ ns.sum + 1

@[simp] theorem numNodes_node (a : α) (cs : List (RoseTree α)) :
    numNodes (node a cs) = (cs.map numNodes).sum + 1 := by
  simp only [numNodes, fold_node]

theorem numNodes_pos (t : RoseTree α) : 0 < numNodes t := by
  cases t with
  | node a cs => rw [numNodes_node]; omega

/-- The node values in preorder list the root first, then each child's values left to right. -/
def values : RoseTree α → List α :=
  fold fun a ls ↦ a :: ls.flatten

@[simp] theorem values_node (a : α) (cs : List (RoseTree α)) :
    values (node a cs) = a :: (cs.map values).flatten := by
  simp only [values, fold_node]

/-! ### Subtrees in preorder -/

mutual
/-- `subtrees t` lists the subtrees of `t` in preorder, `t` first, one per node. -/
def subtrees : RoseTree α → List (RoseTree α)
  | t@(node _ cs) => t :: subtreesList cs
/-- `subtreesList cs` lists the subtrees of the trees of `cs`. -/
def subtreesList : List (RoseTree α) → List (RoseTree α)
  | [] => []
  | c :: cs => subtrees c ++ subtreesList cs
end

theorem subtreesList_eq (cs : List (RoseTree α)) : subtreesList cs = cs.flatMap subtrees := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [subtreesList, ih, List.flatMap_cons]

@[simp] theorem subtrees_node (a : α) (cs : List (RoseTree α)) :
    (node a cs).subtrees = node a cs :: cs.flatMap subtrees := by
  rw [subtrees, subtreesList_eq]

@[simp] theorem head?_subtrees (t : RoseTree α) : t.subtrees.head? = some t := by
  cases t; simp

theorem subtrees_injective : Function.Injective (subtrees : RoseTree α → List (RoseTree α)) :=
  fun s t h ↦ by simpa using congrArg List.head? h

@[simp] theorem length_subtrees (t : RoseTree α) : t.subtrees.length = t.numNodes := by
  induction t with
  | node a cs ih =>
    rw [subtrees_node, List.length_cons, List.length_flatMap, numNodes_node,
      List.map_congr_left ih]

@[simp] theorem map_value_subtrees (t : RoseTree α) : t.subtrees.map value = t.values := by
  induction t with
  | node a cs ih =>
    rw [subtrees_node, List.map_cons, List.map_flatMap, values_node, value_node,
      List.flatMap_congr ih, List.flatMap_def]

theorem length_values (t : RoseTree α) : t.values.length = t.numNodes := by
  rw [← map_value_subtrees, List.length_map, length_subtrees]

/-- The local trees of a tree pair each node's value with the values of its children, one entry
per node in preorder. -/
def localTrees (t : RoseTree α) : List (α × List α) :=
  t.subtrees.map fun s ↦ (s.value, s.children.map value)

@[simp] theorem localTrees_node (a : α) (cs : List (RoseTree α)) :
    localTrees (node a cs) = (a, cs.map value) :: (cs.map localTrees).flatten := by
  rw [localTrees, subtrees_node, List.map_cons, List.map_flatMap, List.flatMap_def]
  rfl

theorem length_localTrees (t : RoseTree α) : t.localTrees.length = t.numNodes := by
  rw [localTrees, List.length_map, length_subtrees]

theorem map_fst_localTrees (t : RoseTree α) : t.localTrees.map Prod.fst = t.values := by
  rw [localTrees, List.map_map, ← map_value_subtrees]
  rfl

/-- Every node of a tree is its root or a child in exactly one local tree. -/
theorem sum_map_values {M : Type*} [AddCommMonoid M] (f : α → M) (t : RoseTree α) :
    (t.values.map f).sum = f t.value + (t.localTrees.map fun p ↦ (p.2.map f).sum).sum := by
  induction t with
  | node a cs ih =>
    simp only [values_node, localTrees_node, value_node, List.map_cons, List.sum_cons,
      List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
    rw [List.map_congr_left ih, List.sum_map_add]

/-- The ordered frontier lists the leaf values from left to right. -/
def leafList : RoseTree α → List α :=
  fold fun a ls ↦ match ls with
    | [] => [a]
    | ls => ls.flatten

@[simp] theorem leafList_leaf (a : α) : leafList (node a []) = [a] := by
  simp only [leafList, fold_node, List.map_nil]

theorem leafList_node_of_ne_nil (a : α) {cs : List (RoseTree α)} (h : cs ≠ []) :
    leafList (node a cs) = (cs.map leafList).flatten := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [leafList, fold_node, List.map_cons]

@[simp] theorem leafList_node_cons (a : α) (c : RoseTree α) (cs : List (RoseTree α)) :
    leafList (node a (c :: cs)) = ((c :: cs).map leafList).flatten :=
  leafList_node_of_ne_nil a (List.cons_ne_nil c cs)

/-- A partial map of the frontier of a branching node is read off the children. -/
theorem filterMap_leafList_node_of_ne_nil (f : α → Option β) (a : α) {cs : List (RoseTree α)}
    (h : cs ≠ []) :
    (leafList (node a cs)).filterMap f = (cs.map fun c ↦ c.leafList.filterMap f).flatten := by
  rw [leafList_node_of_ne_nil a h, List.filterMap_flatten, List.map_map]
  rfl

/-- A partial map undefined at the label of the root does not tell a leaf from a branching
node. -/
theorem filterMap_leafList_node_of_eq_none {f : α → Option β} {a : α} (ha : f a = none)
    (cs : List (RoseTree α)) :
    (leafList (node a cs)).filterMap f = (cs.map fun c ↦ c.leafList.filterMap f).flatten := by
  rcases eq_or_ne cs [] with rfl | h
  · simp [ha]
  · exact filterMap_leafList_node_of_ne_nil f a h

theorem leafList_ne_nil (t : RoseTree α) : t.leafList ≠ [] := by
  induction t with
  | node a cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [leafList_node_cons]
      exact List.flatten_ne_nil_iff.2 ⟨c.leafList, List.mem_map_of_mem (List.mem_cons_self ..),
        ih c (List.mem_cons_self ..)⟩

/-- The number of leaves is the length of the frontier. A single leaf counts as `1`. -/
def numLeaves (t : RoseTree α) : ℕ := t.leafList.length

theorem length_leafList (t : RoseTree α) : t.leafList.length = t.numLeaves := rfl

@[simp] theorem numLeaves_leaf (a : α) : numLeaves (leaf a) = 1 := by
  rw [numLeaves, leafList_leaf, List.length_singleton]

theorem numLeaves_pos (t : RoseTree α) : 0 < numLeaves t :=
  List.length_pos_iff.2 t.leafList_ne_nil

theorem numLeaves_node_of_ne_nil (a : α) {cs : List (RoseTree α)} (h : cs ≠ []) :
    numLeaves (node a cs) = (cs.map numLeaves).sum := by
  rw [numLeaves, leafList_node_of_ne_nil a h, List.length_flatten, List.map_map]
  rfl

@[simp] theorem numLeaves_node (a : α) (cs : List (RoseTree α)) :
    numLeaves (node a cs) = max 1 (cs.map numLeaves).sum := by
  rcases cs with _ | ⟨c, cs⟩
  · rfl
  · rw [numLeaves_node_of_ne_nil a (List.cons_ne_nil c cs), List.map_cons, List.sum_cons]
    have := numLeaves_pos c
    omega

/-! ### Height -/

/-- The height is the number of nodes on a longest path from the root to a leaf, so a leaf has
height `1`. This is the convention of `BinaryTree.height`, where `nil` has height `0`. -/
def height : RoseTree α → ℕ :=
  fold fun _ hs ↦ hs.foldr max 0 + 1

@[simp] theorem height_node (a : α) (cs : List (RoseTree α)) :
    height (node a cs) = (cs.map height).foldr max 0 + 1 := by
  simp only [height, fold_node]

theorem height_pos (t : RoseTree α) : 0 < t.height := by
  cases t with
  | node a cs => rw [height_node]; exact Nat.succ_pos _

theorem height_lt_of_mem {t c : RoseTree α} (h : c ∈ t.children) : c.height < t.height := by
  cases t with
  | node a cs =>
    rw [children_node] at h
    rw [height_node]
    exact Nat.lt_succ_of_le (List.le_max_of_le (l := cs.map height) (List.mem_map_of_mem h) le_rfl)

/-! ### Arity -/

/-- The arity of the root is its number of children. A leaf has arity `0`. -/
def arity (t : RoseTree α) : ℕ := t.children.length

@[simp] theorem arity_node (a : α) (cs : List (RoseTree α)) : arity (node a cs) = cs.length := rfl

@[simp] theorem arity_map (f : α → β) (t : RoseTree α) : (map f t).arity = t.arity := by
  cases t with
  | node a cs => simp [arity, map_node]

/-! ### `map` preserves the counts -/

@[simp] theorem map_leaf (f : α → β) (a : α) : map f (leaf a) = leaf (f a) := rfl

@[simp] theorem numNodes_map (f : α → β) (t : RoseTree α) : (map f t).numNodes = t.numNodes :=
  fold_hom numNodes (fun a ps ↦ numNodes_node (f a) ps) t

@[simp] theorem height_map (f : α → β) (t : RoseTree α) : (map f t).height = t.height :=
  fold_hom height (fun a ps ↦ height_node (f a) ps) t

@[simp] theorem children_map (f : α → β) (t : RoseTree α) :
    (map f t).children = t.children.map (map f) := by
  cases t; simp

theorem subtrees_map (f : α → β) (t : RoseTree α) :
    (map f t).subtrees = t.subtrees.map (map f) := by
  induction t with
  | node a cs ih =>
    rw [map_node, subtrees_node, subtrees_node, List.map_cons, ← map_node, List.flatMap_map,
      List.map_flatMap]
    exact congrArg _ (List.flatMap_congr fun c hc ↦ ih c hc)

@[simp] theorem localTrees_map (f : α → β) (t : RoseTree α) :
    (map f t).localTrees = t.localTrees.map fun p ↦ (f p.1, p.2.map f) := by
  simp [localTrees, subtrees_map, Function.comp_def]

@[simp] theorem leafList_map (f : α → β) (t : RoseTree α) :
    (map f t).leafList = t.leafList.map f := by
  induction t with
  | node a cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [map_node, List.map_cons, leafList_node_cons, List.map_flatten, List.map_map]
      exact congrArg List.flatten (congrArg₂ _ (ih c (List.mem_cons_self ..))
        (List.map_congr_left fun d hd ↦ ih d (List.mem_cons_of_mem _ hd)))

@[simp] theorem numLeaves_map (f : α → β) (t : RoseTree α) : (map f t).numLeaves = t.numLeaves := by
  rw [numLeaves, leafList_map, List.length_map, numLeaves]

/-! ### Instances -/

instance [Inhabited α] : Inhabited (RoseTree α) := ⟨leaf default⟩

end RoseTree

