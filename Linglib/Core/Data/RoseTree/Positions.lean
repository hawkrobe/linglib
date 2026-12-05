module

public import Linglib.Core.Data.RoseTree.ReplaceAt
public import Linglib.Core.Data.RoseTree.SubtreeAt
public import Mathlib.Data.List.Nodup
public import Mathlib.Order.Minimal

/-!
# Positions of a rose tree

`RoseTree.vertices` lists the positions of a tree in preorder, which is lexicographic order,
and `RoseTree.positionedLeaves` lists the leaf addresses in the order of the frontier, which is
precedence. The positions of a rose tree `t` form `RoseTree.Positions t`, a subtype of
`GornAddress`. Since
`validPaths t` is prefix-closed, the positions inherit the order structure of `GornAddress`: the
root
is the least position, the parent of a position and the meet of two positions are again positions,
and strict dominance is well founded, so `Positions t` is a rooted tree in the sense of
`Mathlib/Order/SuccPred/Tree.lean`. Covering in `Positions t` is covering in `GornAddress`
(`Positions.covBy_iff`), so the daughters of a position are its valid daughters, and the subtree
at a position (`Positions.subtree`) has the subtrees at its covers as daughters
(`Positions.mem_children_subtree`) and the subtrees at the positions below it as subtrees
(`Positions.isSubtree_subtree`). A tree has finitely many positions, and the maximal ones are the
leaves (`Positions.isMax_iff`).

The positions whose subtree satisfies a predicate form `RoseTree.positionsWhere P t`, decidable
when the predicate is, which picks out the positions of a label, of a branching node, or of any
other condition on a node and what it dominates. Replacing the subtree at a position leaves the
positions outside it where they were, for a predicate that does not look below the root
(`mem_positionsWhere_replaceAt`). The topmost and bottommost of the positions are their `Minimal`
and `Maximal` members, the root being least, and both are decidable: the positions above one are
its prefixes, and those below it in the tree are among `vertices`.

## Main declarations

* `RoseTree.positionedSubtrees`: the subtrees with their addresses in preorder.
* `RoseTree.vertices`: the addresses in preorder.
* `RoseTree.Positions`: the positions of a tree, a rooted tree under the prefix order.
* `RoseTree.Positions.subtree`: the subtree at a position.
* `RoseTree.positionsWhere`: the positions whose subtree satisfies a predicate.
-/

@[expose] public section

namespace RoseTree


variable {α : Type*}

/-! ### Enumerating the addresses -/

/-- The address with its first index raised by one: the address a node of a forest has once a
tree is added in front of the forest. -/
def _root_.GornAddress.succHead (p : GornAddress) : GornAddress :=
  ⟨p.toList.modifyHead (· + 1)⟩

@[simp] theorem _root_.GornAddress.succHead_of_mul (i : ℕ) (p : GornAddress) :
    (GornAddress.of i * p).succHead = .of (i + 1) * p := rfl

mutual
/-- `positionedSubtrees t` lists the subtrees of `t` with their addresses in preorder, the root
first. -/
def positionedSubtrees : RoseTree α → List (GornAddress × RoseTree α)
  | t@(node _ cs) => (1, t) :: positionedSubtreesList cs
/-- `positionedSubtreesList cs` lists the subtrees of the trees of the forest `cs`, each address
starting with the index of its tree. -/
def positionedSubtreesList : List (RoseTree α) → List (GornAddress × RoseTree α)
  | [] => []
  | c :: cs => (positionedSubtrees c).map (Prod.map (.of 0 * ·) id) ++
      (positionedSubtreesList cs).map (Prod.map GornAddress.succHead id)
end

@[simp] theorem positionedSubtrees_node (a : α) (cs : List (RoseTree α)) :
    positionedSubtrees (node a cs) = (1, node a cs) :: positionedSubtreesList cs := by
  rw [positionedSubtrees]

@[simp] theorem positionedSubtreesList_nil :
    positionedSubtreesList ([] : List (RoseTree α)) = [] := by
  rw [positionedSubtreesList]

@[simp] theorem positionedSubtreesList_cons (c : RoseTree α) (cs : List (RoseTree α)) :
    positionedSubtreesList (c :: cs) = (positionedSubtrees c).map (Prod.map (.of 0 * ·) id) ++
      (positionedSubtreesList cs).map (Prod.map GornAddress.succHead id) := by
  rw [positionedSubtreesList]

/-- `vertices t` lists the positions of `t` in preorder, the root first. -/
def vertices (t : RoseTree α) : List GornAddress := t.positionedSubtrees.map Prod.fst

/-- `verticesList cs` lists the positions of the trees of the forest `cs`, each starting with
the index of its tree. -/
def verticesList (cs : List (RoseTree α)) : List GornAddress :=
  (positionedSubtreesList cs).map Prod.fst

@[simp] theorem vertices_node (a : α) (cs : List (RoseTree α)) :
    vertices (node a cs) = 1 :: verticesList cs := by
  rw [vertices, positionedSubtrees_node, List.map_cons, verticesList]

@[simp] theorem verticesList_nil : verticesList ([] : List (RoseTree α)) = [] := by
  rw [verticesList, positionedSubtreesList_nil, List.map_nil]

@[simp] theorem verticesList_cons (c : RoseTree α) (cs : List (RoseTree α)) :
    verticesList (c :: cs) =
      (vertices c).map (.of 0 * ·) ++ (verticesList cs).map GornAddress.succHead := by
  simp only [verticesList, vertices, positionedSubtreesList_cons, List.map_append, List.map_map]
  rfl

theorem mem_positionedSubtreesList {cs : List (RoseTree α)} {p : GornAddress} {s : RoseTree α} :
    (p, s) ∈ positionedSubtreesList cs ↔
      ∃ j q c, p = .of j * q ∧ cs[j]? = some c ∧ (q, s) ∈ positionedSubtrees c := by
  induction cs generalizing p with
  | nil => simp
  | cons c cs ih =>
    simp only [positionedSubtreesList_cons, List.mem_append, List.mem_map, Prod.exists,
      Prod.map_apply, id_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨q, _, hq, rfl, rfl⟩ | ⟨p', _, hp', rfl, rfl⟩)
      · exact ⟨0, q, c, rfl, rfl, hq⟩
      · obtain ⟨j, q, d, rfl, hd, hq⟩ := ih.mp hp'
        exact ⟨j + 1, q, d, rfl, hd, hq⟩
    · rintro ⟨_ | j, q, d, rfl, hd, hq⟩
      · exact .inl ⟨q, s, Option.some.inj hd ▸ hq, rfl, rfl⟩
      · exact .inr ⟨.of j * q, s, ih.mpr ⟨j, q, d, rfl, hd, hq⟩, rfl, rfl⟩

/-- The listed pairs are exactly the subtrees with their addresses. -/
theorem mem_positionedSubtrees {t s : RoseTree α} {p : GornAddress} :
    (p, s) ∈ t.positionedSubtrees ↔ t[p]? = some s := by
  induction t generalizing p with
  | node a cs ih =>
    obtain rfl | ⟨j, q, rfl⟩ := p.eq_one_or_exists_of_mul
    · simp [mem_positionedSubtreesList, eq_comm]
    · simp only [positionedSubtrees_node, List.mem_cons, Prod.mk.injEq,
        GornAddress.of_mul_ne_one, false_and, false_or, mem_positionedSubtreesList,
        GornAddress.of_mul_inj, getElem?_of_mul, children_node, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨_, _, c, ⟨rfl, rfl⟩, hc, hq⟩
        exact ⟨c, hc, (ih c (List.mem_of_getElem? hc)).mp hq⟩
      · rintro ⟨c, hc, h⟩
        exact ⟨j, q, c, ⟨rfl, rfl⟩, hc, (ih c (List.mem_of_getElem? hc)).mpr h⟩

mutual
/-- Forgetting the addresses leaves the subtrees. -/
theorem map_snd_positionedSubtrees :
    ∀ t : RoseTree α, t.positionedSubtrees.map Prod.snd = t.subtrees
  | node a cs => by
    rw [positionedSubtrees_node, List.map_cons, map_snd_positionedSubtreesList cs, subtrees_node]
theorem map_snd_positionedSubtreesList : ∀ cs : List (RoseTree α),
    (positionedSubtreesList cs).map Prod.snd = cs.flatMap subtrees
  | [] => by simp
  | c :: cs => by
    rw [positionedSubtreesList_cons, List.map_append, List.map_map, List.map_map,
      List.flatMap_cons, ← map_snd_positionedSubtrees c, ← map_snd_positionedSubtreesList cs]
    rfl
end

theorem exists_of_mul_of_mem_verticesList {cs : List (RoseTree α)} {p : GornAddress}
    (hp : p ∈ verticesList cs) : ∃ j q, p = .of j * q := by
  obtain ⟨⟨p, s⟩, h, rfl⟩ := List.mem_map.1 hp
  obtain ⟨j, q, -, rfl, -⟩ := mem_positionedSubtreesList.1 h
  exact ⟨j, q, rfl⟩

/-- The addresses listed by `vertices t` are exactly the addresses inside `t`. -/
theorem mem_vertices {t : RoseTree α} {p : GornAddress} :
    p ∈ t.vertices ↔ t[p]?.isSome := by
  simp [vertices, mem_positionedSubtrees, Option.isSome_iff_exists]

/-- The subtrees at the listed addresses are the listed subtrees. -/
theorem filterMap_getElem?_vertices (t : RoseTree α) :
    t.vertices.filterMap (t[·]?) = t.subtrees := by
  rw [vertices, List.filterMap_map, ← map_snd_positionedSubtrees, ← List.filterMap_eq_map]
  exact List.filterMap_congr fun ⟨p, s⟩ h ↦ mem_positionedSubtrees.1 h

theorem length_vertices (t : RoseTree α) : t.vertices.length = t.numNodes := by
  rw [vertices, List.length_map, ← length_subtrees, ← map_snd_positionedSubtrees,
    List.length_map]

mutual
/-- The addresses in preorder increase lexicographically. -/
theorem pairwise_lt_vertices :
    ∀ t : RoseTree α, t.vertices.Pairwise fun p q ↦ p.toList < q.toList
  | node _ cs => by
    rw [vertices_node, List.pairwise_cons]
    refine ⟨fun p hp ↦ ?_, pairwise_lt_verticesList cs⟩
    obtain ⟨j, q, rfl⟩ := exists_of_mul_of_mem_verticesList hp
    exact List.nil_lt_cons _ _
theorem pairwise_lt_verticesList :
    ∀ cs : List (RoseTree α), (verticesList cs).Pairwise fun p q ↦ p.toList < q.toList
  | [] => List.Pairwise.nil
  | c :: cs => by
    rw [verticesList_cons, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨(pairwise_lt_vertices c).imp fun h ↦ List.cons_lt_cons_iff.2 (.inr ⟨rfl, h⟩),
      (pairwise_lt_verticesList cs).imp_of_mem fun hp hq h ↦ ?_, ?_⟩
    · obtain ⟨j, p, rfl⟩ := exists_of_mul_of_mem_verticesList hp
      obtain ⟨k, q, rfl⟩ := exists_of_mul_of_mem_verticesList hq
      change j :: p.toList < k :: q.toList at h
      change (j + 1) :: p.toList < (k + 1) :: q.toList
      simpa [List.cons_lt_cons_iff] using h
    · simp only [List.mem_map]
      rintro _ ⟨p, -, rfl⟩ _ ⟨q, hq, rfl⟩
      obtain ⟨j, q, rfl⟩ := exists_of_mul_of_mem_verticesList hq
      exact List.cons_lt_cons_iff.2 (.inl (Nat.succ_pos j))
end

theorem nodup_vertices (t : RoseTree α) : t.vertices.Nodup :=
  (pairwise_lt_vertices t).imp fun {_ _} h e ↦ by subst e; exact lt_irrefl _ h

/-- The subtrees of the subtree at `p` are the subtrees at the positions that `p` dominates. -/
theorem isSubtree_iff_exists_le_getElem? {t s r : RoseTree α} {p : GornAddress}
    (hp : t[p]? = some s) :
    IsSubtree r s ↔ ∃ q : GornAddress, p ≤ q ∧ t[q]? = some r := by
  rw [isSubtree_iff_exists_getElem?]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨p * l, GornAddress.le_mul_right _ _, by simp [getElem?_mul, hp, hl]⟩
  · rintro ⟨q, hle, hq⟩
    obtain ⟨l, rfl⟩ := GornAddress.le_iff_exists_mul.1 hle
    exact ⟨l, by simpa [getElem?_mul, hp] using hq⟩

/-- The address of the first subtree of `t`, in preorder, equal to `s`. -/
def addressOf? [DecidableEq α] (t s : RoseTree α) : Option GornAddress :=
  (t.positionedSubtrees.find? (·.2 = s)).map (·.1)

theorem getElem?_of_addressOf? [DecidableEq α] {t s : RoseTree α} {p : GornAddress}
    (h : t.addressOf? s = some p) : t[p]? = some s := by
  obtain ⟨⟨q, s'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain rfl : s' = s := by simpa using List.find?_some hf
  exact mem_positionedSubtrees.mp (List.mem_of_find?_eq_some hf)

/-! ### The leaves with their addresses -/

/-- `positionedLeaves t` lists the leaves of `t` from left to right, each with its address. -/
def positionedLeaves : RoseTree α → List (GornAddress × α) :=
  fold fun a ps ↦ match ps with
    | [] => [(⊥, a)]
    | ps => ps.zipIdx.flatMap fun (qs, i) ↦ qs.map fun x ↦ (.of i * x.1, x.2)

@[simp] theorem positionedLeaves_leaf (a : α) : positionedLeaves (node a []) = [(⊥, a)] := by
  simp only [positionedLeaves, fold_node, List.map_nil]

theorem positionedLeaves_node_of_ne_nil (a : α) {cs : List (RoseTree α)} (h : cs ≠ []) :
    positionedLeaves (node a cs) = cs.zipIdx.flatMap fun (c, i) ↦
      c.positionedLeaves.map fun x ↦ (.of i * x.1, x.2) := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [positionedLeaves, fold_node, List.map_cons]
  simp only [← List.map_cons, List.zipIdx_map, List.flatMap_map]
  rfl

/-- Forgetting the addresses leaves the frontier. -/
theorem map_snd_positionedLeaves (t : RoseTree α) :
    t.positionedLeaves.map Prod.snd = t.leafList := by
  induction t with
  | node a cs ih =>
    rcases eq_or_ne cs [] with rfl | hcs
    · simp
    rw [positionedLeaves_node_of_ne_nil a hcs, leafList_node_of_ne_nil a hcs, List.map_flatMap]
    conv_rhs => rw [← List.zipIdx_map_fst 0 cs, List.map_map, ← List.flatMap_def]
    refine List.flatMap_congr fun x hx ↦ ?_
    rw [List.map_map, Function.comp_apply, ← ih x.1 (List.fst_mem_of_mem_zipIdx hx)]
    rfl

/-- The listed addresses are exactly the addresses of the leaves. -/
theorem mem_positionedLeaves {t : RoseTree α} {p : GornAddress} {a : α} :
    (p, a) ∈ t.positionedLeaves ↔ t[p]? = some (leaf a) := by
  induction t generalizing p with
  | node b cs ih =>
    rcases eq_or_ne cs [] with rfl | hcs
    · obtain rfl | ⟨i, p, rfl⟩ := p.eq_one_or_exists_of_mul <;> simp [bot_eq_one, eq_comm]
    obtain rfl | ⟨i, p, rfl⟩ := p.eq_one_or_exists_of_mul
    · simp [positionedLeaves_node_of_ne_nil b hcs, hcs]
    simp only [positionedLeaves_node_of_ne_nil b hcs, List.mem_flatMap, List.mem_map,
      getElem?_of_mul, children_node, Option.bind_eq_some_iff, Prod.mk.injEq,
      GornAddress.of_mul_inj]
    constructor
    · rintro ⟨⟨c, j⟩, hc, ⟨q, x⟩, hx, ⟨⟨rfl, rfl⟩, rfl⟩⟩
      have hc := List.mem_zipIdx_iff_getElem?.mp hc
      exact ⟨c, hc, (ih c (List.mem_of_getElem? hc)).mp hx⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨(c, i), List.mem_zipIdx_iff_getElem?.mpr hc, (p, a),
        (ih c (List.mem_of_getElem? hc)).mpr h, ⟨rfl, rfl⟩, rfl⟩

/-- The leaf addresses, in the order of the frontier, ascend in precedence. -/
theorem pairwise_precedes_positionedLeaves (t : RoseTree α) :
    t.positionedLeaves.Pairwise fun x y ↦ x.1.Precedes y.1 := by
  induction t with
  | node a cs ih =>
    rcases eq_or_ne cs [] with rfl | hcs
    · simp
    have hlt : (cs.zipIdx 0).Pairwise fun x y ↦ x.2 < y.2 := by
      have := List.pairwise_lt_range' (s := 0) (n := cs.length)
      rwa [← List.zipIdx_map_snd, List.pairwise_map] at this
    rw [positionedLeaves_node_of_ne_nil a hcs, List.pairwise_flatMap]
    refine ⟨fun ⟨c, i⟩ hc ↦ ?_, hlt.imp fun hij x hx y hy ↦ ?_⟩
    · rw [List.pairwise_map]
      exact (ih c (List.fst_mem_of_mem_zipIdx hc)).imp fun h ↦ h.mul_left (.of i)
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hy
      exact GornAddress.precedes_of_mul_of_lt hij _ _

/-! ### The positions as a rooted tree -/

/-- The valid positions of `t`, as a subtype of `GornAddress`, form a rooted tree under the prefix
order. -/
abbrev Positions (t : RoseTree α) : Type := {p : GornAddress // p ∈ t.validPaths}

/-- A tree has finitely many positions, those listed by `vertices`. -/
instance (t : RoseTree α) : Fintype t.Positions :=
  Fintype.subtype t.vertices.toFinset fun p ↦ by
    rw [List.mem_toFinset, mem_vertices]
    rfl

namespace Positions

variable {t : RoseTree α}

/-- The root is the least position. -/
instance : OrderBot (Positions t) where
  bot := ⟨⊥, bot_mem_validPaths t⟩
  bot_le p := bot_le (a := p.val)

@[simp] theorem bot_val : ((⊥ : Positions t) : GornAddress) = ⊥ := rfl

/-- The meet of two positions, their longest common prefix, is a position, since it dominates
either. -/
instance : SemilatticeInf (Positions t) :=
  Subtype.semilatticeInf fun _ _ hp _ ↦ validPaths_prefix_closed hp inf_le_left

@[simp] theorem inf_val (p q : Positions t) :
    ((p ⊓ q : Positions t) : GornAddress) = p.val ⊓ q.val := rfl

/-- The parent of a position is a position. -/
instance : PredOrder (Positions t) where
  pred p := ⟨p.val.parent, validPaths_prefix_closed p.2 (GornAddress.parent_le _)⟩
  pred_le p := GornAddress.parent_le p.val
  min_of_le_pred {p} h := fun b hb ↦
    show p ≤ b from
      PredOrder.min_of_le_pred (α := GornAddress)
        (show p.val ≤ Order.pred p.val from h)
        (show b.val ≤ p.val from hb)
  le_pred_of_lt {_ _} h :=
    GornAddress.le_parent_of_lt (Subtype.coe_lt_coe.mpr h)

@[simp] theorem pred_val (p : Positions t) :
    ((Order.pred p : Positions t) : GornAddress) = p.val.parent := rfl

theorem covBy_iff {p q : Positions t} : p ⋖ q ↔ p.val ⋖ q.val := by
  constructor
  · intro h
    have hpred : q.val.parent = p.val := congrArg Subtype.val (Order.pred_eq_of_covBy h)
    have hc : Order.pred q.val ⋖ q.val :=
      Order.pred_covBy_of_not_isMin (not_isMin_of_lt (Subtype.coe_lt_coe.mpr h.lt))
    rwa [GornAddress.pred_eq_parent, hpred] at hc
  · intro h
    have hpred : Order.pred q = p := Subtype.ext (by rw [pred_val]; exact Order.pred_eq_of_covBy h)
    have hpq : p < q := Subtype.coe_lt_coe.mp h.lt
    have hc : Order.pred q ⋖ q := Order.pred_covBy_of_not_isMin (not_isMin_of_lt hpq)
    rwa [hpred] at hc

variable {p : Positions t} {c s : RoseTree α}

/-- The subtree of `t` at a position. -/
def subtree (p : Positions t) : RoseTree α := t[p.val]'p.2

theorem getElem?_eq (p : Positions t) : t[p.val]? = some p.subtree :=
  (Option.some_get p.2).symm

/-- The subtrees at the positions are the subtrees, one per position. -/
theorem map_subtree_univ (t : RoseTree α) :
    (Finset.univ : Finset t.Positions).val.map subtree = (t.subtrees : Multiset (RoseTree α)) := by
  have hs : ∀ l : List GornAddress, (∀ p ∈ l, t[p]?.isSome) →
      (l.filterMap (t[·]?)).map some = l.map (t[·]?) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨s, hp⟩ := Option.isSome_iff_exists.1 (hl p List.mem_cons_self)
      rw [List.filterMap_cons_some hp, List.map_cons, List.map_cons, hp,
        ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)]
  have hv : (Finset.univ : Finset t.Positions).val.map Subtype.val = ↑t.vertices := by
    refine (Multiset.Nodup.ext (Multiset.Nodup.map Subtype.val_injective Finset.univ.nodup)
      (Multiset.coe_nodup.2 (nodup_vertices t))).2 fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hx
      exact Multiset.mem_coe.2 (mem_vertices.2 q.2)
    · exact Multiset.mem_map.2 ⟨⟨x, mem_vertices.1 (Multiset.mem_coe.1 hx)⟩, by simp, rfl⟩
  apply Multiset.map_injective (Option.some_injective _)
  rw [Multiset.map_map, show (some ∘ subtree : t.Positions → _) =
      (t[·]?) ∘ Subtype.val from funext fun q ↦ (getElem?_eq q).symm,
    ← Multiset.map_map, hv, ← filterMap_getElem?_vertices, Multiset.map_coe, Multiset.map_coe,
    hs _ fun p hp ↦ mem_vertices.1 hp]

@[simp] theorem subtree_bot : (⊥ : Positions t).subtree = t := rfl

theorem subtree_eq_iff : p.subtree = s ↔ t[p.val]? = some s := by
  rw [getElem?_eq, Option.some_inj]

theorem isSubtree_subtree : IsSubtree s p.subtree ↔ ∃ q, p ≤ q ∧ q.subtree = s := by
  rw [isSubtree_iff_exists_getElem?]
  constructor
  · rintro ⟨r, hr⟩
    have hq : t[p.val * r]? = some s := by
      rw [getElem?_mul, getElem?_eq]; exact hr
    exact ⟨⟨p.val * r, (getElem?_eq_some_iff.mp hq).1⟩,
      GornAddress.le_mul_right _ _, subtree_eq_iff.2 hq⟩
  · rintro ⟨q, hpq, rfl⟩
    obtain ⟨r, hr⟩ := GornAddress.le_iff_exists_mul.1 (show p.val ≤ q.val from hpq)
    refine ⟨r, ?_⟩
    have := q.getElem?_eq
    rwa [hr, getElem?_mul, getElem?_eq, Option.bind_some] at this

theorem isSubtree_subtree_self (p : Positions t) : IsSubtree p.subtree t :=
  isSubtree_iff_exists_getElem?.2 ⟨_, p.getElem?_eq⟩

theorem exists_subtree_eq (h : IsSubtree s t) : ∃ p : Positions t, p.subtree = s := by
  obtain ⟨l, hl⟩ := isSubtree_iff_exists_getElem?.1 h
  exact ⟨⟨l, (getElem?_eq_some_iff.mp hl).1⟩, subtree_eq_iff.2 hl⟩

theorem mem_children_subtree : c ∈ p.subtree.children ↔ ∃ q, p ⋖ q ∧ q.subtree = c := by
  simp only [covBy_iff, GornAddress.covBy_iff]
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
    have hq : t[p.val * .of i]? = some c := by
      rw [getElem?_mul, getElem?_eq, Option.bind_some, getElem?_of, hi]
    exact ⟨⟨p.val * .of i, (getElem?_eq_some_iff.mp hq).1⟩, ⟨i, rfl⟩,
      subtree_eq_iff.2 hq⟩
  · rintro ⟨q, ⟨i, hi⟩, rfl⟩
    have := q.getElem?_eq
    rw [hi, getElem?_mul, getElem?_eq, Option.bind_some, getElem?_of] at this
    exact List.mem_of_getElem? this

/-- The positions covering a position are its numbered daughters. -/
theorem covBy_iff_exists_lt {q : Positions t} :
    p ⋖ q ↔ ∃ i < p.subtree.arity, q.val = p.val * .of i := by
  rw [covBy_iff, GornAddress.covBy_iff]
  refine exists_congr fun i ↦ ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
  obtain ⟨s, hs, hi⟩ := mul_of_mem_validPaths.1 (h ▸ q.2)
  rw [p.getElem?_eq, Option.some.injEq] at hs
  exact hs ▸ hi

theorem isMax_iff : IsMax p ↔ p.subtree.children = [] := by
  refine ⟨fun h ↦ List.eq_nil_iff_forall_not_mem.2 fun c hc ↦ ?_, fun h q hpq ↦ ?_⟩
  · obtain ⟨q, hq, -⟩ := mem_children_subtree.1 hc
    exact hq.lt.not_ge (h hq.le)
  · obtain ⟨s, hs⟩ := GornAddress.le_iff_exists_mul.1 (show p.val ≤ q.val from hpq)
    obtain rfl | ⟨i, s, rfl⟩ := s.eq_one_or_exists_of_mul
    · exact (Subtype.ext (by simpa using hs) : q = p).le
    · obtain ⟨u, hu, hi⟩ := mul_of_mem_validPaths.1
        (validPaths_prefix_closed q.2
          (by rw [hs, ← mul_assoc]; exact GornAddress.le_mul_right _ _) :
          p.val * .of i ∈ t.validPaths)
      obtain rfl := Option.some.inj (p.getElem?_eq.symm.trans hu)
      simp [h] at hi

section OrderIso

variable {t t' : RoseTree α} (f : t.Positions ≃o t'.Positions)
  (hf : ∀ p q, (f p).val.Precedes (f q).val ↔ p.val.Precedes q.val)
include hf

/-- An order isomorphism of positions respecting precedence that fixes a position fixes its
daughters, by strong induction on the index of the daughter. -/
private theorem val_apply_mul_of {q : t.Positions} (hq : (f q).val = q.val) (i : ℕ)
    (hi : q.val * .of i ∈ t.validPaths) :
    (f ⟨q.val * .of i, hi⟩).val = q.val * .of i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  set p : t.Positions := ⟨q.val * .of i, hi⟩
  obtain ⟨j, hj⟩ := GornAddress.covBy_iff.1 (Positions.covBy_iff.1 ((apply_covBy_apply_iff f).2
    ((Positions.covBy_iff (p := q) (q := p)).2 (GornAddress.covBy_mul_of q.val i))))
  rw [hq] at hj
  rw [hj]
  rcases lt_trichotomy j i with hji | rfl | hij
  · -- an earlier sister of `p` is already fixed, so `f` would identify it with `p`
    have hj' : q.val * .of j ∈ t.validPaths := mul_of_mem_validPaths_of_le hi hji.le
    have he : (⟨q.val * .of j, hj'⟩ : t.Positions) = p :=
      f.injective (Subtype.ext ((ih j hji hj').trans hj.symm))
    exact absurd (GornAddress.of_injective (mul_left_cancel (congrArg Subtype.val he))) hji.ne
  · rfl
  · -- the preimage of the `i`th daughter is an earlier sister of `p`, already fixed
    have hi' : q.val * .of i ∈ t'.validPaths :=
      mul_of_mem_validPaths_of_le (by rw [← hj]; exact (f p).2) hij.le
    set r := f.symm ⟨q.val * .of i, hi'⟩
    have hr : q ⋖ r := by
      have h : f q ⋖ ⟨q.val * .of i, hi'⟩ :=
        Positions.covBy_iff.2 (by rw [hq]; exact GornAddress.covBy_mul_of q.val i)
      simpa [r] using (apply_covBy_apply_iff f.symm).2 h
    obtain ⟨k, hk⟩ := GornAddress.covBy_iff.1 (Positions.covBy_iff.1 hr)
    have hki : k < i := by
      have h := (hf r p).1 (by
        rw [show f r = ⟨q.val * .of i, hi'⟩ from f.apply_symm_apply _, hj]
        exact GornAddress.precedes_mul_of_iff.2 hij)
      rwa [hk, GornAddress.precedes_mul_of_iff] at h
    have hk' : q.val * .of k ∈ t.validPaths := hk ▸ r.2
    have h := ih k hki hk'
    rw [show (⟨q.val * .of k, hk'⟩ : t.Positions) = r from Subtype.ext hk.symm,
      f.apply_symm_apply] at h
    exact absurd (GornAddress.of_injective (mul_left_cancel h)) hki.ne'

/-- An order isomorphism of the positions of two trees that preserves and reflects precedence
fixes every address. -/
theorem val_apply_of_precedes_iff (p : t.Positions) :
    (f p).val = p.val := by
  obtain ⟨p, hp⟩ := p
  induction p using GornAddress.mul_of_induction_on with
  | one => exact congrArg Subtype.val f.map_bot
  | mul_of l i ih =>
    exact val_apply_mul_of f hf (q := ⟨l, validPaths_prefix_closed hp
      (GornAddress.le_mul_right _ _)⟩) (ih _) i hp

end OrderIso

end Positions

/-! ### Positions satisfying a predicate -/

section PositionsWhere

variable {P Q : RoseTree α → Prop} {t : RoseTree α} {p : GornAddress}

/-- The positions of `t` whose subtree satisfies `P`. -/
def positionsWhere (P : RoseTree α → Prop) (t : RoseTree α) : Set GornAddress :=
  {p | ∃ s ∈ t[p]?, P s}

theorem mem_positionsWhere : p ∈ positionsWhere P t ↔ ∃ s ∈ t[p]?, P s := Iff.rfl

instance [DecidablePred P] (t : RoseTree α) : DecidablePred (· ∈ positionsWhere P t) := fun _ ↦
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

theorem positionsWhere_subset_validPaths (P : RoseTree α → Prop) (t : RoseTree α) :
    positionsWhere P t ⊆ t.validPaths := by
  rintro p ⟨s, hs, -⟩
  exact (getElem?_eq_some_iff.mp hs).1

theorem positionsWhere_mono (h : ∀ s, P s → Q s) (t : RoseTree α) :
    positionsWhere P t ⊆ positionsWhere Q t :=
  fun _ ⟨s, hs, hP⟩ ↦ ⟨s, hs, h s hP⟩

theorem positionsWhere_or (P Q : RoseTree α → Prop) (t : RoseTree α) :
    positionsWhere (fun s ↦ P s ∨ Q s) t = positionsWhere P t ∪ positionsWhere Q t := by
  ext p
  simp only [positionsWhere, Set.mem_ofPred_eq, Set.mem_union, and_or_left, exists_or]

theorem positionsWhere_and (P Q : RoseTree α → Prop) (t : RoseTree α) :
    positionsWhere (fun s ↦ P s ∧ Q s) t = positionsWhere P t ∩ positionsWhere Q t := by
  ext p
  simp only [positionsWhere, Set.mem_ofPred_eq, Set.mem_inter_iff, Option.mem_def]
  grind

theorem positionsWhere_map {β : Type*} (f : α → β) (P : RoseTree β → Prop) (t : RoseTree α) :
    positionsWhere P (t.map f) = positionsWhere (fun s ↦ P (s.map f)) t := by
  ext p
  simp [positionsWhere, getElem?_map, Option.mem_def]

theorem mem_positionsWhere_replaceAt
    (hP : ∀ s i q (new : RoseTree α), P (s.replaceAt (.of i * q) new) ↔ P s) {c : GornAddress}
    (h : ¬ c ≤ p) (new : RoseTree α) :
    p ∈ positionsWhere P (t.replaceAt c new) ↔ p ∈ positionsWhere P t := by
  by_cases hpc : p ≤ c
  · obtain ⟨r, rfl⟩ := GornAddress.le_iff_exists_mul.1 hpc
    obtain rfl | ⟨i, q, rfl⟩ := r.eq_one_or_exists_of_mul
    · exact absurd (by simp) h
    rw [mem_positionsWhere, mem_positionsWhere, getElem?_replaceAt_mul_left]
    simp [hP]
  · rw [mem_positionsWhere, mem_positionsWhere, getElem?_replaceAt_of_incomp h hpc]

theorem minimal_mem_positionsWhere_iff :
    Minimal (· ∈ positionsWhere P t) p ↔
      p ∈ positionsWhere P t ∧ ∀ q ∈ p.inits, q ≠ p → q ∉ positionsWhere P t := by
  rw [minimal_iff_forall_lt]
  exact and_congr_right fun _ ↦
    ⟨fun h q hq hne ↦ h (lt_of_le_of_ne (GornAddress.mem_inits.1 hq) hne),
      fun h q hq ↦ h q (GornAddress.mem_inits.2 hq.le) hq.ne⟩

instance [DecidablePred P] : Decidable (Minimal (· ∈ positionsWhere P t) p) :=
  decidable_of_iff _ minimal_mem_positionsWhere_iff.symm

theorem maximal_mem_positionsWhere_iff :
    Maximal (· ∈ positionsWhere P t) p ↔
      p ∈ positionsWhere P t ∧ ∀ q ∈ t.vertices, p < q → q ∉ positionsWhere P t := by
  rw [maximal_iff_forall_gt]
  refine and_congr_right fun _ ↦ ⟨fun h q _ hpq ↦ h hpq, fun h q hpq hq ↦ ?_⟩
  refine h q (mem_vertices.mpr ?_) hpq hq
  obtain ⟨s, hs, -⟩ := hq
  rw [Option.mem_def.mp hs]
  rfl

instance [DecidablePred P] : Decidable (Maximal (· ∈ positionsWhere P t) p) :=
  decidable_of_iff _ maximal_mem_positionsWhere_iff.symm

end PositionsWhere

end RoseTree
