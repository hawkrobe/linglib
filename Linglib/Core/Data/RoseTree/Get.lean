/-
Copyright (c) 2026 The Linglib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linglib contributors
-/
module

public import Linglib.Core.Data.RoseTree.Subtree
public import Linglib.Core.Order.GornAddress

/-!
# Rose trees under Gorn addresses

A rose tree is indexed by Gorn addresses: `t[p]?` is the subtree reached by following `p` down
from the root, and `t[p]` the subtree at an address inside `t`. The addresses inside a tree are
its positions, a set closed under predecessors and earlier sisters, and the trees found at them
are its subtrees. `RoseTree/Positions.lean` lists the positions and orders them, and
`RoseTree/ReplaceAt.lean` replaces the subtree at one.

## Main definitions

* `RoseTree.subtreeAt`: the subtree at an address, written `t[p]?`.
* `RoseTree.validPaths`: the positions of a tree.

## Main results

* `RoseTree.getElem?_mul`: the subtree at `p * q` is the subtree at `q` of the subtree at `p`.
* `RoseTree.isLowerSet_validPaths`: the positions are closed under predecessors.
* `RoseTree.isSubtree_iff_exists_getElem?`: the subtrees of a tree are the trees at its
  positions.

## References

* [gorn-1967]
-/

@[expose] public section

namespace RoseTree

variable {α : Type*}

/-! ### Navigation by address -/

/-- The subtree at a Gorn address, `none` if the address leaves the tree. It is written `t[p]?`. -/
def subtreeAt (t : RoseTree α) (p : GornAddress) : Option (RoseTree α) := go t p.toList
where
  /-- The subtree reached by following a list of daughter indices. -/
  go : RoseTree α → List ℕ → Option (RoseTree α)
  | t, [] => some t
  | t, i :: rest => t.children[i]?.bind fun c ↦ go c rest

/-- The positions of `t` are the addresses inside it. Node identity is the position, never the
subtree, since identical subtrees occur at several positions, so orders and graphs live on
positions. -/
def validPaths (t : RoseTree α) : Set GornAddress := {p | (t.subtreeAt p).isSome}

instance (t : RoseTree α) : DecidablePred (· ∈ t.validPaths) :=
  fun p ↦ inferInstanceAs (Decidable ((t.subtreeAt p).isSome = true))

/-- A tree is indexed by Gorn addresses: `t[p]?` is the subtree at `p`, and `t[p]` the subtree at
an address inside `t`. -/
instance : GetElem? (RoseTree α) GornAddress (RoseTree α) fun t p ↦ p ∈ t.validPaths where
  getElem t p h := (t.subtreeAt p).get h
  getElem? t p := t.subtreeAt p

instance : LawfulGetElem (RoseTree α) GornAddress (RoseTree α) fun t p ↦ p ∈ t.validPaths where
  getElem?_def t p _ := by
    change t.subtreeAt p = _
    split_ifs with h
    · exact (Option.some_get h).symm
    · exact Option.not_isSome_iff_eq_none.mp h

theorem mem_validPaths_iff_isSome {t : RoseTree α} {p : GornAddress} :
    p ∈ t.validPaths ↔ t[p]?.isSome := Iff.rfl

@[simp] theorem getElem?_one (t : RoseTree α) : t[(1 : GornAddress)]? = some t := rfl

@[simp] theorem getElem?_of_mul (t : RoseTree α) (i : ℕ) (p : GornAddress) :
    t[.of i * p]? = t.children[i]?.bind (·[p]?) := rfl

@[simp] theorem getElem?_of (t : RoseTree α) (i : ℕ) : t[GornAddress.of i]? = t.children[i]? := by
  rw [← mul_one (GornAddress.of i), getElem?_of_mul]
  cases t.children[i]? <;> rfl

theorem getElem?_mul (t : RoseTree α) (p q : GornAddress) : t[p * q]? = t[p]?.bind (·[q]?) := by
  induction p generalizing t with
  | one => rw [one_mul, getElem?_one, Option.bind_some]
  | of_mul i p ih =>
    rw [mul_assoc, getElem?_of_mul, getElem?_of_mul]
    rcases t.children[i]? with _ | c
    · rfl
    · exact ih c

theorem getElem?_of_mul_eq_some_iff {t s : RoseTree α} {i : ℕ} {p : GornAddress} :
    t[.of i * p]? = some s ↔ ∃ c, t.children[i]? = some c ∧ c[p]? = some s := by
  simp [Option.bind_eq_some_iff]

/-- Relabelling commutes with subtree access. -/
theorem getElem?_map {β : Type*} (f : α → β) (t : RoseTree α) (p : GornAddress) :
    (map f t)[p]? = t[p]?.map (map f) := by
  induction p generalizing t with
  | one => rfl
  | of_mul i p ih =>
    obtain ⟨a, cs⟩ := t
    simp only [map_node, getElem?_of_mul, children_node, List.getElem?_map]
    cases cs[i]? with
    | none => rfl
    | some c => exact ih c

/-! ### Positions -/

@[simp] theorem validPaths_map {β : Type*} (f : α → β) (t : RoseTree α) :
    (map f t).validPaths = t.validPaths := by
  ext p
  simp only [mem_validPaths_iff_isSome, getElem?_map, Option.isSome_map]

theorem bot_mem_validPaths (t : RoseTree α) : (⊥ : GornAddress) ∈ t.validPaths := rfl

theorem of_mul_mem_validPaths {t : RoseTree α} {i : ℕ} {p : GornAddress} :
    .of i * p ∈ t.validPaths ↔ ∃ c, t.children[i]? = some c ∧ p ∈ c.validPaths := by
  simp only [mem_validPaths_iff_isSome, getElem?_of_mul]
  rcases t.children[i]? with _ | c <;> simp

/-- Positions are closed under prefixes, so they inherit the rooted-tree order of `GornAddress`. -/
theorem validPaths_prefix_closed {t : RoseTree α} {p q : GornAddress} (hq : q ∈ t.validPaths)
    (hpq : p ≤ q) : p ∈ t.validPaths := by
  obtain ⟨r, rfl⟩ := GornAddress.le_iff_exists_mul.1 hpq
  rw [mem_validPaths_iff_isSome, getElem?_mul] at hq
  exact Option.isSome_of_isSome_bind hq

theorem isLowerSet_validPaths (t : RoseTree α) : IsLowerSet t.validPaths :=
  fun _ _ hpq hq ↦ validPaths_prefix_closed hq hpq

theorem getElem?_take_isSome {t s : RoseTree α} {p : GornAddress} (h : t[p]? = some s) (k : ℕ) :
    t[p.take k]?.isSome :=
  validPaths_prefix_closed (q := p) (by rw [mem_validPaths_iff_isSome, h]; rfl) (p.take_le k)

theorem mul_of_mem_validPaths {t : RoseTree α} {p : GornAddress} {i : ℕ} :
    p * .of i ∈ t.validPaths ↔ ∃ s, t[p]? = some s ∧ i < s.children.length := by
  simp only [mem_validPaths_iff_isSome, getElem?_mul, getElem?_of]
  cases t[p]? with
  | none => simp
  | some s => simp

/-- The positions of a tree are closed under earlier sisters, so they are a tree domain. -/
theorem mul_of_mem_validPaths_of_le {t : RoseTree α} {p : GornAddress} {i j : ℕ}
    (h : p * .of j ∈ t.validPaths) (hij : i ≤ j) : p * .of i ∈ t.validPaths := by
  obtain ⟨s, hs, hj⟩ := mul_of_mem_validPaths.1 h
  exact mul_of_mem_validPaths.2 ⟨s, hs, hij.trans_lt hj⟩

/-! ### Height and size along addresses -/

theorem exists_mem_children_height_add_one {t : RoseTree α} (h : 1 < t.height) :
    ∃ c ∈ t.children, c.height + 1 = t.height := by
  cases t with
  | node a cs =>
    rw [height_node] at h ⊢
    have hcs : cs ≠ [] := by rintro rfl; simp at h
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.maximum_mem
      (List.foldr_max_of_ne_nil (l := cs.map height) (by simpa using hcs)).symm)
    exact ⟨c, hc, by rw [hce]; rfl⟩

/-- A tree of height above `k` has a maximal descent of length `k`, along which the subtree at
the prefix of length `i` has height `t.height - i`. -/
theorem exists_getElem?_height_sub (t : RoseTree α) (k : ℕ) (hk : k < t.height) :
    ∃ p : GornAddress, p.depth = k ∧
      ∀ i ≤ k, ∃ s, t[p.take i]? = some s ∧ s.height = t.height - i := by
  induction k generalizing t with
  | zero =>
    exact ⟨1, rfl, fun i hi ↦ by obtain rfl := Nat.le_zero.mp hi; exact ⟨t, rfl, by simp⟩⟩
  | succ k ih =>
    obtain ⟨c, hc, hch⟩ := exists_mem_children_height_add_one (t := t) (by omega)
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    obtain ⟨p, hp, hsub⟩ := ih c (by omega)
    refine ⟨.of j * p, by simp [hp, Nat.add_comm], fun i hi ↦ ?_⟩
    cases i with
    | zero => exact ⟨t, rfl, by simp⟩
    | succ i =>
      obtain ⟨s, hs, hsh⟩ := hsub i (Nat.le_of_succ_le_succ hi)
      exact ⟨s, by simp only [GornAddress.take_succ_of_mul, getElem?_of_mul, hj,
        Option.bind_some, hs], by omega⟩

theorem height_le_of_getElem? {t s : RoseTree α} {p : GornAddress} (h : t[p]? = some s) :
    s.height ≤ t.height := by
  induction p generalizing t with
  | one => exact (Option.some.inj h).symm ▸ Nat.le_refl _
  | of_mul i p ih =>
    obtain ⟨c, hc, hcs⟩ := getElem?_of_mul_eq_some_iff.mp h
    exact (ih hcs).trans (height_lt_of_mem (List.mem_of_getElem? hc)).le

theorem numNodes_le_of_getElem? {t s : RoseTree α} {p : GornAddress} (h : t[p]? = some s) :
    s.numNodes ≤ t.numNodes := by
  induction p generalizing t with
  | one => exact (Option.some.inj h).symm ▸ Nat.le_refl _
  | of_mul i p ih =>
    obtain ⟨c, hc, hcs⟩ := getElem?_of_mul_eq_some_iff.mp h
    exact Nat.le_trans (ih hcs) (Nat.le_of_lt (numNodes_lt_of_mem (List.mem_of_getElem? hc)))

theorem numNodes_lt_of_getElem?_of_mul {t s : RoseTree α} {i : ℕ} {p : GornAddress}
    (h : t[.of i * p]? = some s) : s.numNodes < t.numNodes := by
  obtain ⟨c, hc, hcs⟩ := getElem?_of_mul_eq_some_iff.mp h
  exact Nat.lt_of_le_of_lt (numNodes_le_of_getElem? hcs)
    (numNodes_lt_of_mem (List.mem_of_getElem? hc))

/-! ### Subtrees at addresses -/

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

/-- Trees with the same node value at every address are equal. -/
theorem ext_of_getElem? {t t' : RoseTree α}
    (h : ∀ p : GornAddress, t[p]?.map value = t'[p]?.map value) : t = t' := by
  induction t generalizing t' with
  | node a cs ih =>
    obtain ⟨b, ds⟩ := t'
    have hc : ∀ i p, (cs[i]?.bind (·[p]?)).map value = (ds[i]?.bind (·[p]?)).map value :=
      fun i p ↦ h (.of i * p)
    have hlen : cs.length = ds.length := by
      have : cs.map value = ds.map value := List.ext_getElem? fun i ↦ by
        simpa [List.getElem?_map] using hc i 1
      simpa using congrArg List.length this
    obtain rfl : a = b := by simpa using h 1
    refine congrArg _ (List.ext_getElem hlen fun i h₁ h₂ ↦ ih _ (List.getElem_mem h₁) fun p ↦ ?_)
    simpa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] using hc i p

end RoseTree
