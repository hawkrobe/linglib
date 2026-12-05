/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.RoseTree.Positions
public import Mathlib.Order.Interval.Basic

/-!
# Spans of subtrees in the frontier

The frontier of a subtree is a slice of the frontier of the tree. `RoseTree.leafIndex t p` is
where the slice for the subtree at the address `p` begins, the number of leaves of `t` to its
left, and the slice has as many entries as the subtree has leaves. These are the lemmas
`List.take_sum_flatten`, `List.drop_sum_flatten` and `List.drop_take_succ_flatten_eq_getElem`
of mathlib one level up: a list of lists is a tree of height two, and the index of its `i`th
member in the flattened list is the sum of the lengths before it.

The span of a subtree is the interval of cuts of the frontier from where its slice begins to
where it ends, a `NonemptyInterval ℕ`, so that containment of spans is mathlib's order on
intervals. Dominance and precedence of positions become containment and order of spans. A
position below another begins no earlier and ends no later, a position that precedes another
ends before the other begins, so the spans of a tree are nested or disjoint, and two positions
are left-aligned (`GornAddress.LeftAligned`) exactly when they begin at the same leaf.

## Main definitions

* `RoseTree.leafIndex`: the number of leaves left of the subtree at an address.
* `RoseTree.spanAt`: the span of the subtree at an address.
* `RoseTree.spans`: the spans of the subtrees satisfying a predicate.

## Main results

* `RoseTree.drop_take_leafList`: the frontier of a subtree is the slice of the frontier that
  begins at its index.
* `RoseTree.leafList_replaceAt`: replacing a subtree replaces its slice.
* `RoseTree.leafIndex_add_numLeaves_le_of_precedes`: a subtree ends before one it precedes begins.
* `RoseTree.leftAligned_iff_leafIndex_eq`: left-aligned positions are those with one index.
* `RoseTree.spanAt_le_or_le_or_snd_le_fst`: two spans of a tree are nested or disjoint.
* `RoseTree.mem_spans`: the spans are those of the subtrees satisfying the predicate.
* `RoseTree.spans_node`: the spans of a node are its own and those of its children, each shifted
  past the leaves of the children before it.
-/

@[expose] public section

namespace RoseTree


variable {α : Type*} {t s : RoseTree α} {p q : GornAddress}

/-! ### The index of a subtree -/

/-- `t.leafIndex p` is the number of leaves of `t` to the left of the subtree at the address `p`,
the index in the frontier at which the frontier of that subtree begins. -/
def leafIndex (t : RoseTree α) (p : GornAddress) : ℕ := go t p.toList
where
  /-- The number of leaves left of the subtree reached by a list of daughter indices. -/
  go : RoseTree α → List ℕ → ℕ
  | _, [] => 0
  | node _ cs, i :: p => ((cs.take i).map numLeaves).sum + (cs[i]?.elim 0 (go · p))

@[simp] theorem leafIndex_one (t : RoseTree α) : t.leafIndex 1 = 0 := by cases t; rfl

theorem leafIndex_of_mul (t : RoseTree α) (i : ℕ) (p : GornAddress) :
    t.leafIndex (.of i * p) =
      ((t.children.take i).map numLeaves).sum + (t.children[i]?.elim 0 (·.leafIndex p)) := by
  cases t; rfl

theorem leafIndex_of_mul_of_getElem? {c : RoseTree α} {i : ℕ} (hc : t.children[i]? = some c)
    (p : GornAddress) :
    t.leafIndex (.of i * p) = ((t.children.take i).map numLeaves).sum + c.leafIndex p := by
  rw [leafIndex_of_mul, hc, Option.elim_some]

theorem leafIndex_mul (h : t[p]? = some s) (q : GornAddress) :
    t.leafIndex (p * q) = t.leafIndex p + s.leafIndex q := by
  induction p generalizing t with
  | one => obtain rfl := Option.some.inj h; simp
  | of_mul i p ih =>
    obtain ⟨c, hc, hcs⟩ := getElem?_of_mul_eq_some_iff.mp h
    rw [mul_assoc, leafIndex_of_mul_of_getElem? hc, leafIndex_of_mul_of_getElem? hc, ih hcs,
      Nat.add_assoc]

/-! ### The slice of a subtree -/

private theorem exists_leafList_eq (h : t[p]? = some s) :
    ∃ pre post : List α, pre.length = t.leafIndex p ∧ t.leafList = pre ++ s.leafList ++ post ∧
      ∀ new : RoseTree α, (t.replaceAt p new).leafList = pre ++ new.leafList ++ post := by
  induction p generalizing t with
  | one => exact ⟨[], [], by simp, by simp [Option.some.inj h], fun new ↦ by simp⟩
  | of_mul i p ih =>
    obtain ⟨c, hc, hcs⟩ := getElem?_of_mul_eq_some_iff.mp h
    obtain ⟨pre, post, hlen, hy, hy'⟩ := ih hcs
    obtain ⟨a, cs⟩ := t
    rw [children_node] at hc
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    have hcs' : cs = cs.take i ++ cs[i] :: cs.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    refine ⟨((cs.take i).map leafList).flatten ++ pre,
      post ++ ((cs.drop (i + 1)).map leafList).flatten, ?_, ?_, fun new ↦ ?_⟩
    · rw [leafIndex_of_mul_of_getElem? (t := node a cs) (List.getElem?_eq_getElem hi),
        List.length_append, hlen, List.length_flatten, List.map_map, children_node]
      exact congrArg (· + _) (congrArg List.sum (List.map_congr_left fun c _ ↦ length_leafList c))
    · conv_lhs => rw [hcs']
      rw [leafList_node_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, hy]
      simp only [List.append_assoc]
    · rw [replaceAt_of_mul_of_getElem? (t := node a cs) (List.getElem?_eq_getElem hi), value_node,
        children_node, List.set_eq_take_append_cons_drop, ite_eq_left hi,
        leafList_node_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, hy']
      simp only [List.append_assoc]

private theorem take_drop_leafList (h : t[p]? = some s) :
    t.leafList.take (t.leafIndex p) ++ s.leafList ++
        t.leafList.drop (t.leafIndex p + s.numLeaves) = t.leafList ∧
      ∀ new : RoseTree α, (t.replaceAt p new).leafList =
        t.leafList.take (t.leafIndex p) ++ new.leafList ++
          t.leafList.drop (t.leafIndex p + s.numLeaves) := by
  obtain ⟨pre, post, hlen, hy, hy'⟩ := exists_leafList_eq h
  have h₁ : t.leafList.take (t.leafIndex p) = pre := by
    rw [hy, List.append_assoc, ← hlen, List.take_left]
  have h₂ : t.leafList.drop (t.leafIndex p + s.numLeaves) = post := by
    rw [hy, ← hlen, ← length_leafList, ← List.length_append, List.drop_left]
  exact ⟨by rw [h₁, h₂, ← hy], fun new ↦ by rw [h₁, h₂, hy']⟩

theorem leafIndex_add_numLeaves_le (h : t[p]? = some s) :
    t.leafIndex p + s.numLeaves ≤ t.numLeaves := by
  obtain ⟨pre, post, hlen, hy, -⟩ := exists_leafList_eq h
  have := congrArg List.length hy
  simp only [List.length_append, length_leafList, hlen] at this
  omega

theorem take_append_leafList_append_drop (h : t[p]? = some s) :
    t.leafList.take (t.leafIndex p) ++ s.leafList ++
      t.leafList.drop (t.leafIndex p + s.numLeaves) = t.leafList :=
  (take_drop_leafList h).1

/-- The frontier of the subtree at `p` is the slice of the frontier of the tree that begins at
`t.leafIndex p`. -/
theorem drop_take_leafList (h : t[p]? = some s) :
    (t.leafList.take (t.leafIndex p + s.numLeaves)).drop (t.leafIndex p) = s.leafList := by
  obtain ⟨pre, post, hlen, hy, -⟩ := exists_leafList_eq h
  rw [hy, ← hlen, ← length_leafList, ← List.length_append, List.take_left, List.drop_left]

/-- Replacing the subtree at `p` replaces its slice of the frontier. -/
theorem leafList_replaceAt (h : t[p]? = some s) (new : RoseTree α) :
    (t.replaceAt p new).leafList = t.leafList.take (t.leafIndex p) ++ new.leafList ++
      t.leafList.drop (t.leafIndex p + s.numLeaves) :=
  (take_drop_leafList h).2 new

theorem getElem?_leafList_leafIndex {a : α} (h : t[p]? = some (leaf a)) :
    t.leafList[t.leafIndex p]? = some a := by
  obtain ⟨pre, post, hlen, hy, -⟩ := exists_leafList_eq h
  simp [hy, ← hlen]

theorem IsSubtree.leafList_isInfix (h : IsSubtree s t) : s.leafList <:+: t.leafList :=
  let ⟨_, hp⟩ := isSubtree_iff_exists_getElem?.1 h
  let ⟨pre, post, _, hy, _⟩ := exists_leafList_eq hp
  ⟨pre, post, hy.symm⟩

@[simp] theorem leafIndex_map {β : Type*} (f : α → β) (t : RoseTree α) (p : GornAddress) :
    (t.map f).leafIndex p = t.leafIndex p := by
  induction p generalizing t with
  | one => simp
  | of_mul i p ih =>
    obtain ⟨a, cs⟩ := t
    simp only [map_node, leafIndex_of_mul, children_node, ← List.map_take, List.map_map,
      List.getElem?_map]
    congr 1
    · exact congrArg List.sum (List.map_congr_left fun c _ ↦ numLeaves_map f c)
    · cases cs[i]? with
      | none => rfl
      | some c => exact ih c

/-! ### Dominance and precedence -/

theorem leafIndex_le_leafIndex_mul (h : t[p]? = some s) (q : GornAddress) :
    t.leafIndex p ≤ t.leafIndex (p * q) :=
  leafIndex_mul h q ▸ Nat.le_add_right _ _

theorem leafIndex_mul_add_numLeaves_le {u : RoseTree α} (h : t[p]? = some s)
    (hu : s[q]? = some u) :
    t.leafIndex (p * q) + u.numLeaves ≤ t.leafIndex p + s.numLeaves := by
  rw [leafIndex_mul h, Nat.add_assoc]
  exact Nat.add_le_add_left (leafIndex_add_numLeaves_le hu) _

private theorem sum_take_add_numLeaves_le {cs : List (RoseTree α)} {i j : ℕ} {c : RoseTree α}
    (hc : cs[i]? = some c) (hij : i < j) :
    ((cs.take i).map numLeaves).sum + c.numLeaves ≤ ((cs.take j).map numLeaves).sum := by
  have h : ((cs.take (i + 1)).map numLeaves).sum =
      ((cs.take i).map numLeaves).sum + c.numLeaves := by
    rw [List.take_add_one, hc]; simp
  rw [← h]
  exact ((List.take_sublist_take_left (Nat.succ_le_of_lt hij)).map numLeaves).sum_le_sum
    fun _ _ ↦ Nat.zero_le _

/-- The frontier of a subtree ends before the frontier of any subtree it precedes begins. -/
theorem leafIndex_add_numLeaves_le_of_precedes {p q : GornAddress} (hpq : p.Precedes q)
    (hp : t[p]? = some s) (hq : t[q]?.isSome) :
    t.leafIndex p + s.numLeaves ≤ t.leafIndex q := by
  obtain ⟨r, i, j, hij, hp', hq'⟩ := hpq
  obtain ⟨p', rfl⟩ := GornAddress.le_iff_exists_mul.1 hp'
  obtain ⟨q', rfl⟩ := GornAddress.le_iff_exists_mul.1 hq'
  rw [mul_assoc, getElem?_mul] at hp
  rw [mul_assoc, getElem?_mul] at hq
  obtain ⟨u, hu, hs⟩ := Option.bind_eq_some_iff.mp hp
  rw [hu, Option.bind_some] at hq
  obtain ⟨c, hc, hcs⟩ := getElem?_of_mul_eq_some_iff.mp hs
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨d, hd, -⟩ := getElem?_of_mul_eq_some_iff.mp hv
  rw [mul_assoc, mul_assoc, leafIndex_mul hu, leafIndex_mul hu, leafIndex_of_mul_of_getElem? hc,
    leafIndex_of_mul_of_getElem? hd]
  have h₁ := leafIndex_add_numLeaves_le hcs
  have h₂ := sum_take_add_numLeaves_le hc hij
  omega

/-! ### Left-alignment -/

theorem leafIndex_of_zero_pow (t : RoseTree α) (k : ℕ) : t.leafIndex (.of 0 ^ k) = 0 := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', leafIndex_of_mul]
    cases t.children[0]? <;> simp [ih]

/-- The subtree at a position begins at the first leaf exactly when the position is reached from
the root through first daughters. -/
theorem leafIndex_eq_zero_iff (h : t[p]?.isSome) : t.leafIndex p = 0 ↔ ∃ k, p = .of 0 ^ k := by
  refine ⟨fun h0 ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ leafIndex_of_zero_pow t k⟩
  induction p generalizing t with
  | one => exact ⟨0, (pow_zero _).symm⟩
  | of_mul i p ih =>
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨c, hc, hcs⟩ := getElem?_of_mul_eq_some_iff.mp hs
    rw [leafIndex_of_mul_of_getElem? hc, Nat.add_eq_zero_iff] at h0
    have hi : i ≤ ((t.children.take i).map numLeaves).sum := by
      have := List.length_le_sum_of_one_le ((t.children.take i).map numLeaves) fun n hn ↦ by
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hn
        exact numLeaves_pos c
      rwa [List.length_map, List.length_take_of_le (List.getElem?_eq_some_iff.mp hc).1.le] at this
    obtain rfl : i = 0 := by omega
    obtain ⟨k, rfl⟩ := ih (by rw [hcs]; rfl) h0.2
    exact ⟨k + 1, (pow_succ' _ _).symm⟩

/-- Two positions of a tree are left-aligned exactly when their frontiers begin at the same
leaf. -/
theorem leftAligned_iff_leafIndex_eq (hp : t[p]?.isSome) (hq : t[q]?.isSome) :
    p.LeftAligned q ↔ t.leafIndex p = t.leafIndex q := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hq
  constructor
  · intro h
    obtain ⟨j, k, h⟩ := GornAddress.leftAligned_iff_exists.1 h
    have := congrArg t.leafIndex h
    rwa [leafIndex_mul hs, leafIndex_mul hu, leafIndex_of_zero_pow, leafIndex_of_zero_pow]
      at this
  · intro h
    have key : ∀ {p q : GornAddress} {s : RoseTree α}, t[p]? = some s → t[q]?.isSome →
        t.leafIndex p = t.leafIndex q → p ≤ q → p.LeftAligned q := by
      intro p q s hs hq h hle
      obtain ⟨r, rfl⟩ := GornAddress.le_iff_exists_mul.1 hle
      rw [leafIndex_mul hs] at h
      rw [getElem?_mul, hs, Option.bind_some] at hq
      obtain ⟨k, rfl⟩ := (leafIndex_eq_zero_iff hq).1 (by omega)
      exact GornAddress.leftAligned_iff_exists.2 ⟨k, 0, by rw [pow_zero, mul_one]⟩
    rcases GornAddress.Precedes.trichotomy p q with hpq | hqp | hpq | hqp
    · exact key hs hq h hpq
    · exact (key hu hp h.symm hqp).symm
    · have := leafIndex_add_numLeaves_le_of_precedes hpq hs hq
      have := numLeaves_pos s
      omega
    · have := leafIndex_add_numLeaves_le_of_precedes hqp hu hp
      have := numLeaves_pos u
      omega

/-! ### Spans -/

section Spans

variable (t) in
/-- The span of the subtree `s` of `t` at the address `p`: the cut of the frontier at which its
slice begins and the cut at which it ends. -/
def spanAt (p : GornAddress) (s : RoseTree α) : NonemptyInterval ℕ :=
  ⟨(t.leafIndex p, t.leafIndex p + s.numLeaves), Nat.le_add_right ..⟩

@[simp] theorem fst_spanAt (p : GornAddress) (s : RoseTree α) :
    (t.spanAt p s).fst = t.leafIndex p := rfl

@[simp] theorem snd_spanAt (p : GornAddress) (s : RoseTree α) :
    (t.spanAt p s).snd = t.leafIndex p + s.numLeaves := rfl

/-- The span of a subtree lies within the span of a subtree that dominates it. -/
theorem spanAt_mul_le {u : RoseTree α} (h : t[p]? = some s) (hu : s[q]? = some u) :
    t.spanAt (p * q) u ≤ t.spanAt p s :=
  ⟨leafIndex_le_leafIndex_mul h q, leafIndex_mul_add_numLeaves_le h hu⟩

/-- The spans of two subtrees of a tree are nested or disjoint: one subtree dominates the other,
or one ends before the other begins. -/
theorem spanAt_le_or_le_or_snd_le_fst {u : RoseTree α} (hs : t[p]? = some s)
    (hu : t[q]? = some u) :
    t.spanAt p s ≤ t.spanAt q u ∨ t.spanAt q u ≤ t.spanAt p s ∨
      (t.spanAt p s).snd ≤ (t.spanAt q u).fst ∨ (t.spanAt q u).snd ≤ (t.spanAt p s).fst := by
  rcases GornAddress.Precedes.trichotomy p q with hpq | hqp | hpq | hqp
  · obtain ⟨r, rfl⟩ := GornAddress.le_iff_exists_mul.1 hpq
    rw [getElem?_mul, hs, Option.bind_some] at hu
    exact .inr (.inl (spanAt_mul_le hs hu))
  · obtain ⟨r, rfl⟩ := GornAddress.le_iff_exists_mul.1 hqp
    rw [getElem?_mul, hu, Option.bind_some] at hs
    exact .inl (spanAt_mul_le hu hs)
  · exact .inr (.inr (.inl (leafIndex_add_numLeaves_le_of_precedes hpq hs (hu ▸ rfl))))
  · exact .inr (.inr (.inr (leafIndex_add_numLeaves_le_of_precedes hqp hu (hs ▸ rfl))))

variable (P : RoseTree α → Prop) [DecidablePred P] (t) {x : NonemptyInterval ℕ}

/-- The spans of the subtrees of `t` satisfying `P`, in preorder. -/
def spans : List (NonemptyInterval ℕ) :=
  t.vertices.filterMap fun p ↦ t[p]?.bind fun s ↦ if P s then some (t.spanAt p s) else none

variable {P t}

theorem mem_spans : x ∈ t.spans P ↔ ∃ p s, t[p]? = some s ∧ P s ∧ t.spanAt p s = x := by
  simp only [spans, List.mem_filterMap, mem_vertices, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨fun ⟨p, _, s, hs, hP, hx⟩ ↦ ⟨p, s, hs, hP, hx⟩,
    fun ⟨p, s, hs, hP, hx⟩ ↦ ⟨p, by simp [hs], s, hs, hP, hx⟩⟩

/-- The spans of a tree are nested or disjoint: constituents do not straddle one another. -/
theorem le_or_le_or_snd_le_fst_of_mem_spans {Q : RoseTree α → Prop} [DecidablePred Q]
    {y : NonemptyInterval ℕ} (hx : x ∈ t.spans P) (hy : y ∈ t.spans Q) :
    x ≤ y ∨ y ≤ x ∨ x.snd ≤ y.fst ∨ y.snd ≤ x.fst := by
  obtain ⟨p, s, hs, -, rfl⟩ := mem_spans.1 hx
  obtain ⟨q, u, hu, -, rfl⟩ := mem_spans.1 hy
  exact spanAt_le_or_le_or_snd_le_fst hs hu

@[simp] theorem _root_.NonemptyInterval.map_mk {α β : Type*} [Preorder α] [Preorder β]
    (f : α →o β) (x : α × α) (h : x.1 ≤ x.2) :
    NonemptyInterval.map f ⟨x, h⟩ = ⟨x.map f f, f.mono h⟩ := rfl

/-- Translation of the cuts of a frontier past `n` leaves. -/
def shift (n : ℕ) : ℕ →o ℕ := ⟨(n + ·), fun _ _ h ↦ Nat.add_le_add_left h n⟩

@[simp] theorem shift_apply (n i : ℕ) : shift n i = n + i := rfl

@[simp] theorem shift_zero : shift 0 = OrderHom.id := OrderHom.ext _ _ (funext Nat.zero_add)

@[simp] theorem shift_comp_shift (m n : ℕ) : (shift n).comp (shift m) = shift (n + m) :=
  OrderHom.ext _ _ (funext fun i ↦ (Nat.add_assoc n m i).symm)

variable (P) in
/-- The spans of a forest, each tree's shifted past the leaves of the trees before it. -/
def spansList : List (RoseTree α) → List (NonemptyInterval ℕ)
  | [] => []
  | c :: cs => c.spans P ++ (spansList cs).map (.map (shift c.numLeaves))

@[simp] theorem spansList_nil : spansList P ([] : List (RoseTree α)) = [] := rfl

@[simp] theorem spansList_cons (c : RoseTree α) (cs : List (RoseTree α)) :
    spansList P (c :: cs) = c.spans P ++ (spansList P cs).map (.map (shift c.numLeaves)) :=
  rfl

private theorem filterMap_verticesList (a : α) (cs : List (RoseTree α)) :
    (verticesList cs).filterMap (fun p ↦ (node a cs)[p]?.bind fun s ↦
      if P s then some ((node a cs).spanAt p s) else none) = spansList P cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [verticesList_cons, List.filterMap_append, List.filterMap_map, List.filterMap_map,
      spansList_cons, ← ih, List.map_filterMap]
    congr 1
    · exact List.filterMap_congr fun p _ ↦ by simp [spanAt, leafIndex_of_mul]
    refine List.filterMap_congr fun p hp ↦ ?_
    obtain ⟨j, q, rfl⟩ := exists_of_mul_of_mem_verticesList hp
    simp only [Function.comp_apply, GornAddress.succHead_of_mul, getElem?_of_mul, children_node,
      List.getElem?_cons_succ, spanAt, leafIndex_of_mul, List.take_succ_cons, List.map_cons,
      List.sum_cons]
    cases cs[j]?.bind (·[q]?) with
    | none => rfl
    | some s => by_cases hP : P s <;> simp [hP, NonemptyInterval.map, Nat.add_assoc]

/-- The spans of a node are its own, if it satisfies `P`, and those of its forest of
children. -/
@[simp] theorem spans_node (a : α) (cs : List (RoseTree α)) :
    (node a cs).spans P =
      (if P (node a cs) then [⟨(0, (node a cs).numLeaves), Nat.zero_le _⟩] else []) ++
        spansList P cs := by
  rw [spans, vertices_node, List.filterMap_cons, filterMap_verticesList]
  by_cases hP : P (node a cs) <;> simp [hP, spanAt]

theorem spansList_append (l₁ l₂ : List (RoseTree α)) :
    spansList P (l₁ ++ l₂) =
      spansList P l₁ ++ (spansList P l₂).map (.map (shift (l₁.map numLeaves).sum)) := by
  induction l₁ with
  | nil => simp [show NonemptyInterval.map (OrderHom.id : ℕ →o ℕ) = id from rfl]
  | cons c l ih => simp [ih]

theorem spansList_replicate (n : ℕ) (h : t.spans P = []) : spansList P (.replicate n t) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, h, ih]

end Spans

end RoseTree
