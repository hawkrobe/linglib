/-
Copyright (c) 2026 The Linglib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linglib contributors
-/
module

public import Linglib.Core.Data.RoseTree.Get

/-!
# Replacement at an address of a rose tree

`t.replaceAt p new` puts `new` in place of the subtree of `t` at the address `p`. The subtree at
an address neither above nor below `p` is unchanged, the subtree at an address above `p` has the
replacement made inside it, and the replacement trades the nodes of the old subtree for those of
the new. Its effect on the frontier is in `RoseTree/Span.lean`.

## Main definitions

* `RoseTree.replaceAt`: replacement of the subtree at an address.

## Main results

* `RoseTree.getElem?_replaceAt_of_incomp`: subtrees at incomparable addresses are unchanged.
* `RoseTree.getElem?_replaceAt_mul`: below the replaced address the subtrees are those of the
  replacement.
* `RoseTree.numNodes_replaceAt`: the node count of the result.
-/

@[expose] public section

namespace RoseTree

variable {α : Type*}

/-- Replace the subtree at a Gorn address; an address outside the tree leaves it unchanged. -/
def replaceAt (t : RoseTree α) (p : GornAddress) (new : RoseTree α) : RoseTree α :=
  go new t p.toList
where
  /-- Replacement along a list of daughter indices. -/
  go (new : RoseTree α) : RoseTree α → List ℕ → RoseTree α
  | _, [] => new
  | node a cs, i :: p => node a (cs.modify i (go new · p))

@[simp] theorem replaceAt_one (t new : RoseTree α) : t.replaceAt 1 new = new := by
  cases t; rfl

theorem replaceAt_of_mul (a : α) (cs : List (RoseTree α)) (i : ℕ) (p : GornAddress)
    (new : RoseTree α) :
    (node a cs).replaceAt (.of i * p) new = node a (cs.modify i (·.replaceAt p new)) := rfl

theorem replaceAt_of (a : α) (cs : List (RoseTree α)) (i : ℕ) (new : RoseTree α) :
    (node a cs).replaceAt (.of i) new = node a (cs.modify i fun _ ↦ new) := by
  simpa using replaceAt_of_mul a cs i 1 new

@[simp] theorem children_replaceAt_of_mul (t : RoseTree α) (i : ℕ) (p : GornAddress)
    (new : RoseTree α) :
    (t.replaceAt (.of i * p) new).children = t.children.modify i (·.replaceAt p new) := by
  cases t; rfl

@[simp] theorem value_replaceAt_of_mul (t : RoseTree α) (i : ℕ) (p : GornAddress)
    (new : RoseTree α) : (t.replaceAt (.of i * p) new).value = t.value := by
  cases t; rfl

theorem value_replaceAt {t s : RoseTree α} {p : GornAddress} (h : t[p]? = some s)
    {new : RoseTree α} (hv : new.value = s.value) : (t.replaceAt p new).value = t.value := by
  induction p with
  | one => rw [replaceAt_one, hv, Option.some.inj h]
  | of_mul i p => exact value_replaceAt_of_mul t i p new

theorem replaceAt_of_mul_of_getElem? {t c : RoseTree α} {i : ℕ} (hc : t.children[i]? = some c)
    (p : GornAddress) (new : RoseTree α) :
    t.replaceAt (.of i * p) new = node t.value (t.children.set i (c.replaceAt p new)) := by
  cases t with
  | node a cs =>
    have : Inhabited (RoseTree α) := ⟨c⟩
    rw [children_node] at hc
    rw [replaceAt_of_mul, List.modify_eq_set, hc, Option.getD_some, value_node, children_node]

/-- Away from the replaced address, at an address neither above nor below it, the subtree is
unchanged. -/
theorem getElem?_replaceAt_of_incomp {t new : RoseTree α} {p q : GornAddress} (hpq : ¬ p ≤ q)
    (hqp : ¬ q ≤ p) : (t.replaceAt p new)[q]? = t[q]? := by
  induction p generalizing t q with
  | one => exact absurd bot_le hpq
  | of_mul i p ih =>
    obtain rfl | ⟨j, q, rfl⟩ := q.eq_one_or_exists_of_mul
    · exact absurd bot_le hqp
    obtain ⟨a, cs⟩ := t
    obtain rfl | hij := eq_or_ne i j
    · have h (t : RoseTree α) : (t.replaceAt p new)[q]? = t[q]? :=
        ih (fun h ↦ hpq (GornAddress.of_mul_le_of_mul.2 ⟨rfl, h⟩))
          (fun h ↦ hqp (GornAddress.of_mul_le_of_mul.2 ⟨rfl, h⟩))
      cases hc : cs[i]? <;> simp [replaceAt_of_mul, hc, h]
    · simp [replaceAt_of_mul, hij]

/-- At an address above the replaced one, the subtree has the replacement inside it. -/
theorem getElem?_replaceAt_mul_left {t new : RoseTree α} (q r : GornAddress) :
    (t.replaceAt (q * r) new)[q]? = t[q]?.map (·.replaceAt r new) := by
  induction q generalizing t with
  | one => simp
  | of_mul j q ih =>
    obtain ⟨a, cs⟩ := t
    cases hc : cs[j]? <;> simp [mul_assoc, replaceAt_of_mul, hc, ih]

/-- Below the replaced address the subtrees are those of the replacement. -/
theorem getElem?_replaceAt_mul {t new : RoseTree α} {p : GornAddress} (hp : t[p]?.isSome)
    (q : GornAddress) : (t.replaceAt p new)[p * q]? = new[q]? := by
  have h := getElem?_replaceAt_mul_left (t := t) (new := new) p 1
  rw [mul_one] at h
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hp
  simp [getElem?_mul, h, hs]

/-- Replacing the subtree `s` at an address by `new` trades the nodes of `s` for those of `new`. -/
theorem numNodes_replaceAt {t s : RoseTree α} {p : GornAddress} (h : t[p]? = some s)
    (new : RoseTree α) :
    (t.replaceAt p new).numNodes + s.numNodes = t.numNodes + new.numNodes := by
  induction p generalizing t with
  | one => rw [replaceAt_one, Option.some.inj h, Nat.add_comm]
  | of_mul i p ih =>
    obtain ⟨a, cs⟩ := t
    obtain ⟨c, hc, hcs⟩ := getElem?_of_mul_eq_some_iff.mp h
    rw [children_node] at hc
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    have := ih hcs
    rw [replaceAt_of_mul, List.modify_eq_take_cons_drop hi]
    conv_rhs => rw [← List.take_append_drop i cs, List.drop_eq_getElem_cons hi]
    simp only [numNodes_node, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega

/-- Replacing a subtree by a strictly smaller one shrinks the tree. -/
theorem numNodes_replaceAt_lt {t s : RoseTree α} {p : GornAddress} (h : t[p]? = some s)
    {new : RoseTree α} (hlt : new.numNodes < s.numNodes) :
    (t.replaceAt p new).numNodes < t.numNodes := by
  have := numNodes_replaceAt h new
  omega

end RoseTree
