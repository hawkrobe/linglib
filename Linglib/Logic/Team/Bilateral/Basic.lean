module

public import Linglib.Logic.Bilattice.Product
public import Linglib.Logic.Team.Modality

/-!
# Bilateral team properties

A bilateral team logic gives a formula a support property and an anti-support property, a pair in
`TeamProperty α ⊙ TeamProperty α` whose negation `ᶜ` swaps the two. Conjunction intersects the
supports and takes the tensor disjunction of the anti-supports, and disjunction is its De Morgan
dual. A modality acts on the two coordinates by a pair of operations. A classical formula means
the flat pair of its truth, and each connective sends flat pairs to flat pairs.

## Main definitions

* `Team.conj`, `Team.disj`: bilateral conjunction and tensor disjunction.
* `Team.flatPair`: the pair of the flat properties of a property of points and of its negation.

## Main results

* `Team.compl_flatPair`, `Team.conj_flatPair`, `Team.disj_flatPair`: negation, conjunction and
  disjunction send flat pairs to flat pairs.
* `Team.map_poss_nec_flatPair`, `Team.map_possLax_necImage_flatPair`: so do the pairs of
  modalities.

## References

* [aloni-2022]
* [aloni-anttila-yang-2024]
-/

@[expose] public section

open scoped SetFamily Bilattice
open Bilattice.Product (map)

namespace Team

variable {α : Type*}

section Flat

variable (p : α → Prop) (R : α → Finset α)

/-- The flat pair of `p` is supported by the teams throughout which `p` holds and anti-supported
by those throughout which it fails. -/
def flatPair (p : α → Prop) : TeamProperty α ⊙ TeamProperty α :=
  .mk (flat p) (flat fun x ↦ ¬ p x)

@[simp] theorem pro_flatPair : (flatPair p).pro = flat p := rfl
@[simp] theorem con_flatPair : (flatPair p).con = flat fun x ↦ ¬ p x := rfl

theorem compl_flatPair : (flatPair p)ᶜ = flatPair fun x ↦ ¬ p x :=
  Bilattice.Product.ext rfl <| congrArg flat <| funext fun _ ↦ propext not_not.symm

theorem map_poss_nec_flatPair :
    (flatPair p).map (poss R) (nec R) = flatPair fun x ↦ ∃ y ∈ R x, p y :=
  Bilattice.Product.ext (poss_flat R p) <| (nec_flat R fun x ↦ ¬ p x).trans <| by
    simp only [con_flatPair, not_exists, not_and]

end Flat

variable [DecidableEq α] (A B : TeamProperty α ⊙ TeamProperty α) (p q : α → Prop)
  (R : α → Finset α)

/-- A team supports `A ∧ B` when it supports both, and anti-supports it when it splits into a part
anti-supporting each. -/
def conj (A B : TeamProperty α ⊙ TeamProperty α) : TeamProperty α ⊙ TeamProperty α :=
  .mk (A.pro ∩ B.pro) (A.con ⊻ B.con)

/-- Split disjunction `A ∨ B`, the De Morgan dual `¬(¬A ∧ ¬B)` of conjunction. -/
def disj (A B : TeamProperty α ⊙ TeamProperty α) : TeamProperty α ⊙ TeamProperty α :=
  (conj Aᶜ Bᶜ)ᶜ

@[simp] theorem pro_conj : (conj A B).pro = A.pro ∩ B.pro := rfl
@[simp] theorem con_conj : (conj A B).con = A.con ⊻ B.con := rfl
@[simp] theorem pro_disj : (disj A B).pro = A.pro ⊻ B.pro := rfl
@[simp] theorem con_disj : (disj A B).con = A.con ∩ B.con := rfl
@[simp] theorem compl_conj : (conj A B)ᶜ = disj Aᶜ Bᶜ := rfl
@[simp] theorem compl_disj : (disj A B)ᶜ = conj Aᶜ Bᶜ := rfl

theorem conj_flatPair : conj (flatPair p) (flatPair q) = flatPair fun x ↦ p x ∧ q x :=
  Bilattice.Product.ext (flat_inter p q) <|
    (flat_sups_flat (fun x ↦ ¬ p x) fun x ↦ ¬ q x).trans <| by
      simp only [con_flatPair, not_and_or]

theorem disj_flatPair : disj (flatPair p) (flatPair q) = flatPair fun x ↦ p x ∨ q x :=
  Bilattice.Product.ext (flat_sups_flat p q) <|
    (flat_inter (fun x ↦ ¬ p x) fun x ↦ ¬ q x).trans <| by simp only [con_flatPair, not_or]

theorem map_possLax_necImage_flatPair :
    (flatPair p).map (possLax R) (necImage R) = flatPair fun x ↦ ∃ y ∈ R x, p y :=
  Bilattice.Product.ext (possLax_flat R p) <| (necImage_flat R fun x ↦ ¬ p x).trans <| by
    simp only [con_flatPair, not_exists, not_and]

end Team
