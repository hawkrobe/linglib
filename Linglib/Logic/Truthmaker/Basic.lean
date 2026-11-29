module

public import Linglib.Core.Data.Set.Sups
public import Linglib.Logic.Bilattice.Product

/-!
# Truthmaker propositions

States are ordered by parthood `≤`, with fusion as join `⊔`. A state exactly verifies a proposition
when it is wholly relevant to its truth, and inexactly verifies it when it contains an exact
verifier. A unilateral proposition is the set of its exact verifiers, a `Set S`, and its inexact
verifiers are the members of its `upperClosure`.

A bilateral proposition pairs a set of verifiers with a set of falsifiers. It is an element of the
product bilattice `Set S ⊙ Set S`, with the verifiers as its `pro` and the falsifiers as its `con`
coordinate. Negation is the swap `ᶜ` of the two coordinates, conjunction fuses verifiers and pools
falsifiers, `conj A B = mk (A.pro ⊻ B.pro) (A.con ∪ B.con)`, and disjunction pools verifiers and
fuses falsifiers.

A proposition is true at a state that contains one of its verifiers and false at a state that
contains one of its falsifiers. The value of a proposition at a state records both, so it is one of
four truth values: true, false, neither or both. The value of a negation, a conjunction and a
disjunction is the complement, the meet and the join of the values in the truth order.

The rest of the directory builds on this file in the following order: `Formula` evaluates formulas,
`Possibility` adds possible states and worlds, `Exclusion` derives the possible states from a
relation of exclusion, `Containment` develops Fine's theory of content, and `Canonical` is the
model whose states are sets of literals.

## Main definitions

* `Truthmaker.conj`, `Truthmaker.disj`: conjunction and disjunction of bilateral propositions.
* `Truthmaker.valueAt`: the truth value of a proposition at a state.

## Main results

* `Truthmaker.valueAt_compl`, `Truthmaker.valueAt_conj`, `Truthmaker.valueAt_disj`: the value at a
  state commutes with the connectives.

## Implementation notes

Fine defines conjunction only between propositions with a verifier and disjunction only between
propositions with a falsifier. Here both are total.

## References

* [K. Fine, *A Theory of Truthmaker Content I: Conjunction, Disjunction and Negation*
  (2017)][fine-2017a]
* [K. Fine, *Truthmaker Semantics* (2017)][fine-2017]
* [N. D. Belnap, *A useful four-valued logic* (1977)][belnap-1977]
-/

@[expose] public section

open SetFamily
open scoped Bilattice
open Bilattice.Product (mk)

namespace Truthmaker

variable {S : Type*} [SemilatticeSup S] {A B : Set S ⊙ Set S}

/-- The conjunction of `A` and `B` is verified by the fusion of a verifier of each and falsified
by a falsifier of either. -/
def conj (A B : Set S ⊙ Set S) : Set S ⊙ Set S :=
  mk (A.pro ⊻ B.pro) (A.con ∪ B.con)

/-- The disjunction of `A` and `B`, the De Morgan dual `¬(¬A ∧ ¬B)` of conjunction, is verified
by a verifier of either and falsified by the fusion of a falsifier of each. -/
def disj (A B : Set S ⊙ Set S) : Set S ⊙ Set S :=
  (conj Aᶜ Bᶜ)ᶜ

@[simp] theorem pro_conj (A B : Set S ⊙ Set S) : (conj A B).pro = A.pro ⊻ B.pro := rfl

@[simp] theorem con_conj (A B : Set S ⊙ Set S) : (conj A B).con = A.con ∪ B.con := rfl

@[simp] theorem pro_disj (A B : Set S ⊙ Set S) : (disj A B).pro = A.pro ∪ B.pro := rfl

@[simp] theorem con_disj (A B : Set S ⊙ Set S) : (disj A B).con = A.con ⊻ B.con := rfl

@[simp] theorem compl_conj (A B : Set S ⊙ Set S) : (conj A B)ᶜ = disj Aᶜ Bᶜ := rfl

@[simp] theorem compl_disj (A B : Set S ⊙ Set S) : (disj A B)ᶜ = conj Aᶜ Bᶜ := rfl

/-- The value of a proposition at a state records whether the state contains a verifier and whether
it contains a falsifier. -/
def valueAt (w : S) (A : Set S ⊙ Set S) : Prop ⊙ Prop :=
  mk (w ∈ upperClosure A.pro) (w ∈ upperClosure A.con)

@[simp] theorem valueAt_compl (w : S) (A : Set S ⊙ Set S) : valueAt w Aᶜ = (valueAt w A)ᶜ :=
  rfl

@[simp] theorem valueAt_conj (w : S) (A B : Set S ⊙ Set S) :
    valueAt w (conj A B) = valueAt w A ⊓ valueAt w B := by
  ext <;> simp [valueAt, upperClosure_sups, upperClosure_union]

@[simp] theorem valueAt_disj (w : S) (A B : Set S ⊙ Set S) :
    valueAt w (disj A B) = valueAt w A ⊔ valueAt w B := by
  ext <;> simp [valueAt, upperClosure_sups, upperClosure_union]

end Truthmaker
