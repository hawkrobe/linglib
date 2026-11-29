module

public import Linglib.Logic.Truthmaker.Bilateral

/-!
# Formulas of propositional truthmaker semantics

Formulas are built from sentence letters by negation, conjunction and disjunction. A valuation `V`
assigns each letter a bilateral proposition, and `φ.denote V` extends it to formulas by the
propositional operations: negation swaps verifiers and falsifiers, a conjunction is verified by the
fusions of verifiers of its conjuncts and falsified by the falsifiers of either, and dually for a
disjunction. A formula is true at a state that contains one of its verifiers and false at a state
that contains one of its falsifiers.

## Main definitions

* `Truthmaker.Formula.Realize`: truth under a classical valuation.
* `Truthmaker.Formula.denote`: the bilateral proposition a formula expresses.

## Main results

* `Truthmaker.Formula.exclusive_denote`: formulas over letters exclusive under a symmetric
  monotone incompatibility relation are exclusive under it.
* `Truthmaker.Formula.exhaustive_denote`: formulas over exhaustive letters are exhaustive.
* `Truthmaker.Formula.mem_upperClosure_con_denote_iff`: a state at which each letter is false
  exactly when it is not true makes each formula false exactly when it does not make it true.
* `Truthmaker.Formula.mem_upperClosure_pro_denote_iff`: such a state makes a formula true exactly
  when the formula is realized by the valuation of the letters true at it.

## References

* [K. Fine, *A Theory of Truthmaker Content I: Conjunction, Disjunction and Negation*
  (2017)][fine-2017a]
-/

@[expose] public section

open SetFamily
open scoped Bilattice

namespace Truthmaker

/-- The formulas of a propositional language over sentence letters `A`. -/
inductive Formula (A : Type*)
  | atom (a : A)
  | neg (φ : Formula A)
  | conj (φ ψ : Formula A)
  | disj (φ ψ : Formula A)

namespace Formula

variable {A S : Type*}

/-- A formula is realized by a valuation when the classical truth tables make it true. -/
def Realize (v : A → Prop) : Formula A → Prop
  | atom a => v a
  | neg φ => ¬ φ.Realize v
  | conj φ ψ => φ.Realize v ∧ ψ.Realize v
  | disj φ ψ => φ.Realize v ∨ ψ.Realize v

@[simp] theorem realize_atom (v : A → Prop) (a : A) : (atom a).Realize v ↔ v a := Iff.rfl

@[simp] theorem realize_neg (v : A → Prop) (φ : Formula A) :
    (neg φ).Realize v ↔ ¬ φ.Realize v := Iff.rfl

@[simp] theorem realize_conj (v : A → Prop) (φ ψ : Formula A) :
    (conj φ ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := Iff.rfl

@[simp] theorem realize_disj (v : A → Prop) (φ ψ : Formula A) :
    (disj φ ψ).Realize v ↔ φ.Realize v ∨ ψ.Realize v := Iff.rfl

variable [SemilatticeSup S] {V : A → Set S ⊙ Set S} {P : LowerSet S}

/-- The bilateral proposition a formula expresses when `V` assigns one to each sentence letter. -/
def denote (V : A → Set S ⊙ Set S) : Formula A → Set S ⊙ Set S
  | atom a => V a
  | neg φ => (φ.denote V)ᶜ
  | conj φ ψ => Truthmaker.conj (φ.denote V) (ψ.denote V)
  | disj φ ψ => Truthmaker.disj (φ.denote V) (ψ.denote V)

@[simp] theorem denote_atom (V : A → Set S ⊙ Set S) (a : A) : (atom a).denote V = V a := rfl

@[simp] theorem denote_neg (V : A → Set S ⊙ Set S) (φ : Formula A) :
    (neg φ).denote V = (φ.denote V)ᶜ := rfl

@[simp] theorem denote_conj (V : A → Set S ⊙ Set S) (φ ψ : Formula A) :
    (conj φ ψ).denote V = Truthmaker.conj (φ.denote V) (ψ.denote V) := rfl

@[simp] theorem denote_disj (V : A → Set S ⊙ Set S) (φ ψ : Formula A) :
    (disj φ ψ).denote V = Truthmaker.disj (φ.denote V) (ψ.denote V) := rfl

theorem exclusive_denote {r : S → S → Prop} [Std.Symm r] (hr : Monotone r)
    (hV : ∀ a, Exclusive r (V a)) (φ : Formula A) : Exclusive r (φ.denote V) := by
  induction φ with
  | atom a => exact hV a
  | neg φ ih => exact ih.compl
  | conj φ ψ ihφ ihψ => exact ihφ.conj hr ihψ
  | disj φ ψ ihφ ihψ => exact ihφ.disj hr ihψ

theorem exhaustive_denote (hV : ∀ a, Exhaustive P (V a)) (φ : Formula A) :
    Exhaustive P (φ.denote V) := by
  induction φ with
  | atom a => exact hV a
  | neg φ ih => exact ih.compl
  | conj φ ψ ihφ ihψ => exact ihφ.conj ihψ
  | disj φ ψ ihφ ihψ => exact ihφ.disj ihψ

/-- A state that contains a falsifier of each letter exactly when it contains no verifier of it
contains a falsifier of a formula exactly when it contains no verifier of it. -/
theorem mem_upperClosure_con_denote_iff {w : S}
    (h : ∀ a, w ∈ upperClosure (V a).con ↔ w ∉ upperClosure (V a).pro) (φ : Formula A) :
    w ∈ upperClosure (φ.denote V).con ↔ w ∉ upperClosure (φ.denote V).pro := by
  induction φ with
  | atom a => exact h a
  | neg φ ih => exact iff_not_comm.1 ih
  | conj φ ψ ihφ ihψ =>
    rw [denote_conj, con_conj, pro_conj, upperClosure_union, upperClosure_sups,
      UpperSet.mem_inf_iff, UpperSet.mem_sup_iff, ihφ, ihψ, not_and_or]
  | disj φ ψ ihφ ihψ =>
    rw [denote_disj, con_disj, pro_disj, upperClosure_union, upperClosure_sups,
      UpperSet.mem_inf_iff, UpperSet.mem_sup_iff, ihφ, ihψ, not_or]

/-- A state that contains a falsifier of each letter exactly when it contains no verifier of it
contains a verifier of a formula exactly when the formula is realized by the valuation making a
letter true when the state contains one of its verifiers. -/
theorem mem_upperClosure_pro_denote_iff {w : S}
    (h : ∀ a, w ∈ upperClosure (V a).con ↔ w ∉ upperClosure (V a).pro) (φ : Formula A) :
    w ∈ upperClosure (φ.denote V).pro ↔ φ.Realize fun a ↦ w ∈ upperClosure (V a).pro := by
  induction φ with
  | atom a => rfl
  | neg φ ih =>
    rw [denote_neg, Bilattice.Product.pro_compl, mem_upperClosure_con_denote_iff h, ih,
      realize_neg]
  | conj φ ψ ihφ ihψ =>
    rw [denote_conj, pro_conj, upperClosure_sups, UpperSet.mem_sup_iff, ihφ, ihψ, realize_conj]
  | disj φ ψ ihφ ihψ =>
    rw [denote_disj, pro_disj, upperClosure_union, UpperSet.mem_inf_iff, ihφ, ihψ, realize_disj]

end Formula

end Truthmaker
