module

public import Linglib.Logic.Propositional.Basic
public import Linglib.Logic.Truthmaker.Basic

/-!
# Formulas of propositional truthmaker semantics

The formulas of truthmaker semantics are the propositional formulas over conjunction and
disjunction. A formula has a classical truth value under a valuation of its letters in `Prop`, and
it expresses a bilateral proposition under a valuation `V` of its letters in `Set S ⊙ Set S`:
negation swaps verifiers and falsifiers, a conjunction is verified by the fusions of verifiers of
its conjuncts and falsified by the falsifiers of either, and dually for a disjunction.

The value of a proposition at a state commutes with the connectives, so the value of a formula at
a state is computed from the values of its letters there, in the four truth values. At a state
where each letter is false exactly when it is not true, that computation is the classical one.

## Main definitions

* `Truthmaker.Formula`: the formulas, `Propositional.Formula` over `Propositional.Junction`.
* `Truthmaker.Formula.Realize`: truth under a classical valuation.
* `Truthmaker.Formula.denote`: the bilateral proposition a formula expresses.

## Main results

* `Truthmaker.Formula.valueAt_denote`: the value of a formula at a state is computed from the
  values of its letters by complement, meet and join in the four truth values.
* `Truthmaker.Formula.mem_upperClosure_con_denote_iff`: a state at which each letter is false
  exactly when it is not true makes each formula false exactly when it does not make it true.
* `Truthmaker.Formula.mem_upperClosure_pro_denote_iff`: such a state makes a formula true exactly
  when the formula is realized by the valuation of the letters true at it.

## References

* [K. Fine, *A Theory of Truthmaker Content I: Conjunction, Disjunction and Negation*
  (2017)][fine-2017a]
* [N. D. Belnap, *A useful four-valued logic* (1977)][belnap-1977]
-/

@[expose] public section

open SetFamily
open scoped Bilattice
open Propositional (Junction)

namespace Truthmaker

/-- The formulas of propositional truthmaker semantics, built from sentence letters by negation,
conjunction and disjunction. -/
abbrev Formula (A : Type*) := Propositional.Formula Junction A

/-- Conjunction and disjunction of bilateral propositions, indexed by the connective. -/
def junction {S : Type*} [SemilatticeSup S] :
    Junction → Set S ⊙ Set S → Set S ⊙ Set S → Set S ⊙ Set S
  | .conj => conj
  | .disj => disj

namespace Formula

variable {A S : Type*}

/-- A sentence letter. -/
@[match_pattern] abbrev atom (a : A) : Formula A := Propositional.Formula.atom a

/-- The negation of a formula. -/
@[match_pattern] abbrev neg (φ : Formula A) : Formula A := Propositional.Formula.neg φ

/-- The conjunction of two formulas. -/
@[match_pattern] abbrev conj (φ ψ : Formula A) : Formula A := .bin .conj φ ψ

/-- The disjunction of two formulas. -/
@[match_pattern] abbrev disj (φ ψ : Formula A) : Formula A := .bin .disj φ ψ

/-- A formula is realized by a valuation when the classical truth tables make it true. -/
def Realize (v : A → Prop) (φ : Formula A) : Prop :=
  φ.value v

@[simp] theorem realize_atom (v : A → Prop) (a : A) : (atom a).Realize v ↔ v a := Iff.rfl

@[simp] theorem realize_neg (v : A → Prop) (φ : Formula A) :
    (neg φ).Realize v ↔ ¬ φ.Realize v := Iff.rfl

@[simp] theorem realize_conj (v : A → Prop) (φ ψ : Formula A) :
    (conj φ ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := Iff.rfl

@[simp] theorem realize_disj (v : A → Prop) (φ ψ : Formula A) :
    (disj φ ψ).Realize v ↔ φ.Realize v ∨ ψ.Realize v := Iff.rfl

variable [SemilatticeSup S] {V : A → Set S ⊙ Set S}

/-- The bilateral proposition a formula expresses when `V` assigns one to each sentence letter. -/
def denote (V : A → Set S ⊙ Set S) (φ : Formula A) : Set S ⊙ Set S :=
  φ.lift (·ᶜ) junction V

@[simp] theorem denote_atom (V : A → Set S ⊙ Set S) (a : A) : (atom a).denote V = V a := rfl

@[simp] theorem denote_neg (V : A → Set S ⊙ Set S) (φ : Formula A) :
    (neg φ).denote V = (φ.denote V)ᶜ := rfl

@[simp] theorem denote_conj (V : A → Set S ⊙ Set S) (φ ψ : Formula A) :
    (conj φ ψ).denote V = Truthmaker.conj (φ.denote V) (ψ.denote V) := rfl

@[simp] theorem denote_disj (V : A → Set S ⊙ Set S) (φ ψ : Formula A) :
    (disj φ ψ).denote V = Truthmaker.disj (φ.denote V) (ψ.denote V) := rfl

/-- The value of a formula at a state is computed from the values of its letters there by the
operations of the truth order. -/
theorem valueAt_denote (w : S) (V : A → Set S ⊙ Set S) (φ : Formula A) :
    valueAt w (φ.denote V) = φ.value fun a ↦ valueAt w (V a) :=
  Propositional.Formula.map_lift (valueAt w) (valueAt_compl w)
    (fun b ↦ by cases b <;> [exact valueAt_conj w; exact valueAt_disj w]) V φ

/-- At a state where the value of each letter is the exact pair of a truth value, the value of a
formula is the exact pair of its classical truth value. -/
theorem valueAt_denote_eq_mkExact {w : S} {v : A → Prop}
    (h : ∀ a, valueAt w (V a) = Bilattice.Product.mkExact (v a)) (φ : Formula A) :
    valueAt w (φ.denote V) = Bilattice.Product.mkExact (φ.Realize v) := by
  rw [valueAt_denote, funext h, Realize]
  exact (Propositional.Formula.map_value v Bilattice.Product.mkExact
    Bilattice.Product.mkExact_compl Bilattice.Product.mkExact_inf Bilattice.Product.mkExact_sup
    φ).symm

/-- A state that contains a falsifier of each letter exactly when it contains no verifier of it
contains a verifier of a formula exactly when the formula is realized by the valuation making a
letter true when the state contains one of its verifiers. -/
theorem mem_upperClosure_pro_denote_iff {w : S}
    (h : ∀ a, w ∈ upperClosure (V a).con ↔ w ∉ upperClosure (V a).pro) (φ : Formula A) :
    w ∈ upperClosure (φ.denote V).pro ↔ φ.Realize fun a ↦ w ∈ upperClosure (V a).pro :=
  iff_of_eq (congrArg Bilattice.Product.pro
    (valueAt_denote_eq_mkExact (fun a ↦ Bilattice.Product.ext rfl (propext (h a))) φ))

/-- A state that contains a falsifier of each letter exactly when it contains no verifier of it
contains a falsifier of a formula exactly when it contains no verifier of it. -/
theorem mem_upperClosure_con_denote_iff {w : S}
    (h : ∀ a, w ∈ upperClosure (V a).con ↔ w ∉ upperClosure (V a).pro) (φ : Formula A) :
    w ∈ upperClosure (φ.denote V).con ↔ w ∉ upperClosure (φ.denote V).pro :=
  (iff_of_eq (congrArg Bilattice.Product.con
    (valueAt_denote_eq_mkExact (fun a ↦ Bilattice.Product.ext rfl (propext (h a))) φ))).trans
    (mem_upperClosure_pro_denote_iff h φ).not.symm

end Formula

end Truthmaker
