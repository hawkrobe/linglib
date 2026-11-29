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

* `Truthmaker.Formula.lift`: the value of a formula in a type with the three operations.
* `Truthmaker.Formula.Realize`: truth under a classical valuation.
* `Truthmaker.Formula.denote`: the bilateral proposition a formula expresses.

## Main results

* `Truthmaker.Formula.map_lift`: a map that commutes with the operations commutes with `lift`.
* `Truthmaker.Formula.valueAt_denote`: the value of a formula at a state is computed from the
  values of its letters by complement, meet and join in the four truth values.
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

variable {A S β γ : Type*}

/-- The value of a formula in a type with a negation, a conjunction and a disjunction, given the
values of the sentence letters. -/
def lift (atom : A → β) (neg : β → β) (conj disj : β → β → β) : Formula A → β
  | .atom a => atom a
  | .neg φ => neg (φ.lift atom neg conj disj)
  | .conj φ ψ => conj (φ.lift atom neg conj disj) (ψ.lift atom neg conj disj)
  | .disj φ ψ => disj (φ.lift atom neg conj disj) (ψ.lift atom neg conj disj)

/-- A map that commutes with the three operations commutes with the value of a formula. -/
theorem map_lift (h : β → γ) {atom : A → β} {neg : β → β} {conj disj : β → β → β}
    {neg' : γ → γ} {conj' disj' : γ → γ → γ} (hneg : ∀ x, h (neg x) = neg' (h x))
    (hconj : ∀ x y, h (conj x y) = conj' (h x) (h y))
    (hdisj : ∀ x y, h (disj x y) = disj' (h x) (h y)) (φ : Formula A) :
    h (φ.lift atom neg conj disj) = φ.lift (fun a ↦ h (atom a)) neg' conj' disj' := by
  induction φ with
  | atom a => rfl
  | neg φ ih => rw [lift, hneg, ih, lift]
  | conj φ ψ ihφ ihψ => rw [lift, hconj, ihφ, ihψ, lift]
  | disj φ ψ ihφ ihψ => rw [lift, hdisj, ihφ, ihψ, lift]

/-- A formula is realized by a valuation when the classical truth tables make it true. -/
def Realize (v : A → Prop) (φ : Formula A) : Prop :=
  φ.lift v Not And Or

@[simp] theorem realize_atom (v : A → Prop) (a : A) : (atom a).Realize v ↔ v a := Iff.rfl

@[simp] theorem realize_neg (v : A → Prop) (φ : Formula A) :
    (neg φ).Realize v ↔ ¬ φ.Realize v := Iff.rfl

@[simp] theorem realize_conj (v : A → Prop) (φ ψ : Formula A) :
    (conj φ ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := Iff.rfl

@[simp] theorem realize_disj (v : A → Prop) (φ ψ : Formula A) :
    (disj φ ψ).Realize v ↔ φ.Realize v ∨ ψ.Realize v := Iff.rfl

variable [SemilatticeSup S] {V : A → Set S ⊙ Set S} {P : LowerSet S}

/-- The bilateral proposition a formula expresses when `V` assigns one to each sentence letter. -/
def denote (V : A → Set S ⊙ Set S) (φ : Formula A) : Set S ⊙ Set S :=
  φ.lift V (·ᶜ) Truthmaker.conj Truthmaker.disj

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

/-- The value of a formula at a state is computed from the values of its letters there by the
operations of the truth order. -/
theorem valueAt_denote (w : S) (V : A → Set S ⊙ Set S) (φ : Formula A) :
    valueAt w (φ.denote V) = φ.lift (fun a ↦ valueAt w (V a)) (·ᶜ) (· ⊓ ·) (· ⊔ ·) :=
  map_lift (valueAt w) (valueAt_compl w) (valueAt_conj w) (valueAt_disj w) φ

/-- At a state that contains a falsifier of each letter exactly when it contains no verifier of it,
the value of a formula is the exact pair of its classical truth value. -/
theorem valueAt_denote_eq_mkExact {w : S}
    (h : ∀ a, w ∈ upperClosure (V a).con ↔ w ∉ upperClosure (V a).pro) (φ : Formula A) :
    valueAt w (φ.denote V) =
      Bilattice.Product.mkExact (φ.Realize fun a ↦ w ∈ upperClosure (V a).pro) := by
  rw [valueAt_denote]
  refine .trans ?_ (map_lift Bilattice.Product.mkExact (neg := Not) (conj := And) (disj := Or)
    (neg' := (·ᶜ)) (conj' := (· ⊓ ·)) (disj' := (· ⊔ ·)) Bilattice.Product.mkExact_compl
    Bilattice.Product.mkExact_inf Bilattice.Product.mkExact_sup φ).symm
  exact congrArg (fun v ↦ φ.lift v _ _ _) (funext fun a ↦ Bilattice.Product.ext rfl (propext (h a)))

/-- A state that contains a falsifier of each letter exactly when it contains no verifier of it
contains a verifier of a formula exactly when the formula is realized by the valuation making a
letter true when the state contains one of its verifiers. -/
theorem mem_upperClosure_pro_denote_iff {w : S}
    (h : ∀ a, w ∈ upperClosure (V a).con ↔ w ∉ upperClosure (V a).pro) (φ : Formula A) :
    w ∈ upperClosure (φ.denote V).pro ↔ φ.Realize fun a ↦ w ∈ upperClosure (V a).pro :=
  iff_of_eq (congrArg Bilattice.Product.pro (valueAt_denote_eq_mkExact h φ))

/-- A state that contains a falsifier of each letter exactly when it contains no verifier of it
contains a falsifier of a formula exactly when it contains no verifier of it. -/
theorem mem_upperClosure_con_denote_iff {w : S}
    (h : ∀ a, w ∈ upperClosure (V a).con ↔ w ∉ upperClosure (V a).pro) (φ : Formula A) :
    w ∈ upperClosure (φ.denote V).con ↔ w ∉ upperClosure (φ.denote V).pro :=
  (iff_of_eq (congrArg Bilattice.Product.con (valueAt_denote_eq_mkExact h φ))).trans
    (mem_upperClosure_pro_denote_iff h φ).not.symm

end Formula

end Truthmaker
