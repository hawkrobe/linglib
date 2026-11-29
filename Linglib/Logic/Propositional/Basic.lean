/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Insert
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.DeriveFintype

/-!
# Propositional formulas

`Propositional.Formula B A` is the language built from the sentence letters `A` by negation and
by one binary connective for each member of `B`. Given a type `β` with a negation and a binary
operation for each connective, and a value in `β` for each letter, `Formula.lift` computes the
value of a formula by recursion. A map between two such types that commutes with the operations
commutes with the values of all formulas.

Two choices of `B` are used here. `Junction` has conjunction and disjunction, and a formula over
it has a value in any type with a complement, a meet and a join. `Connective` adds the
conditional, and a formula over it has a classical truth value.

## Main definitions

* `Propositional.Formula`: formulas over binary connectives `B` and letters `A`, with the value
  `Propositional.Formula.lift` of a formula and its letters `Propositional.Formula.atoms`.
* `Propositional.Junction`: conjunction and disjunction, with the value
  `Propositional.Formula.value` of a formula under `ᶜ`, `⊓` and `⊔`.
* `Propositional.Connective`: conjunction, disjunction and the conditional, with the classical
  evaluation `Propositional.Formula.evalBool`.

## Main results

* `Propositional.Formula.map_lift`: a map that commutes with the operations commutes with `lift`.
* `Propositional.Formula.map_value`: a map that preserves `ᶜ`, `⊓` and `⊔` preserves `value`.

## Implementation notes

The operations are arguments of `lift` and not a typeclass on `β`, since one carrier has several
algebras here: the three truth values carry five tables of connectives, and conjunction of
truthmaker propositions is not the meet of their lattice. A formula is not a term of a
`FirstOrder.Language`, whose arguments are functions out of `Fin n` that neither pattern matching
nor `cases` can decompose.
-/

@[expose] public section

namespace Propositional

/-- Formulas over the binary connectives `B` and the sentence letters `A`. -/
inductive Formula (B A : Type*) where
  /-- A sentence letter. -/
  | atom (a : A) : Formula B A
  /-- The negation of a formula. -/
  | neg (φ : Formula B A) : Formula B A
  /-- The binary connective `b` applied to two formulas. -/
  | bin (b : B) (φ ψ : Formula B A) : Formula B A
  deriving DecidableEq

namespace Formula

variable {B A β γ : Type*}

/-- The value of a formula in a type with a negation and a binary operation for each connective,
given the values of the sentence letters. -/
def lift (neg : β → β) (bin : B → β → β → β) (v : A → β) : Formula B A → β
  | .atom a => v a
  | .neg φ => neg (φ.lift neg bin v)
  | .bin b φ ψ => bin b (φ.lift neg bin v) (ψ.lift neg bin v)

section Lift

variable (neg : β → β) (bin : B → β → β → β) (v : A → β)

@[simp] theorem lift_atom (a : A) : (atom a : Formula B A).lift neg bin v = v a := rfl

@[simp] theorem lift_neg (φ : Formula B A) : φ.neg.lift neg bin v = neg (φ.lift neg bin v) := rfl

@[simp] theorem lift_bin (b : B) (φ ψ : Formula B A) :
    (Formula.bin b φ ψ).lift neg bin v = bin b (φ.lift neg bin v) (ψ.lift neg bin v) := rfl

end Lift

/-- A map that commutes with the operations commutes with the value of a formula. -/
theorem map_lift (h : β → γ) {neg : β → β} {bin : B → β → β → β} {neg' : γ → γ}
    {bin' : B → γ → γ → γ} (hneg : ∀ x, h (neg x) = neg' (h x))
    (hbin : ∀ b x y, h (bin b x y) = bin' b (h x) (h y)) (v : A → β) (φ : Formula B A) :
    h (φ.lift neg bin v) = φ.lift neg' bin' fun a ↦ h (v a) := by
  induction φ with
  | atom a => rfl
  | neg φ ih => rw [lift_neg, hneg, ih, lift_neg]
  | bin b φ ψ ihφ ihψ => rw [lift_bin, hbin, ihφ, ihψ, lift_bin]

/-- The sentence letters that occur in a formula. -/
def atoms : Formula B A → Set A :=
  lift id (fun _ s t ↦ s ∪ t) fun a ↦ {a}

@[simp] theorem atoms_atom (a : A) : (atom a : Formula B A).atoms = {a} := rfl

@[simp] theorem atoms_neg (φ : Formula B A) : φ.neg.atoms = φ.atoms := rfl

@[simp] theorem atoms_bin (b : B) (φ ψ : Formula B A) :
    (Formula.bin b φ ψ).atoms = φ.atoms ∪ ψ.atoms := rfl

end Formula

/-! ### Conjunction and disjunction -/

/-- The binary connectives conjunction and disjunction. -/
inductive Junction
  | conj
  | disj
  deriving DecidableEq

/-- Conjunction as the meet and disjunction as the join of a type that has them. -/
def Junction.lattice {D : Type*} [Min D] [Max D] : Junction → D → D → D
  | .conj => (· ⊓ ·)
  | .disj => (· ⊔ ·)

namespace Formula

variable {A D D' : Type*}

/-- The value of a formula in a type with a complement, a meet and a join. -/
def value [Compl D] [Min D] [Max D] (v : A → D) (φ : Formula Junction A) : D :=
  φ.lift (·ᶜ) Junction.lattice v

section Value

variable [Compl D] [Min D] [Max D] (v : A → D)

@[simp] theorem value_atom (a : A) : (atom a : Formula Junction A).value v = v a := rfl

@[simp] theorem value_neg (φ : Formula Junction A) : φ.neg.value v = (φ.value v)ᶜ := rfl

@[simp] theorem value_conj (φ ψ : Formula Junction A) :
    (Formula.bin .conj φ ψ).value v = φ.value v ⊓ ψ.value v := rfl

@[simp] theorem value_disj (φ ψ : Formula Junction A) :
    (Formula.bin .disj φ ψ).value v = φ.value v ⊔ ψ.value v := rfl

/-- A map that preserves complement, meet and join preserves the value of a formula. -/
theorem map_value [Compl D'] [Min D'] [Max D'] (h : D → D') (hcompl : ∀ x, h xᶜ = (h x)ᶜ)
    (hinf : ∀ x y, h (x ⊓ y) = h x ⊓ h y) (hsup : ∀ x y, h (x ⊔ y) = h x ⊔ h y)
    (φ : Formula Junction A) : h (φ.value v) = φ.value fun a ↦ h (v a) :=
  map_lift h hcompl (fun b ↦ by cases b <;> [exact hinf; exact hsup]) v φ

end Value

end Formula

/-! ### The conditional -/

/-- The binary connectives conjunction, disjunction and the conditional. -/
inductive Connective
  | conj
  | disj
  | cond
  deriving DecidableEq, Fintype

/-- The classical truth function of a connective. -/
def Connective.eval : Connective → Prop → Prop → Prop
  | .conj, a, b => a ∧ b
  | .disj, a, b => a ∨ b
  | .cond, a, b => a → b

/-- The classical truth table of a connective. -/
def Connective.bool : Connective → Bool → Bool → Bool
  | .conj, x, y => x && y
  | .disj, x, y => x || y
  | .cond, x, y => !x || y

namespace Formula

variable {A : Type*}

/-- The conjunction of two formulas. -/
@[match_pattern] abbrev conj (φ ψ : Formula Connective A) : Formula Connective A := .bin .conj φ ψ

/-- The disjunction of two formulas. -/
@[match_pattern] abbrev disj (φ ψ : Formula Connective A) : Formula Connective A := .bin .disj φ ψ

/-- The conditional with antecedent `φ` and consequent `ψ`. -/
@[match_pattern] abbrev cond (φ ψ : Formula Connective A) : Formula Connective A := .bin .cond φ ψ

/-- Classical evaluation on a Boolean valuation. -/
def evalBool (v : A → Bool) : Formula Connective A → Bool :=
  lift (!·) Connective.bool v

@[simp] theorem evalBool_atom (v : A → Bool) (a : A) : evalBool v (.atom a) = v a := rfl

@[simp] theorem evalBool_neg (v : A → Bool) (φ : Formula Connective A) :
    evalBool v φ.neg = !evalBool v φ := rfl

@[simp] theorem evalBool_conj (v : A → Bool) (φ ψ : Formula Connective A) :
    evalBool v (φ.conj ψ) = (evalBool v φ && evalBool v ψ) := rfl

@[simp] theorem evalBool_disj (v : A → Bool) (φ ψ : Formula Connective A) :
    evalBool v (φ.disj ψ) = (evalBool v φ || evalBool v ψ) := rfl

@[simp] theorem evalBool_cond (v : A → Bool) (φ ψ : Formula Connective A) :
    evalBool v (φ.cond ψ) = (!evalBool v φ || evalBool v ψ) := rfl

end Formula

end Propositional
