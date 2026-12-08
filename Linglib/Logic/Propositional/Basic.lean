/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Insert
public import Mathlib.Logic.Relator
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.DeriveFintype

/-!
# Propositional formulas

`Propositional.Formula B A` is the language built from the sentence letters `A` by negation and
by one binary connective for each member of `B`. An interpretation of the connectives in a type
`β` is a negation on `β` and a binary operation on `β` for each connective, and `Formula.eval`
computes the value of a formula under an interpretation from the values of its letters. A
relation between the carriers of two interpretations that their operations preserve relates the
values of every formula at related values of the letters; in particular a map that commutes with
the operations commutes with the values of all formulas.

Two choices of `B` are used here. `Junction` has conjunction and disjunction, interpreted in any
type with a complement, a meet and a join. `Connective` adds the conditional, with its classical
interpretations in `Prop` and in `Bool`.

## Main definitions

* `Propositional.Formula`: formulas over binary connectives `B` and letters `A`.
* `Propositional.Interpretation`: a negation and a binary operation for each connective.
* `Propositional.Formula.eval`: the value of a formula under an interpretation.
* `Propositional.Interpretation.IsHom`: a map that commutes with the operations of two
  interpretations.
* `Propositional.Interpretation.pi`: the pointwise interpretation in functions to the carrier.
* `Propositional.Interpretation.derive`, `Propositional.Formula.translate`: the interpretation
  whose connectives are terms of another, and the translation of formulas by those terms.
* `Propositional.Interpretation.lattice`, `Propositional.Interpretation.classical`,
  `Propositional.Interpretation.bool`, `Propositional.Interpretation.set`: the interpretations by
  `ᶜ`, `⊓` and `⊔`, and the classical ones in propositions, Boolean values and sets.
* `Propositional.Formula.bind`: substitution of formulas for sentence letters.
* `Propositional.Formula.Interchange`: a formula with occurrences of one subformula replaced by
  another.
* `Propositional.Formula.Subformula`: the subformula relation.

## Main results

* `Propositional.Formula.eval_rel`: a relation preserved by the operations of two interpretations
  relates the values of every formula.
* `Propositional.Interpretation.IsHom.map_eval`: a homomorphism of interpretations commutes with
  the value of a formula.
* `Propositional.Formula.eval_translate`: the value of a translated formula is the value of the
  formula under the derived interpretation.

## Implementation notes

An interpretation is a value and not a typeclass on `β`, since one carrier has several here: the
three truth values carry five tables of connectives, and conjunction of truthmaker propositions is
not the meet of their lattice. A formula is not a term of a `FirstOrder.Language`, whose arguments
are functions out of `Fin n` that neither pattern matching nor `cases` can decompose.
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

/-- An interpretation of the connectives `B` in `β` is a negation on `β` and a binary operation
on `β` for each connective. -/
@[ext]
structure Interpretation (B β : Type*) where
  /-- The interpretation of negation. -/
  neg : β → β
  /-- The interpretation of a binary connective. -/
  bin : B → β → β → β

variable {B B' A β γ : Type*}

namespace Formula

/-- The value of a formula under an interpretation, given the values of the sentence letters. -/
def eval (I : Interpretation B β) (v : A → β) : Formula B A → β
  | .atom a => v a
  | .neg φ => I.neg (φ.eval I v)
  | .bin b φ ψ => I.bin b (φ.eval I v) (ψ.eval I v)

section Eval

variable (I : Interpretation B β) (v : A → β)

@[simp] theorem eval_atom (a : A) : (atom a : Formula B A).eval I v = v a := rfl

@[simp] theorem eval_neg (φ : Formula B A) : φ.neg.eval I v = I.neg (φ.eval I v) := rfl

@[simp] theorem eval_bin (b : B) (φ ψ : Formula B A) :
    (Formula.bin b φ ψ).eval I v = I.bin b (φ.eval I v) (ψ.eval I v) := rfl

end Eval

open Relator in
/-- A relation between the carriers of two interpretations that their operations preserve relates
the values of a formula at related values of the letters. -/
theorem eval_rel {I : Interpretation B β} {J : Interpretation B γ} {R : β → γ → Prop}
    (hneg : (R ⇒ R) I.neg J.neg) (hbin : ∀ b, (R ⇒ R ⇒ R) (I.bin b) (J.bin b)) {v : A → β}
    {w : A → γ} (hv : ∀ a, R (v a) (w a)) (φ : Formula B A) : R (φ.eval I v) (φ.eval J w) := by
  induction φ with
  | atom a => exact hv a
  | neg φ ih => exact hneg ih
  | bin b φ ψ ihφ ihψ => exact hbin b ihφ ihψ

/-- The sentence letters that occur in a formula. -/
def atoms : Formula B A → Set A :=
  eval ⟨id, fun _ s t ↦ s ∪ t⟩ fun a ↦ {a}

@[simp] theorem atoms_atom (a : A) : (atom a : Formula B A).atoms = {a} := rfl

@[simp] theorem atoms_neg (φ : Formula B A) : φ.neg.atoms = φ.atoms := rfl

@[simp] theorem atoms_bin (b : B) (φ ψ : Formula B A) :
    (Formula.bin b φ ψ).atoms = φ.atoms ∪ ψ.atoms := rfl

end Formula

namespace Interpretation

/-- A map between the carriers of two interpretations is a homomorphism when it commutes with
negation and with each binary connective. -/
structure IsHom (I : Interpretation B β) (J : Interpretation B γ) (h : β → γ) : Prop where
  /-- The map commutes with negation. -/
  map_neg (x : β) : h (I.neg x) = J.neg (h x)
  /-- The map commutes with each binary connective. -/
  map_bin (b : B) (x y : β) : h (I.bin b x y) = J.bin b (h x) (h y)

/-- A homomorphism of interpretations commutes with the value of a formula. -/
theorem IsHom.map_eval {I : Interpretation B β} {J : Interpretation B γ} {h : β → γ}
    (hh : IsHom I J h) (v : A → β) (φ : Formula B A) :
    h (φ.eval I v) = φ.eval J fun a ↦ h (v a) :=
  Formula.eval_rel (R := fun x y ↦ h x = y) (fun _ _ e ↦ e ▸ hh.map_neg _)
    (fun b _ _ e _ _ e' ↦ e ▸ e' ▸ hh.map_bin b _ _) (fun _ ↦ rfl) φ

/-- The pointwise interpretation in the functions to the carrier. -/
def pi (ι : Type*) (I : Interpretation B β) : Interpretation B (ι → β) where
  neg f i := I.neg (f i)
  bin b f g i := I.bin b (f i) (g i)

/-- Evaluation at a point is a homomorphism from the pointwise interpretation. -/
theorem isHom_apply (I : Interpretation B β) {ι : Type*} (i : ι) : IsHom (I.pi ι) I (· i) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem eval_pi_apply (I : Interpretation B β) {ι : Type*} (v : A → ι → β) (φ : Formula B A)
    (i : ι) : φ.eval (I.pi ι) v i = φ.eval I fun a ↦ v a i :=
  (I.isHom_apply i).map_eval v φ

/-! ### Derived connectives -/

/-- The interpretation of the connectives in formulas by the connectives themselves. -/
def free (B A : Type*) : Interpretation B (Formula B A) :=
  ⟨.neg, .bin⟩

/-- The value of a formula is a homomorphism from the formulas. -/
theorem isHom_eval (I : Interpretation B β) (v : A → β) : IsHom (free B A) I (Formula.eval I v) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The interpretation of the connectives `B` derived from an interpretation of `B'` by a term
`t b` in two letters for each connective `b`, the letter `false` standing for the first argument
and `true` for the second. -/
def derive (I : Interpretation B' β) (t : B → Formula B' Bool) : Interpretation B β where
  neg := I.neg
  bin b x y := (t b).eval I fun i ↦ bif i then y else x

/-- A homomorphism is a homomorphism of the derived interpretations. -/
theorem IsHom.derive {I : Interpretation B' β} {J : Interpretation B' γ} {h : β → γ}
    (hh : IsHom I J h) (t : B → Formula B' Bool) : IsHom (I.derive t) (J.derive t) h :=
  ⟨hh.map_neg, fun b x y ↦ (hh.map_eval _ (t b)).trans
    (congrArg (fun v ↦ (t b).eval J v) (funext fun i ↦ by cases i <;> rfl))⟩

end Interpretation

namespace Formula

/-- The formula with a formula substituted for each sentence letter. -/
def bind {A' : Type*} (σ : A → Formula B A') : Formula B A → Formula B A' :=
  eval (.free B A') σ

/-- The value of a substituted formula is the value of the formula at the values of the
substituted formulas. -/
theorem eval_bind {A' : Type*} (I : Interpretation B β) (v : A' → β) (σ : A → Formula B A')
    (φ : Formula B A) : (φ.bind σ).eval I v = φ.eval I fun a ↦ (σ a).eval I v :=
  (I.isHom_eval v).map_eval σ φ

/-- The translation of a formula over `B` into one over `B'` that replaces each connective by its
term. -/
def translate (t : B → Formula B' Bool) : Formula B A → Formula B' A :=
  eval ((Interpretation.free B' A).derive t) atom

/-- The value of a translated formula is the value of the formula under the derived
interpretation. -/
theorem eval_translate (I : Interpretation B' β) (t : B → Formula B' Bool) (v : A → β)
    (φ : Formula B A) : (φ.translate t).eval I v = φ.eval (I.derive t) v :=
  ((I.isHom_eval v).derive t).map_eval atom φ

end Formula

namespace Formula

/-- `χ'` is `χ` with some occurrences of `φ` interchanged with `ψ`. -/
inductive Interchange (φ ψ : Formula B A) : Formula B A → Formula B A → Prop
  | refl (χ : Formula B A) : Interchange φ ψ χ χ
  | here : Interchange φ ψ φ ψ
  | neg {χ χ' : Formula B A} : Interchange φ ψ χ χ' → Interchange φ ψ χ.neg χ'.neg
  | bin (b : B) {χ χ' θ θ' : Formula B A} : Interchange φ ψ χ χ' → Interchange φ ψ θ θ' →
      Interchange φ ψ (.bin b χ θ) (.bin b χ' θ')

/-- Interchanging formulas of the same value does not change the value of a formula. -/
theorem Interchange.eval_eq {I : Interpretation B β} {v : A → β} {φ ψ χ χ' : Formula B A}
    (h : Interchange φ ψ χ χ') (hφψ : φ.eval I v = ψ.eval I v) : χ.eval I v = χ'.eval I v := by
  induction h with
  | refl => rfl
  | here => exact hφψ
  | neg _ ih => rw [eval_neg, eval_neg, ih]
  | bin b _ _ ih ih' => rw [eval_bin, eval_bin, ih, ih']

/-- `φ` is a subformula of `ψ`: it is `ψ` or a subformula of an immediate part of `ψ`. -/
inductive Subformula : Formula B A → Formula B A → Prop
  | refl (φ : Formula B A) : Subformula φ φ
  | neg {φ ψ : Formula B A} : Subformula φ ψ → Subformula φ ψ.neg
  | bin_left (b : B) {φ ψ : Formula B A} (χ : Formula B A) : Subformula φ ψ →
      Subformula φ (.bin b ψ χ)
  | bin_right (b : B) {φ χ : Formula B A} (ψ : Formula B A) : Subformula φ χ →
      Subformula φ (.bin b ψ χ)

end Formula

/-! ### Conjunction and disjunction -/

/-- The binary connectives conjunction and disjunction. -/
inductive Junction
  | conj
  | disj
  deriving DecidableEq

namespace Interpretation

variable {D D' : Type*}

/-- The interpretation of conjunction and disjunction by the meet and the join of a type, with
its complement for negation. -/
def lattice (D : Type*) [Compl D] [Min D] [Max D] : Interpretation Junction D where
  neg := (·ᶜ)
  bin
    | .conj => (· ⊓ ·)
    | .disj => (· ⊔ ·)

@[simp] theorem lattice_neg [Compl D] [Min D] [Max D] (x : D) : (lattice D).neg x = xᶜ := rfl

@[simp] theorem lattice_bin_conj [Compl D] [Min D] [Max D] (x y : D) :
    (lattice D).bin .conj x y = x ⊓ y := rfl

@[simp] theorem lattice_bin_disj [Compl D] [Min D] [Max D] (x y : D) :
    (lattice D).bin .disj x y = x ⊔ y := rfl

/-- A map that preserves complement, meet and join is a homomorphism of the lattice
interpretations. -/
theorem isHom_lattice [Compl D] [Min D] [Max D] [Compl D'] [Min D'] [Max D'] {h : D → D'}
    (hcompl : ∀ x, h xᶜ = (h x)ᶜ) (hinf : ∀ x y, h (x ⊓ y) = h x ⊓ h y)
    (hsup : ∀ x y, h (x ⊔ y) = h x ⊔ h y) : IsHom (lattice D) (lattice D') h :=
  ⟨hcompl, fun b ↦ by cases b <;> [exact hinf; exact hsup]⟩

end Interpretation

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
@[simp] def Connective.bool : Connective → Bool → Bool → Bool
  | .conj, x, y => x && y
  | .disj, x, y => x || y
  | .cond, x, y => !x || y

/-- The classical interpretation in propositions. -/
def Interpretation.classical : Interpretation Connective Prop := ⟨Not, Connective.eval⟩

/-- The classical interpretation in Boolean values. -/
def Interpretation.bool : Interpretation Connective Bool := ⟨(!·), Connective.bool⟩

/-- The classical interpretation in sets, pointwise. -/
def Interpretation.set (W : Type*) : Interpretation Connective (Set W) :=
  ⟨(·ᶜ), fun c X Y ↦ {w | c.eval (w ∈ X) (w ∈ Y)}⟩

@[simp] theorem Interpretation.classical_neg (p : Prop) : Interpretation.classical.neg p = ¬ p :=
  rfl

@[simp] theorem Interpretation.classical_bin (c : Connective) (p q : Prop) :
    Interpretation.classical.bin c p q = c.eval p q := rfl

@[simp] theorem Interpretation.bool_neg (x : Bool) : Interpretation.bool.neg x = !x := rfl

@[simp] theorem Interpretation.bool_bin (c : Connective) (x y : Bool) :
    Interpretation.bool.bin c x y = c.bool x y := rfl

namespace Formula

/-- The conjunction of two formulas. -/
@[match_pattern] abbrev conj (φ ψ : Formula Connective A) : Formula Connective A := .bin .conj φ ψ

/-- The disjunction of two formulas. -/
@[match_pattern] abbrev disj (φ ψ : Formula Connective A) : Formula Connective A := .bin .disj φ ψ

/-- The conditional with antecedent `φ` and consequent `ψ`. -/
@[match_pattern] abbrev cond (φ ψ : Formula Connective A) : Formula Connective A := .bin .cond φ ψ

/-- Classical evaluation on a Boolean valuation. -/
abbrev evalBool (v : A → Bool) (φ : Formula Connective A) : Bool :=
  φ.eval .bool v

theorem evalBool_atom (v : A → Bool) (a : A) : evalBool v (.atom a) = v a := rfl

theorem evalBool_neg (v : A → Bool) (φ : Formula Connective A) :
    evalBool v φ.neg = !evalBool v φ := rfl

theorem evalBool_conj (v : A → Bool) (φ ψ : Formula Connective A) :
    evalBool v (φ.conj ψ) = (evalBool v φ && evalBool v ψ) := rfl

theorem evalBool_disj (v : A → Bool) (φ ψ : Formula Connective A) :
    evalBool v (φ.disj ψ) = (evalBool v φ || evalBool v ψ) := rfl

theorem evalBool_cond (v : A → Bool) (φ ψ : Formula Connective A) :
    evalBool v (φ.cond ψ) = (!evalBool v φ || evalBool v ψ) := rfl

end Formula

end Propositional
