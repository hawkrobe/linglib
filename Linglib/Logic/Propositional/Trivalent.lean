/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Propositional.Basic
public import Linglib.Logic.Trivalent.Connectives
public import Linglib.Logic.Trivalent.Supervaluation
public import Mathlib.Data.Finset.NAry
public import Mathlib.Logic.Function.DependsOn

/-!
# Trivalent values of propositional formulas

A propositional formula over conjunction, disjunction and the conditional has a value in
`Trivalent` under a table of trivalent connectives, the Strong, Weak or Middle Kleene ones or
Cooper's or de Finetti's, with Kleene's negation throughout: the table is an interpretation of the
connectives, and the value is `Propositional.Formula.eval` under it. The Middle and Weak Kleene
tables are terms in the Strong Kleene one, and under the Weak Kleene tables a formula is undefined
exactly when one of its atoms is, so the Strong Kleene conjunction is not a Weak Kleene term.

Reading each occurrence of an atom at a designation standard of its own, independently of its other
occurrences, gives the bivalent variants of a formula, and the Strong Kleene value of the formula is
the supervaluation of its bivalent variants. Uniform supervaluation, which reads every occurrence of
an atom at the same standard, is not Strong Kleene: `p ∨ ¬p` is supertrue where `p` is undefined,
and Strong Kleene leaves it undefined.

## Main definitions

* `Propositional.Connective.table`: the table of a connective under trivalent connectives.
* `Trivalent.Connectives.interpretation`: the interpretation of the connectives by a table of
  trivalent connectives.
* `Propositional.Model.ofBool`: the Boolean model of a classical valuation of the atoms.
* `Propositional.Connective.middleTerm`, `Propositional.Connective.weakTerm`: the Middle and Weak
  Kleene connectives as Strong Kleene terms.
* `Propositional.Formula.bivalentVariants`: the formulas over atoms paired with standards that read
  each occurrence of an atom at a standard.

## Main results

* `Propositional.Formula.eval_ofBool`: on a Boolean model the Strong Kleene tables are classical.
* `Propositional.Formula.dependsOn_eval`: the value of a formula depends only on its atoms.
* `Propositional.Formula.eval_weakKleene_eq_undefined_iff`:
  under the Weak Kleene tables a formula is undefined exactly when one of its atoms is.
* `Propositional.Interpretation.middleKleene_eq_derive`,
  `Propositional.Interpretation.weakKleene_eq_derive`: the Middle and Weak Kleene interpretations
  are derived from the Strong Kleene one by terms, so the value of a formula under either is the
  Strong Kleene value of its translation.
* `Propositional.Formula.not_exists_eval_weakKleene_eq_inf`: the Weak Kleene tables do not define
  Strong Kleene conjunction.
* `Propositional.Formula.eval_strongKleene_eq_supervaluation`: the Strong Kleene value of a formula
  is the supervaluation of its bivalent variants.

## References

* [kleene-1952]
* [spector-2025]
-/

@[expose] public section

namespace Propositional

open Trivalent

/-- The truth table that the trivalent connectives `C` give a binary connective. -/
@[simp] def Connective.table (C : Connectives) : Connective → Trivalent → Trivalent → Trivalent
  | .conj => C.conj
  | .disj => C.disj
  | .cond => C.cond

/-- The interpretation of the connectives by the trivalent connectives `C`, with Kleene's
negation. -/
def _root_.Trivalent.Connectives.interpretation (C : Connectives) :
    Interpretation Connective Trivalent :=
  ⟨(·ᶜ), Connective.table C⟩

@[simp] theorem _root_.Trivalent.Connectives.interpretation_neg (C : Connectives) (x : Trivalent) :
    C.interpretation.neg x = xᶜ := rfl

@[simp] theorem _root_.Trivalent.Connectives.interpretation_bin (C : Connectives) (c : Connective)
    (x y : Trivalent) : C.interpretation.bin c x y = c.table C x y := rfl

/-- The Strong Kleene interpretation. -/
abbrev Interpretation.strongKleene : Interpretation Connective Trivalent :=
  Connectives.strongKleene.interpretation

/-- The Weak Kleene interpretation. -/
abbrev Interpretation.weakKleene : Interpretation Connective Trivalent :=
  Connectives.weakKleene.interpretation

/-- The Middle Kleene interpretation. -/
abbrev Interpretation.middleKleene : Interpretation Connective Trivalent :=
  Connectives.middleKleene.interpretation

/-- A trivalent model assigns a value to each atom. -/
abbrev Model (Atom : Type*) := Atom → Trivalent

/-- The Boolean model of a classical valuation of the atoms, which leaves no atom void. -/
def Model.ofBool {Atom : Type*} (v : Atom → Bool) : Model Atom := fun a ↦ ofProp (v a)

@[simp] theorem Model.ofBool_apply {Atom : Type*} (v : Atom → Bool) (a : Atom) :
    Model.ofBool v a = ofProp (v a) := rfl

namespace Formula

variable {Atom : Type*}

section Eval

variable (C : Connectives) (M : Model Atom)

@[simp] theorem eval_compl (φ : Formula Connective Atom) :
    eval C.interpretation M (.neg φ) = (eval C.interpretation M φ)ᶜ := rfl

@[simp] theorem eval_conj (φ ψ : Formula Connective Atom) :
    eval C.interpretation M (.conj φ ψ) =
      C.conj (eval C.interpretation M φ) (eval C.interpretation M ψ) := rfl

@[simp] theorem eval_disj (φ ψ : Formula Connective Atom) :
    eval C.interpretation M (.disj φ ψ) =
      C.disj (eval C.interpretation M φ) (eval C.interpretation M ψ) := rfl

@[simp] theorem eval_cond (φ ψ : Formula Connective Atom) :
    eval C.interpretation M (.cond φ ψ) =
      C.cond (eval C.interpretation M φ) (eval C.interpretation M ψ) := rfl

end Eval

private theorem strongKleene_ofProp (x y : Bool) :
    Connectives.strongKleene.conj (ofProp x) (ofProp y) = ofProp (x && y) ∧
      Connectives.strongKleene.disj (ofProp x) (ofProp y) = ofProp (x || y) ∧
      Connectives.strongKleene.cond (ofProp x) (ofProp y) = ofProp (!x || y) := by
  cases x <;> cases y <;> decide

/-- On a Boolean model the strong Kleene tables are the classical ones. -/
theorem eval_ofBool (v : Atom → Bool) (φ : Formula Connective Atom) :
    eval .strongKleene (Model.ofBool v) φ = ofProp (evalBool v φ) := by
  induction φ with
  | atom a => rfl
  | neg φ ih => rw [eval_compl, evalBool_neg, ih]; cases evalBool v φ <;> decide
  | bin b φ ψ ihφ ihψ =>
    cases b
    · rw [eval_conj, ihφ, ihψ]; exact (strongKleene_ofProp _ _).1
    · rw [eval_disj, ihφ, ihψ]; exact (strongKleene_ofProp _ _).2.1
    · rw [eval_cond, ihφ, ihψ]; exact (strongKleene_ofProp _ _).2.2

/-! ### Atoms and definability -/

/-- The value of a formula depends only on the values of its atoms. -/
theorem dependsOn_eval (C : Connectives) (φ : Formula Connective Atom) :
    DependsOn (fun M : Model Atom ↦ eval C.interpretation M φ) φ.atoms := by
  induction φ with
  | atom a => exact fun _ _ h ↦ h a rfl
  | neg φ ih => exact fun _ _ h ↦ congrArg compl (ih h)
  | bin b φ ψ ihφ ihψ =>
    exact fun _ _ h ↦ congrArg₂ (b.table C) (ihφ fun a ha ↦ h a (.inl ha))
      (ihψ fun a ha ↦ h a (.inr ha))

/-- Under the Weak Kleene connectives a formula is undefined exactly when one of its atoms is. -/
theorem eval_weakKleene_eq_undefined_iff (M : Model Atom) (φ : Formula Connective Atom) :
    eval .weakKleene M φ = .undefined ↔ ∃ a ∈ φ.atoms, M a = .undefined := by
  induction φ with
  | atom a => simp
  | neg φ ih => simpa using ih
  | bin b φ ψ ihφ ihψ =>
    cases b <;> simp [ihφ, ihψ, Trivalent.joinWeak_eq_undefined_iff, or_and_right, exists_or]

/-- The Weak Kleene connectives do not define Strong Kleene conjunction: no formula takes, under
them, the Strong Kleene conjunction of the values of two distinct atoms. -/
theorem not_exists_eval_weakKleene_eq_inf {a b : Atom} (hab : a ≠ b) :
    ¬∃ φ : Formula Connective Atom, ∀ M : Model Atom, eval .weakKleene M φ = M a ⊓ M b := by
  classical
  rintro ⟨φ, hφ⟩
  have hb : b ∉ φ.atoms := fun hb ↦ by
    have h := hφ fun x ↦ if x = b then .undefined else .false
    rw [(eval_weakKleene_eq_undefined_iff _ φ).2 ⟨b, hb, by simp⟩] at h
    simp [hab] at h
  have h : eval .weakKleene (fun _ ↦ .true) φ =
      eval .weakKleene (fun x ↦ if x = b then .false else .true) φ :=
    dependsOn_eval _ φ fun x hx ↦ by simp [show x ≠ b by rintro rfl; exact hb hx]
  rw [hφ, hφ] at h
  simp [hab] at h

/-! ### The Middle and Weak Kleene connectives as Strong Kleene terms -/

/-- The Middle Kleene connectives as terms in the Strong Kleene ones: `a` and then `b` is
`(a ∧ b) ∨ (a ∧ ¬a)`, and dually. -/
def _root_.Propositional.Connective.middleTerm : Connective → Formula Connective Bool :=
  let a : Formula Connective Bool := atom Bool.false
  let b : Formula Connective Bool := atom Bool.true
  fun
    | .conj => (a.conj b).disj (a.conj a.neg)
    | .disj => (a.disj b).conj (a.disj a.neg)
    | .cond => (a.neg.disj b).conj (a.neg.disj a.neg.neg)

/-- The Middle Kleene interpretation is derived from the Strong Kleene one. -/
theorem _root_.Propositional.Interpretation.middleKleene_eq_derive :
    Interpretation.middleKleene = Interpretation.strongKleene.derive Connective.middleTerm :=
  Interpretation.ext rfl (by funext b x y; cases b <;> cases x <;> cases y <;> decide)

/-- The Middle Kleene value of a formula is the Strong Kleene value of its translation. -/
theorem eval_middleKleene (M : Model Atom) (φ : Formula Connective Atom) :
    eval .middleKleene M φ = eval .strongKleene M (φ.translate Connective.middleTerm) := by
  rw [eval_translate, ← Interpretation.middleKleene_eq_derive]

/-- The Weak Kleene connectives as terms in the Strong Kleene ones: the conjunction of `a` and
`b` is `(a ∧ b) ∨ (a ∧ ¬a) ∨ (b ∧ ¬b)`, and dually. -/
def _root_.Propositional.Connective.weakTerm : Connective → Formula Connective Bool :=
  let a : Formula Connective Bool := atom Bool.false
  let b : Formula Connective Bool := atom Bool.true
  fun
    | .conj => ((a.conj b).disj (a.conj a.neg)).disj (b.conj b.neg)
    | .disj => ((a.disj b).conj (a.disj a.neg)).conj (b.disj b.neg)
    | .cond => ((a.neg.disj b).conj (a.neg.disj a.neg.neg)).conj (b.disj b.neg)

/-- The Weak Kleene interpretation is derived from the Strong Kleene one. -/
theorem _root_.Propositional.Interpretation.weakKleene_eq_derive :
    Interpretation.weakKleene = Interpretation.strongKleene.derive Connective.weakTerm :=
  Interpretation.ext rfl (by funext b x y; cases b <;> cases x <;> cases y <;> decide)

/-- The Weak Kleene value of a formula is the Strong Kleene value of its translation. -/
theorem eval_weakKleene (M : Model Atom) (φ : Formula Connective Atom) :
    eval .weakKleene M φ = eval .strongKleene M (φ.translate Connective.weakTerm) := by
  rw [eval_translate, ← Interpretation.weakKleene_eq_derive]

end Formula

end Propositional

namespace Propositional.Formula

open Trivalent

variable {Atom : Type*} [DecidableEq Atom]

/-- The bivalent variants of a formula ([spector-2025]) read each occurrence of an atom at a
standard, independently of its other occurrences. -/
def bivalentVariants : Formula Connective Atom → Finset (Formula Connective (Atom × Designation))
  | atom a => Finset.univ.image fun d ↦ atom (a, d)
  | neg φ => φ.bivalentVariants.image neg
  | bin b φ ψ => Finset.image₂ (bin b) φ.bivalentVariants ψ.bivalentVariants

theorem bivalentVariants_nonempty (φ : Formula Connective Atom) : φ.bivalentVariants.Nonempty := by
  induction φ with
  | atom => exact Finset.univ_nonempty.image _
  | neg _ ih => exact ih.image _
  | bin _ _ _ ihφ ihψ => exact ihφ.image₂ ihψ

/-- The Strong Kleene value of a formula is the supervaluation of its bivalent variants, each
occurrence of an atom designated at its standard ([spector-2025], §5). -/
theorem eval_strongKleene_eq_supervaluation (M : Model Atom) (φ : Formula Connective Atom) :
    eval .strongKleene M φ = supervaluation φ.bivalentVariants
      fun ψ ↦ evalBool (fun x ↦ decide (x.2.threshold ≤ M x.1)) ψ = Bool.true := by
  induction φ with
  | atom a =>
    simp only [bivalentVariants, supervaluation_image]
    exact (supervaluation_threshold_le (M a)).symm.trans (supervaluation_congr fun _ _ ↦ by simp)
  | neg φ ih =>
    rw [eval_compl, ih, ← supervaluation_not _ φ.bivalentVariants_nonempty]
    simp only [bivalentVariants, supervaluation_image]
    exact supervaluation_congr fun _ _ ↦ by simp
  | bin b φ ψ ihφ ihψ =>
    cases b
    · simp only [eval_conj, Connectives.strongKleene_conj, ihφ, ihψ]
      rw [← supervaluation_product_and _ _ φ.bivalentVariants_nonempty ψ.bivalentVariants_nonempty]
      simp only [bivalentVariants, ← Finset.image_uncurry_product, supervaluation_image]
      exact supervaluation_congr fun _ _ ↦ by simp [Function.uncurry_def]
    · simp only [eval_disj, Connectives.strongKleene_disj, ihφ, ihψ]
      rw [← supervaluation_product_or _ _ φ.bivalentVariants_nonempty ψ.bivalentVariants_nonempty]
      simp only [bivalentVariants, ← Finset.image_uncurry_product, supervaluation_image]
      exact supervaluation_congr fun _ _ ↦ by simp [Function.uncurry_def]
    · simp only [eval_cond, Connectives.strongKleene_cond, ihφ, ihψ]
      rw [← supervaluation_not _ φ.bivalentVariants_nonempty,
        ← supervaluation_product_or _ _ φ.bivalentVariants_nonempty ψ.bivalentVariants_nonempty]
      simp only [bivalentVariants, ← Finset.image_uncurry_product, supervaluation_image]
      exact supervaluation_congr fun _ _ ↦ by simp [Function.uncurry_def]

end Propositional.Formula
