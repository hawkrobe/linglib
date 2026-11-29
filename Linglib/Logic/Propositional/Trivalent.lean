/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Propositional.Basic
public import Linglib.Logic.Trivalent.Connectives
public import Linglib.Logic.Consequence.Mixed
public import Mathlib.Logic.Function.DependsOn

/-!
# Trivalent propositional logic

Propositional formulas built from atoms by negation, conjunction, disjunction and the conditional
are evaluated into `Trivalent` by an interpretation of the binary connectives, the Strong, Weak or
Middle Kleene tables or Cooper's or de Finetti's, with Kleene's negation throughout. A formula is
realized at a designation standard when its value is designated: K3 designates only `true` and LP
also `undefined`, so one evaluation yields both logics, and mixed consequence takes premises at one
standard and conclusions at another, as Cobreros, Égré, Ripley and van Rooij do. Under the Weak
Kleene tables a formula is undefined as soon as one of its atoms is, so they define the Weak Kleene
connectives from the Strong Kleene ones but not the converse.

## Main definitions

* `Trivalent.Connectives.interpretation`: the interpretation of the connectives by a table of
  trivalent connectives, under which `Propositional.Formula.eval` is the value of a formula.
* `Propositional.Model.ofBool`: the Boolean model of a classical valuation of the atoms.
* `Propositional.Formula.Realize`: realization at a designation standard, written `M ⊨[C, d] φ`.
* `Propositional.Consequence`: mixed consequence over designation standards.

## Main results

* `Propositional.Formula.realize_neg`, `Propositional.Formula.isDual`:
  under any connectives negation swaps the standards.
* `Propositional.consequence_iff_dual`: `Γ ⊨ Δ` in K3 iff `¬Δ ⊨ ¬Γ` in LP.
* `Propositional.Formula.eval_ofBool`: on a Boolean model the Strong Kleene tables are classical.
* `Propositional.Formula.eval_weakKleene_eq_undefined_iff`:
  under the Weak Kleene tables a formula is undefined exactly when one of its atoms is.
* `Propositional.Formula.not_exists_eval_weakKleene_eq_inf`:
  the Weak Kleene tables do not define Strong Kleene conjunction, while the Strong Kleene ones
  define the Weak Kleene connectives
  (`Propositional.Formula.exists_eval_strongKleene_eq_meetWeak`).
* `Propositional.k3_no_tautologies`, `Propositional.lp_all_satisfiable`:
  the model sending every atom to `undefined` gives Strong Kleene K3 no tautologies and LP no
  unsatisfiable formula.
* `Propositional.lp_no_explosion`: LP is paraconsistent.

## Implementation notes

The API mirrors `Mathlib.ModelTheory` (`Realize`, per-constructor `@[simp]` lemmas, `⊨` notation),
and consequence is the multiple-conclusion `MixedConsequence` between sets of formulas. The
language has no constants, so `⊤` and `⊥` are `p ∨ ¬p` and `p ∧ ¬p` for an atom `p`, and
the model sending every atom to `undefined` voids every formula under the Strong Kleene tables.

## References

* [kleene-1952]
* [cobreros-etal-2012]
-/

@[expose] public section

namespace Propositional

open Trivalent Consequence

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

/-- The Strong Kleene connectives define Weak Kleene conjunction, as
`(a ∧ b) ∨ (a ∧ ¬a) ∨ (b ∧ ¬b)`. -/
theorem exists_eval_strongKleene_eq_meetWeak (a b : Atom) :
    ∃ φ : Formula Connective Atom, ∀ M : Model Atom,
      eval .strongKleene M φ = meetWeak (M a) (M b) :=
  ⟨((atom a).conj (atom b)).disj ((atom a).conj (atom a).neg) |>.disj ((atom b).conj (atom b).neg),
    fun M ↦ by
      simp only [eval_disj, eval_conj, eval_compl, eval_atom, Connectives.strongKleene_conj,
        Connectives.strongKleene_disj]; cases M a <;> cases M b <;> rfl⟩

/-- The Strong Kleene connectives define Weak Kleene disjunction, as
`(a ∨ b) ∧ (a ∨ ¬a) ∧ (b ∨ ¬b)`. -/
theorem exists_eval_strongKleene_eq_joinWeak (a b : Atom) :
    ∃ φ : Formula Connective Atom, ∀ M : Model Atom,
      eval .strongKleene M φ = joinWeak (M a) (M b) :=
  ⟨((atom a).disj (atom b)).conj ((atom a).disj (atom a).neg) |>.conj ((atom b).disj (atom b).neg),
    fun M ↦ by
      simp only [eval_disj, eval_conj, eval_compl, eval_atom, Connectives.strongKleene_conj,
        Connectives.strongKleene_disj]; cases M a <;> cases M b <;> rfl⟩

/-! ### The filtering connectives as Strong Kleene terms -/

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

/-- A formula is realized at a designation standard when its value under the connectives clears
the threshold, so with the strong Kleene connectives `Realize .strongKleene M .k3` is strong Kleene
satisfaction and `Realize .strongKleene M .lp` is Priest's LP. -/
def Realize (C : Connectives) (M : Model Atom) (d : Trivalent.Designation)
    (φ : Formula Connective Atom) : Prop :=
  d.threshold ≤ eval C.interpretation M φ

@[inherit_doc] scoped notation:50 M " ⊨[" C ", " d "] " φ => Formula.Realize C M d φ

variable (C : Connectives) (M : Model Atom) (d : Trivalent.Designation)

@[simp] theorem realize_atom (a : Atom) : (M ⊨[C, d] Formula.atom a) ↔ d.threshold ≤ M a :=
  Iff.rfl

/-- Negation swaps the designation standards at the level of formulas, under any connectives. -/
@[simp] theorem realize_neg (φ : Formula Connective Atom) :
    (M ⊨[C, d] Formula.neg φ) ↔ ¬(M ⊨[C, d.dual] φ) := by
  have h := Trivalent.Designation.dual_threshold_le_compl_iff d.dual (eval C.interpretation M φ)
  rwa [Trivalent.Designation.dual_dual] at h

/-- Each standard is dual to the other along negation ([cobreros-etal-2012], Definition 20). -/
theorem isDual :
    IsDual Formula.neg (fun M : Model Atom ↦ Realize C M d.dual) (Realize C · d) := fun _ _ ↦ by
  simp

theorem realize_ofBool (v : Atom → Bool) (φ : Formula Connective Atom) :
    (Model.ofBool v ⊨[.strongKleene, d] φ) ↔ evalBool v φ = Bool.true := by
  rw [Realize, eval_ofBool, Trivalent.Designation.threshold_le_ofProp_iff]

@[simp] theorem realize_conj (φ ψ : Formula Connective Atom) :
    (M ⊨[.strongKleene, d] Formula.conj φ ψ) ↔
      (M ⊨[.strongKleene, d] φ) ∧ (M ⊨[.strongKleene, d] ψ) :=
  le_inf_iff

@[simp] theorem realize_disj (φ ψ : Formula Connective Atom) :
    (M ⊨[.strongKleene, d] φ.disj ψ) ↔ (M ⊨[.strongKleene, d] φ) ∨ (M ⊨[.strongKleene, d] ψ) :=
  le_sup_iff

@[simp] theorem realize_cond (φ ψ : Formula Connective Atom) :
    (M ⊨[.strongKleene, d] φ.cond ψ) ↔
      ((M ⊨[.strongKleene, d.dual] φ) → (M ⊨[.strongKleene, d] ψ)) := by
  change d.threshold ≤ (eval _ M φ)ᶜ ⊔ eval _ M ψ ↔ _
  rw [le_sup_iff, or_iff_not_imp_left]
  exact imp_congr_left ((realize_neg .strongKleene M d φ).not.trans not_not)

end Formula

/-- Mixed consequence under the connectives `C` takes premises at standard `m` and conclusions at
standard `n`. -/
abbrev Consequence {Atom : Type*} (C : Connectives) (m n : Trivalent.Designation)
    (Γ Δ : Set (Formula Connective Atom)) : Prop :=
  MixedConsequence (Formula.Realize C · m) (Formula.Realize C · n) Γ Δ

/-! ### Meta-theorems -/

open scoped Formula

variable {Atom : Type*}

/-- Negation dualizes consequence, so K3 and LP are each other's duals ([cobreros-etal-2012], Lemma
6). -/
theorem consequence_iff_dual {C : Connectives} {m n : Trivalent.Designation}
    {Γ Δ : Set (Formula Connective Atom)} :
    Consequence C m n Γ Δ ↔ Consequence C n.dual m.dual (.neg '' Δ) (.neg '' Γ) :=
  mixedConsequence_iff_dual (Formula.isDual C m) (Formula.isDual C n)

theorem eval_const_undefined (φ : Formula Connective Atom) :
    Formula.eval .strongKleene (fun _ : Atom ↦ .undefined) φ = .undefined := by
  induction φ with
  | atom _ => rfl
  | neg ψ ih => simp [ih]
  | bin b ψ χ ihψ ihχ =>
    cases b <;> simp only [Formula.eval_conj, Formula.eval_disj, Formula.eval_cond, ihψ, ihχ] <;>
      decide

/-- K3 has no tautologies, since nothing is designated in the model sending every atom to
`undefined` ([cobreros-etal-2012], Theorem 2). -/
theorem k3_no_tautologies (φ : Formula Connective Atom) :
    ¬(∀ M : Model Atom, M ⊨[.strongKleene, .k3] φ) := by
  intro h
  have := h fun _ ↦ .undefined
  simp [Formula.Realize, eval_const_undefined] at this

/-- Every formula is LP-satisfiable, since the model sending every atom to `undefined` designates
everything ([cobreros-etal-2012], Theorem 2). -/
theorem lp_all_satisfiable (φ : Formula Connective Atom) :
    (fun _ : Atom ↦ .undefined) ⊨[.strongKleene, .lp] φ := by
  simp [Formula.Realize, eval_const_undefined]

/-- Explosion fails in LP, since `{a ∧ ¬a} ⊭ b` with countermodel `M a = .undefined` and
`M b = .false`. -/
theorem lp_no_explosion :
    ∃ (φ ψ : Formula Connective Bool),
      ¬Consequence .strongKleene .lp .lp {.conj φ (.neg φ)} {ψ} := by
  refine ⟨.atom Bool.true, .atom Bool.false, fun h ↦ ?_⟩
  have := mixedConsequence_singleton_singleton.1 h (fun b ↦ if b then .undefined else .false)
    (by simp [Formula.Realize, Connectives.strongKleene])
  simp [Formula.Realize] at this

end Propositional
