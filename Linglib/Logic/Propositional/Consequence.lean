/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Consequence.Mixed
public import Linglib.Logic.Propositional.Trivalent

/-!
# Trivalent propositional consequence

A formula is realized at a designation standard when its trivalent value is designated: K3
designates only `true` and LP also `undefined`, so one evaluation yields both logics, and mixed
consequence takes premises at one standard and conclusions at another, as Cobreros, Égré, Ripley
and van Rooij do.

## Main definitions

* `Propositional.Formula.Realize`: realization at a designation standard, written `M ⊨[C, d] φ`.
* `Propositional.Consequence`: mixed consequence over designation standards.

## Main results

* `Propositional.Formula.realize_neg`, `Propositional.Formula.isDual`:
  under any connectives negation swaps the standards.
* `Propositional.consequence_iff_dual`: `Γ ⊨ Δ` in K3 iff `¬Δ ⊨ ¬Γ` in LP.
* `Propositional.k3_no_tautologies`, `Propositional.lp_all_satisfiable`:
  the model sending every atom to `undefined` gives Strong Kleene K3 no tautologies and LP no
  unsatisfiable formula.
* `Propositional.lp_no_explosion`: LP is paraconsistent.

## Implementation notes

Consequence is the multiple-conclusion `MixedConsequence` between sets of formulas. The language
has no constants, so `⊤` and `⊥` are `p ∨ ¬p` and `p ∧ ¬p` for an atom `p`, and the model sending
every atom to `undefined` voids every formula under the Strong Kleene tables.

## References

* [kleene-1952]
* [cobreros-etal-2012]
-/

@[expose] public section

namespace Propositional

open Trivalent Consequence

namespace Formula

variable {Atom : Type*}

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
