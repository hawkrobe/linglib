module

public import Mathlib.Data.List.Basic

/-!
# Syntax of inquisitive logic

The propositional system InqB has `⊥`, `∧`, `→` and the inquisitive disjunction `\\/` over atoms.
Inquisitive modal logic adds the modalities `□` and `⊞`. This file defines the formulas, the
derived connectives, the modal-free and the classical formulas, and the classical variant of a
formula.

## Main definitions

* `Inquisitive.Formula`: formulas with `\\/`, `□` and `⊞`.
* `Inquisitive.Formula.IsModalFree`: the formulas of InqB.
* `Inquisitive.Formula.IsClassical`: the formulas without `\\/` and `⊞`.
* `Inquisitive.Formula.cl`: the classical variant, with every `\\/` replaced by `∨`.

## Implementation notes

InqB is the modal-free fragment of the modal language and not a language of its own, since the
support of a modal-free formula depends only on the valuation.

## References

* [I. Ciardelli, *Inquisitive Logic: Consequence and Inference in the Realm of Questions*
  (2022)][ciardelli-2022]
* [I. Ciardelli, J. Groenendijk and F. Roelofsen, *Inquisitive Semantics*
  (2018)][ciardelli-groenendijk-roelofsen-2018]
-/

@[expose] public section

namespace Inquisitive

variable {Atom : Type*}

/-! ### Syntax (Definition 3.2.1; §8.2, §8.3) -/

/-- A formula is built from atoms and `⊥` by `∧`, `→`, inquisitive disjunction `\\/` and the two
modalities. -/
inductive Formula (Atom : Type*) where
  | atom (p : Atom)
  | bot
  | conj (φ ψ : Formula Atom)
  | impl (φ ψ : Formula Atom)
  /-- Inquisitive disjunction `φ \\/ ψ`. -/
  | inqDisj (φ ψ : Formula Atom)
  /-- The Kripke modality `□φ` (§8.2). -/
  | nec (φ : Formula Atom)
  /-- The properly inquisitive modality `⊞φ` (§8.3), the entertain modality of
  [ciardelli-roelofsen-2015]. -/
  | ent (φ : Formula Atom)
  deriving Repr, DecidableEq

namespace Formula

variable (φ ψ : Formula Atom)

/-- `¬φ := φ → ⊥` (Definition 3.1.2). -/
abbrev neg : Formula Atom := impl φ bot

/-- Classical disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)` (Definition 3.1.2). -/
abbrev disj : Formula Atom := (conj φ.neg ψ.neg).neg

/-- The polar question `?φ := φ \\/ ¬φ` (Definition 3.2.2). -/
abbrev polarQ : Formula Atom := inqDisj φ φ.neg

/-- The modal-free formulas are those of the propositional system InqB (Definition 3.2.1). -/
def IsModalFree : Formula Atom → Prop
  | atom _ => True
  | bot => True
  | conj φ ψ => φ.IsModalFree ∧ ψ.IsModalFree
  | impl φ ψ => φ.IsModalFree ∧ ψ.IsModalFree
  | inqDisj φ ψ => φ.IsModalFree ∧ ψ.IsModalFree
  | nec _ => False
  | ent _ => False

/-- The classical formulas, those without inquisitive disjunction (§3.1, §8.2). -/
def IsClassical : Formula Atom → Prop
  | atom _ => True
  | bot => True
  | conj φ ψ => φ.IsClassical ∧ ψ.IsClassical
  | impl φ ψ => φ.IsClassical ∧ ψ.IsClassical
  | inqDisj _ _ => False
  | nec φ => φ.IsClassical
  | ent φ => φ.IsClassical

/-- The `⊞`-free formulas, those of the language with `□` alone (§8.2). -/
def IsEntFree : Formula Atom → Prop
  | atom _ => True
  | bot => True
  | conj φ ψ => φ.IsEntFree ∧ ψ.IsEntFree
  | impl φ ψ => φ.IsEntFree ∧ ψ.IsEntFree
  | inqDisj φ ψ => φ.IsEntFree ∧ ψ.IsEntFree
  | nec φ => φ.IsEntFree
  | ent _ => False

/-- The classical variant `φᶜˡ` replaces every inquisitive disjunction in `φ` by a classical one
(Definition 3.4.2). -/
def cl : Formula Atom → Formula Atom
  | atom p => atom p
  | bot => bot
  | conj φ ψ => conj φ.cl ψ.cl
  | impl φ ψ => impl φ.cl ψ.cl
  | inqDisj φ ψ => disj φ.cl ψ.cl
  | nec φ => nec φ.cl
  | ent φ => ent φ.cl

theorem isClassical_cl : ∀ φ : Formula Atom, φ.cl.IsClassical
  | atom _ | bot => trivial
  | conj φ ψ | impl φ ψ => ⟨isClassical_cl φ, isClassical_cl ψ⟩
  | inqDisj φ ψ => ⟨⟨⟨isClassical_cl φ, trivial⟩, isClassical_cl ψ, trivial⟩, trivial⟩
  | nec φ | ent φ => isClassical_cl φ

/-- The conjunction of a list of formulas, `¬⊥` for the empty list and the formula itself for a
singleton. -/
def conjList : List (Formula Atom) → Formula Atom
  | [] => bot.neg
  | [φ] => φ
  | φ :: ψ :: φs => conj φ (conjList (ψ :: φs))

/-- The classical disjunction of a list of formulas, `⊥` for the empty list and the formula itself
for a singleton. -/
def disjList : List (Formula Atom) → Formula Atom
  | [] => bot
  | [φ] => φ
  | φ :: ψ :: φs => disj φ (disjList (ψ :: φs))

/-- A property closed under `∧` and holding of `¬⊥` and of every formula of a list holds of their
conjunction, after `List.prod_induction`. -/
theorem conjList_induction (p : Formula Atom → Prop) (hom : ∀ φ ψ, p φ → p ψ → p (conj φ ψ))
    (unit : p bot.neg) : ∀ {l : List (Formula Atom)}, (∀ φ ∈ l, p φ) → p (conjList l)
  | [], _ => unit
  | [φ], h => h φ (by simp)
  | φ :: ψ :: φs, h =>
    hom _ _ (h φ (by simp)) (conjList_induction p hom unit fun χ hχ ↦ h χ (by simp [hχ]))

/-- A property closed under `∨` and holding of `⊥` and of every formula of a list holds of their
disjunction, after `List.prod_induction`. -/
theorem disjList_induction (p : Formula Atom → Prop) (hom : ∀ φ ψ, p φ → p ψ → p (disj φ ψ))
    (unit : p bot) : ∀ {l : List (Formula Atom)}, (∀ φ ∈ l, p φ) → p (disjList l)
  | [], _ => unit
  | [φ], h => h φ (by simp)
  | φ :: ψ :: φs, h =>
    hom _ _ (h φ (by simp)) (disjList_induction p hom unit fun χ hχ ↦ h χ (by simp [hχ]))

end Formula

end Inquisitive
