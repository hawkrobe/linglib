/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.LanguageMap
public import Mathlib.Logic.Equiv.Set

/-!
# The image of a map of languages

A map of languages that is injective on symbols is injective on terms, and a term of the second
language is the image of a term of the first exactly when each of its symbols is the image of a
symbol. So the terms of the first language are in bijection with the terms of the second all of
whose symbols lie in the image: the first language is the second with a condition on the symbols
of a term.

## Main definitions

* `ManySorted.Language.Term.Forall`: every symbol of a term has a property.
* `ManySorted.Language.LHom.termEquiv`: the terms of a language, as the terms of a second
  language whose symbols are images.

## Main results

* `ManySorted.Language.LHom.onTerm_injective`: a map injective on symbols is injective on terms.
* `ManySorted.Language.LHom.mem_range_onTerm`: the image is the terms whose symbols are images.
-/

@[expose] public section

universe u v w

namespace ManySorted.Language

variable {S : Type u} {L : Language.{u, v} S} {L' : Language.{u, v} S} {α : S → Type w}

/-- Every symbol of a term has the property `P`. -/
def Term.Forall (P : ∀ ⦃σ : Signature S⦄ ⦃t : S⦄, L.Functions σ t → Prop) :
    {σ : Signature S} → L.Term α σ → Prop
  | _, .var _ => True
  | _, .func f r => P f ∧ Forall P r
  | _, .prod a b => Forall P a ∧ Forall P b
  | _, .nil => True

theorem Term.forall_congr {P Q : ∀ ⦃σ : Signature S⦄ ⦃t : S⦄, L.Functions σ t → Prop}
    (h : ∀ ⦃σ : Signature S⦄ ⦃t : S⦄ (f : L.Functions σ t), P f ↔ Q f) :
    ∀ {σ : Signature S} (t : L.Term α σ), t.Forall P ↔ t.Forall Q
  | _, .var _ => Iff.rfl
  | _, .func f r => and_congr (h f) (forall_congr h r)
  | _, .prod a b => and_congr (forall_congr h a) (forall_congr h b)
  | _, .nil => Iff.rfl

namespace LHom

variable (φ : L →ᴸ L')

/-- A map of languages that is injective on symbols is injective on terms. -/
theorem onTerm_injective
    (h : ∀ ⦃σ : Signature S⦄ ⦃t : S⦄, Function.Injective (φ.onFunction (σ := σ) (t := t))) :
    ∀ {σ : Signature S} (a b : L.Term α σ), φ.onTerm a = φ.onTerm b → a = b
  | _, .var _, .var _, e => by cases e; rfl
  | _, .var _, .func _ _, e => by cases e
  | _, .func _ _, .var _, e => by cases e
  | _, .func f r, .func f' r', e => by
    have e' : Term.func (φ.onFunction f) (φ.onTerm r) =
        Term.func (φ.onFunction f') (φ.onTerm r') := e
    obtain ⟨rfl, hf, hr⟩ := Term.func.inj e'
    rw [h (eq_of_heq hf), onTerm_injective h r r' (eq_of_heq hr)]
  | _, .prod a b, .prod a' b', e => by
    have e' : Term.prod (φ.onTerm a) (φ.onTerm b) = Term.prod (φ.onTerm a') (φ.onTerm b') := e
    injection e' with _ _ ha hb
    rw [onTerm_injective h a a' ha, onTerm_injective h b b' hb]
  | _, .nil, .nil, _ => rfl

/-- A term is the image of a term exactly when each of its symbols is the image of a symbol. -/
theorem mem_range_onTerm {σ : Signature S} (t : L'.Term α σ) :
    t ∈ Set.range (φ.onTerm (α := α) (σ := σ)) ↔
      t.Forall fun σ u f ↦ f ∈ Set.range (φ.onFunction (σ := σ) (t := u)) := by
  constructor
  · rintro ⟨s, rfl⟩
    induction s with
    | var _ => trivial
    | func f r ih => exact ⟨⟨f, rfl⟩, ih⟩
    | prod a b iha ihb => exact ⟨iha, ihb⟩
    | nil => trivial
  · intro h
    induction t with
    | var x => exact ⟨.var x, rfl⟩
    | func f r ih =>
      obtain ⟨⟨g, rfl⟩, hr⟩ := h
      obtain ⟨r', rfl⟩ := ih hr
      exact ⟨.func g r', rfl⟩
    | prod a b iha ihb =>
      obtain ⟨a', rfl⟩ := iha h.1
      obtain ⟨b', rfl⟩ := ihb h.2
      exact ⟨.prod a' b', rfl⟩
    | nil => exact ⟨.nil, rfl⟩

/-- The terms of a language, as the terms of a second language whose symbols are all images
under a map that is injective on symbols. -/
noncomputable def termEquiv
    (h : ∀ ⦃σ : Signature S⦄ ⦃t : S⦄, Function.Injective (φ.onFunction (σ := σ) (t := t)))
    (σ : Signature S) :
    L.Term α σ ≃ {t : L'.Term α σ //
      t.Forall fun σ u f ↦ f ∈ Set.range (φ.onFunction (σ := σ) (t := u))} :=
  (Equiv.ofInjective _ fun a b ↦ φ.onTerm_injective h a b).trans
    (Equiv.subtypeEquivRight fun t ↦ φ.mem_range_onTerm t)

@[simp]
theorem coe_termEquiv
    (h : ∀ ⦃σ : Signature S⦄ ⦃t : S⦄, Function.Injective (φ.onFunction (σ := σ) (t := t)))
    {σ : Signature S} (t : L.Term α σ) : (φ.termEquiv h σ t : L'.Term α σ) = φ.onTerm t :=
  rfl

end LHom

end ManySorted.Language
