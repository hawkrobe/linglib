/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.LanguageMapRange
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Sublanguages

A *sublanguage* of a many-sorted language is a set of its symbols, for each shape of arguments
and sort of result. The sublanguages are ordered by inclusion and form a complete Boolean
algebra: the join of two has the symbols of either, and the meet those of both. A sublanguage is
a language, and its terms are the terms of the ambient language all of whose symbols belong to
it, so the terms of a sublanguage grow with it and the terms of a meet are the terms of both. The
image of a map of languages is a sublanguage, and where the map is injective on symbols its
source is that sublanguage.

## Main definitions

* `ManySorted.Language.Sublanguage`: the sublanguages of a language.
* `ManySorted.Language.Sublanguage.toLanguage`, `ManySorted.Language.Sublanguage.incl`: a
  sublanguage as a language, and its inclusion.
* `ManySorted.Language.Sublanguage.Admits`: every symbol of a term belongs to the sublanguage.
* `ManySorted.Language.LHom.range`: the image of a map of languages.

## Main results

* `ManySorted.Language.Sublanguage.termEquiv`: the terms of a sublanguage are the terms it
  admits.
* `ManySorted.Language.Sublanguage.admits_mono`, `ManySorted.Language.Sublanguage.admits_inf`:
  a larger sublanguage admits more, and a meet admits what both do.
-/

@[expose] public section

universe u v w x

namespace ManySorted.Language

variable {S : Type u} {L L' : Language.{u, v} S} {α : S → Type w}

/-- A sublanguage of a language: a set of its symbols, for each shape and sort. -/
abbrev Sublanguage (L : Language.{u, v} S) : Type (max u v) :=
  ∀ (σ : Signature S) (t : S), Set (L.Functions σ t)

namespace Sublanguage

variable (K K' : Sublanguage L)

/-- A sublanguage as a language: its symbols. -/
@[reducible] def toLanguage : Language.{u, v} S where
  Functions σ t := {f : L.Functions σ t // f ∈ K σ t}

/-- The inclusion of a sublanguage. -/
def incl : K.toLanguage →ᴸ L where
  onFunction _ _ f := f.1

theorem incl_injective ⦃σ : Signature S⦄ ⦃t : S⦄ :
    Function.Injective (K.incl.onFunction (σ := σ) (t := t)) :=
  Subtype.val_injective

/-- Every symbol of a term belongs to the sublanguage. -/
def Admits {σ : Signature S} (t : L.Term α σ) : Prop :=
  t.Forall fun σ u f ↦ f ∈ K σ u

variable {K K'}

/-- A larger sublanguage admits more terms. -/
theorem admits_mono (h : K ≤ K') : ∀ {σ : Signature S} (t : L.Term α σ),
    K.Admits t → K'.Admits t
  | _, .var _, _ => trivial
  | _, .func _ r, ht => ⟨h _ _ ht.1, admits_mono h r ht.2⟩
  | _, .prod a b, ht => ⟨admits_mono h a ht.1, admits_mono h b ht.2⟩
  | _, .nil, _ => trivial

variable (K K')

/-- The meet of two sublanguages admits the terms both admit. -/
theorem admits_inf : ∀ {σ : Signature S} (t : L.Term α σ),
    (K ⊓ K').Admits t ↔ K.Admits t ∧ K'.Admits t
  | _, .var _ => ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
  | _, .func _ r => by
    show (_ ∧ _) ∧ (K ⊓ K').Admits r ↔ (_ ∧ K.Admits r) ∧ (_ ∧ K'.Admits r)
    rw [admits_inf r]
    tauto
  | _, .prod a b => by
    show (K ⊓ K').Admits a ∧ (K ⊓ K').Admits b ↔ (_ ∧ _) ∧ (_ ∧ _)
    rw [admits_inf a, admits_inf b]
    tauto
  | _, .nil => ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩

/-- The whole language admits every term. -/
theorem admits_top : ∀ {σ : Signature S} (t : L.Term α σ), (⊤ : Sublanguage L).Admits t
  | _, .var _ => trivial
  | _, .func _ r => ⟨trivial, admits_top r⟩
  | _, .prod a b => ⟨admits_top a, admits_top b⟩
  | _, .nil => trivial

/-- The terms of a sublanguage are the terms of the language that it admits. -/
noncomputable def termEquiv (σ : Signature S) :
    K.toLanguage.Term α σ ≃ {t : L.Term α σ // K.Admits t} :=
  (K.incl.termEquiv K.incl_injective σ).trans
    (Equiv.subtypeEquivRight fun t ↦ Term.forall_congr
      (fun _ _ f ↦ ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.2, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩) t)

@[simp]
theorem coe_termEquiv {σ : Signature S} (t : K.toLanguage.Term α σ) :
    (K.termEquiv σ t : L.Term α σ) = K.incl.onTerm t :=
  rfl

end Sublanguage

namespace LHom

variable (φ : L →ᴸ L')

/-- The image of a map of languages: the symbols that are images of symbols. -/
def range : Sublanguage L' :=
  fun σ t ↦ Set.range (φ.onFunction (σ := σ) (t := t))

/-- A term is the image of a term exactly when the image of the map admits it. -/
theorem mem_range_onTerm_iff_admits {σ : Signature S} (t : L'.Term α σ) :
    t ∈ Set.range (φ.onTerm (α := α) (σ := σ)) ↔ φ.range.Admits t :=
  φ.mem_range_onTerm t

/-- The terms of a language are the terms that the image of an injective map admits. -/
noncomputable def termEquivRange
    (h : ∀ ⦃σ : Signature S⦄ ⦃t : S⦄, Function.Injective (φ.onFunction (σ := σ) (t := t)))
    (σ : Signature S) : L.Term α σ ≃ {t : L'.Term α σ // φ.range.Admits t} :=
  φ.termEquiv h σ

end LHom

end ManySorted.Language
