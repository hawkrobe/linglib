/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Computability.Variety.Basic`, a new topic directory over
`Mathlib.Algebra.Group.Pseudovariety`.
-/
module

public import Linglib.Core.Computability.SyntacticMonoid
public import Linglib.Core.Algebra.Group.Pseudovariety
public import Mathlib.Order.BooleanSubalgebra

/-!
# Varieties of languages

A *variety of languages* assigns to each alphabet a Boolean algebra of regular languages, closed
under quotients by words and under inverse images of homomorphisms of free monoids. The *languages*
of a pseudovariety `V` of finite monoids over `α` are those whose syntactic monoid lies in `V`,
equivalently those recognized by a member of `V`. This file shows that they form a variety of
languages.

## Main definitions

* `Monoid.Pseudovariety.languages`: the Boolean algebra of languages over `α` whose syntactic
  monoid lies in `V`.
* `Monoid.LanguageVariety`: a variety of languages.
* `Monoid.Pseudovariety.toLanguageVariety`: the variety of languages of a pseudovariety.

## Main results

* `Monoid.Pseudovariety.mem_languages_iff_exists_recognizes`: the languages of `V` are those
  recognized by a member of `V`.
* `Monoid.Pseudovariety.mem_languages_top`: the languages of the pseudovariety of all finite
  monoids are the regular languages.
* `Monoid.Pseudovariety.languages_bot`: the languages of the trivial pseudovariety are the empty
  and the full language.
* `Monoid.Pseudovariety.comap_mem_languages`: the languages of `V` are closed under inverse images
  of homomorphisms of free monoids.

## Implementation notes

The languages of `V` over `α` are the inverse image, under `FreeMonoid.toList ⁻¹' ·`, of the sets
saturated by the filter `V.conFilter (FreeMonoid α)` of congruences with quotient in `V`. The
Boolean operations come from `Con.saturated`.

## References

* [eilenberg-1976]
* [pin-mfa]
-/

@[expose] public section

universe u

namespace Monoid.Pseudovariety

open Language

variable {V : Pseudovariety.{u}} {α β : Type u} {L : Language α}

variable (V) in
/-- The *languages* of a pseudovariety `V` over `α` are those whose syntactic monoid lies in `V`.
They form a Boolean subalgebra of `Language α`. -/
def languages (α : Type u) : BooleanSubalgebra (Language α) :=
  (Con.saturated (V.conFilter (FreeMonoid α))).comap
    (CompleteLatticeHom.setPreimage FreeMonoid.toList).toBoundedLatticeHom

@[simp] theorem mem_languages : L ∈ V.languages α ↔ V.mem L.SyntacticMonoid := Iff.rfl

theorem isRegular_of_mem_languages (h : L ∈ V.languages α) : L.IsRegular :=
  .of_finite_syntacticMonoid (V.finite_of_mem h)

/-- A language recognized by a member of `V` is a language of `V`, since its syntactic monoid
divides the recognizer. -/
theorem mem_languages_of_recognizes {N : Type u} [Monoid N] (hN : V.mem N)
    {η : FreeMonoid α →* N} (h : Recognizes η L) : L ∈ V.languages α :=
  V.mem_of_isSubquotient h.syntacticMonoid_isSubquotient hN

/-- The languages of `V` are those recognized by a member of `V`. -/
theorem mem_languages_iff_exists_recognizes : L ∈ V.languages α ↔
    ∃ (N : Type u) (_ : Monoid N) (η : FreeMonoid α →* N), V.mem N ∧ Recognizes η L :=
  ⟨fun h ↦ ⟨_, _, _, h, L.recognizes_toSyntacticMonoid⟩,
    fun ⟨_, _, _, hN, h⟩ ↦ mem_languages_of_recognizes hN h⟩

/-- The languages of the pseudovariety of all finite monoids are the regular languages. -/
@[simp] theorem mem_languages_top : L ∈ (⊤ : Pseudovariety.{u}).languages α ↔ L.IsRegular := by
  rw [mem_languages, mem_top, isRegular_iff_finite_syntacticMonoid]

/-- The languages of the trivial pseudovariety are the empty and the full language. -/
@[simp] theorem languages_bot : (⊥ : Pseudovariety.{u}).languages α = ⊥ :=
  BooleanSubalgebra.ext fun _ ↦ by
    rw [mem_languages, mem_bot, subsingleton_syntacticMonoid_iff, BooleanSubalgebra.mem_bot]

/-- The languages of `V` are closed under inverse images of homomorphisms of free monoids. -/
theorem comap_mem_languages {L : Language β} (h : L ∈ V.languages β)
    (φ : FreeMonoid α →* FreeMonoid β) :
    stringComap φ L ∈ V.languages α :=
  mem_languages_of_recognizes h (L.recognizes_toSyntacticMonoid.comap φ)

theorem leftQuotient_mem_languages (h : L ∈ V.languages α) (u : List α) :
    L.leftQuotient u ∈ V.languages α :=
  V.mem_quotient_of_le (L.syntacticCon_le_leftQuotient u) h

theorem rightQuotient_mem_languages (h : L ∈ V.languages α) (u : List α) :
    L.rightQuotient u ∈ V.languages α :=
  V.mem_quotient_of_le (L.syntacticCon_le_rightQuotient u) h

end Monoid.Pseudovariety

namespace Monoid

open Language

/-- A *variety of languages* assigns to each alphabet a Boolean algebra of regular languages, closed
under inverse images of homomorphisms between free monoids and under left and right quotients by
words. -/
structure LanguageVariety where
  /-- The languages of the variety over each alphabet. -/
  lang : ∀ α : Type u, BooleanSubalgebra (Language α)
  /-- Every member is regular. -/
  isRegular : ∀ {α : Type u} {L : Language α}, L ∈ lang α → L.IsRegular
  /-- The inverse image of a member under a homomorphism of free monoids is a member. -/
  comap_mem : ∀ {α β : Type u} {L : Language β} (φ : FreeMonoid α →* FreeMonoid β),
    L ∈ lang β → stringComap φ L ∈ lang α
  /-- The left quotient of a member by a word is a member. -/
  leftQuotient_mem : ∀ {α : Type u} {L : Language α} (u : List α),
    L ∈ lang α → L.leftQuotient u ∈ lang α
  /-- The right quotient of a member by a word is a member. -/
  rightQuotient_mem : ∀ {α : Type u} {L : Language α} (u : List α),
    L ∈ lang α → L.rightQuotient u ∈ lang α

namespace LanguageVariety

instance : DFunLike LanguageVariety.{u} (Type u) fun α ↦ BooleanSubalgebra (Language α) where
  coe := lang
  coe_injective := by
    rintro ⟨f, _, _, _, _⟩ ⟨g, _, _, _, _⟩ (rfl : f = g); rfl

@[ext] theorem ext {𝒱 𝒲 : LanguageVariety.{u}}
    (h : ∀ (α : Type u) (L : Language α), L ∈ 𝒱 α ↔ L ∈ 𝒲 α) : 𝒱 = 𝒲 :=
  DFunLike.ext _ _ fun α ↦ BooleanSubalgebra.ext (h α)

instance : PartialOrder LanguageVariety.{u} := .lift (⇑) DFunLike.coe_injective

theorem le_def {𝒱 𝒲 : LanguageVariety.{u}} :
    𝒱 ≤ 𝒲 ↔ ∀ (α : Type u) ⦃L : Language α⦄, L ∈ 𝒱 α → L ∈ 𝒲 α := Iff.rfl

end LanguageVariety

/-- The languages of a pseudovariety form a variety of languages. -/
def Pseudovariety.toLanguageVariety (V : Pseudovariety.{u}) : LanguageVariety.{u} where
  lang := V.languages
  isRegular := Pseudovariety.isRegular_of_mem_languages
  comap_mem φ h := Pseudovariety.comap_mem_languages h φ
  leftQuotient_mem u h := Pseudovariety.leftQuotient_mem_languages h u
  rightQuotient_mem u h := Pseudovariety.rightQuotient_mem_languages h u

@[simp] theorem Pseudovariety.toLanguageVariety_apply (V : Pseudovariety.{u}) (α : Type u) :
    V.toLanguageVariety α = V.languages α := rfl

end Monoid
