/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Semiring
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Computability.Language
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Languages as sets of words, and string homomorphisms

Mirror of `Mathlib/Computability/Language.lean`. A language over `α` is a subset of the free
monoid on `α`, added by union and multiplied by concatenation. A homomorphism
`φ : FreeMonoid α →* FreeMonoid β` acts on languages by direct image, which is a homomorphism of
semirings, and by inverse image, which is a homomorphism of Boolean algebras. [UPSTREAM]

## Main definitions

* `Language.equivSetSemiring`: `Language α` is `SetSemiring (FreeMonoid α)`.
* `Language.wordsHom`: a language as a set of elements of the free monoid, as a homomorphism of
  Boolean algebras.
* `Language.stringMap`: the image of a language under a homomorphism of free monoids, as a
  homomorphism of semirings.
* `Language.stringComap`: the inverse image of a language under a homomorphism of free monoids, as
  a homomorphism of Boolean algebras.

## Main results

* `Language.stringMap_comp`: the image under a composite is the composite of the images.
* `Language.stringMap_map`: on a map of letters, `Language.stringMap` is `Language.map`.

## References

* [hopcroft-motwani-ullman-2000]
-/

@[expose] public section

variable {α β γ : Type*}

namespace Language

@[simp] theorem mem_singleton_iff {x y : List α} : x ∈ ({y} : Language α) ↔ x = y := Iff.rfl

/-- A language over `α` is a subset of the free monoid on `α`, with union as addition and
concatenation as multiplication. -/
def equivSetSemiring : Language α ≃+* SetSemiring (FreeMonoid α) where
  toFun L := .ofSet (FreeMonoid.toList ⁻¹' L)
  invFun s := FreeMonoid.ofList ⁻¹' s.toSet
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' L M := by
    rw [← SetSemiring.ofSet_mul]
    congr 1
    ext x
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨.ofList a, ha, .ofList b, hb, congrArg FreeMonoid.ofList h⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a.toList, ha, b.toList, hb, congrArg FreeMonoid.toList h⟩⟩
  map_add' _ _ := rfl

/-- A language as a set of elements of the free monoid, as a homomorphism of Boolean algebras. -/
def wordsHom : BoundedLatticeHom (Language α) (Set (FreeMonoid α)) where
  toFun L := FreeMonoid.toList ⁻¹' L
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp] theorem wordsHom_apply (L : Language α) : wordsHom L = FreeMonoid.toList ⁻¹' L := rfl

/-- The image of a language under a string homomorphism `φ`: `SetSemiring.imageHom φ` read through
`Language.equivSetSemiring`. -/
noncomputable def stringMap (φ : FreeMonoid α →* FreeMonoid β) : Language α →+* Language β :=
  equivSetSemiring.symm.toRingHom.comp ((SetSemiring.imageHom φ).comp equivSetSemiring.toRingHom)

@[simp] theorem mem_stringMap {φ : FreeMonoid α →* FreeMonoid β} {L : Language α}
    {w : List β} : w ∈ stringMap φ L ↔ ∃ v ∈ L, (φ (.ofList v)).toList = w :=
  ⟨fun ⟨x, hx, h⟩ ↦ ⟨x.toList, hx, congrArg FreeMonoid.toList h⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨.ofList v, hv, congrArg FreeMonoid.ofList h⟩⟩

@[simp] theorem stringMap_id : stringMap (MonoidHom.id (FreeMonoid α)) = RingHom.id _ := by
  simp [stringMap]

theorem stringMap_comp (ψ : FreeMonoid β →* FreeMonoid γ) (φ : FreeMonoid α →* FreeMonoid β) :
    stringMap (ψ.comp φ) = (stringMap ψ).comp (stringMap φ) :=
  RingHom.ext fun _ ↦ by simp [stringMap, SetSemiring.imageHom_comp]

/-- On a map of letters, `stringMap` is `Language.map`. -/
@[simp] theorem stringMap_map (f : α → β) : stringMap (FreeMonoid.map f) = map f :=
  RingHom.ext fun _ ↦ Language.ext fun _ ↦ mem_stringMap

/-- The inverse image of a language under a string homomorphism `φ`, as a homomorphism of Boolean
algebras. -/
def stringComap (φ : FreeMonoid α →* FreeMonoid β) :
    BoundedLatticeHom (Language β) (Language α) where
  toFun L := {w | (φ (.ofList w)).toList ∈ L}
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp] theorem mem_stringComap {φ : FreeMonoid α →* FreeMonoid β} {L : Language β}
    {w : List α} : w ∈ stringComap φ L ↔ (φ (.ofList w)).toList ∈ L := Iff.rfl

end Language
