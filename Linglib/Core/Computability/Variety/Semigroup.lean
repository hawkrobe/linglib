/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Computability.Variety.Semigroup`.
-/
module

public import Linglib.Core.Computability.SyntacticSemigroup
public import Linglib.Core.Algebra.Group.Pseudovariety
public import Mathlib.Order.BooleanSubalgebra

/-!
# Languages of a pseudovariety of semigroups

The *languages* of a pseudovariety `V` of finite semigroups over `α` are those whose syntactic
semigroup lies in `V`, equivalently those whose syntactic congruence on the free semigroup contains
the kernel of a homomorphism into a member of `V`. They form a Boolean algebra of regular languages
closed under quotients by words. These are Eilenberg's languages of nonempty words.

## Main definitions

* `Semigroup.Pseudovariety.languages`: the Boolean algebra of languages over `α` whose syntactic
  semigroup lies in `V`.

## Main results

* `Semigroup.Pseudovariety.mem_languages_iff_exists_ker_le`: the languages of `V` are those whose
  syntactic congruence contains the kernel of a homomorphism into a member of `V`.
* `Semigroup.Pseudovariety.insert_nil_mem_languages_iff`: adjoining the empty word to a language
  does not change whether it is a language of `V`.
* `Semigroup.Pseudovariety.comap_mem_languages`: the languages of `V` are closed under inverse
  images of homomorphisms of free semigroups.

## Implementation notes

A language of nonempty words is represented by any language with the same nonempty words, since
the syntactic semigroup does not see the empty word. A free semigroup has no erasing
homomorphisms, so the languages are closed only under inverse images of homomorphisms between free
semigroups.

## References

* [eilenberg-1976]
* [pin-mfa]
-/

@[expose] public section

universe u

namespace Semigroup.Pseudovariety

open Language

variable {V : Pseudovariety.{u}} {α β : Type u} {L : Language α}

variable (V) in
/-- The *languages* of a pseudovariety `V` of finite semigroups over `α` are those whose syntactic
semigroup lies in `V`. They form a Boolean subalgebra of `Language α`. -/
def languages (α : Type u) : BooleanSubalgebra (Language α) :=
  (Con.saturated (V.conFilter (FreeSemigroup α))).comap
    (CompleteLatticeHom.setPreimage fun u : FreeSemigroup α ↦
      u.toFreeMonoid.toList).toBoundedLatticeHom

@[simp] theorem mem_languages : L ∈ V.languages α ↔ V.mem L.SyntacticSemigroup := Iff.rfl

theorem isRegular_of_mem_languages (h : L ∈ V.languages α) : L.IsRegular :=
  .of_finite_syntacticSemigroup (V.finite_of_mem h)

/-- A language whose syntactic congruence contains the kernel of a homomorphism into a member of
`V` is a language of `V`. -/
theorem mem_languages_of_ker_le {T : Type u} [Semigroup T] (hT : V.mem T)
    {η : FreeSemigroup α →ₙ* T} (h : Con.ker η ≤ L.syntacticSemigroupCon) : L ∈ V.languages α :=
  V.mem_quotient_of_le h (V.mem_quotient_ker η hT)

/-- The languages of `V` are those whose syntactic congruence contains the kernel of a homomorphism
into a member of `V`. -/
theorem mem_languages_iff_exists_ker_le : L ∈ V.languages α ↔
    ∃ (T : Type u) (_ : Semigroup T) (η : FreeSemigroup α →ₙ* T),
      V.mem T ∧ Con.ker η ≤ L.syntacticSemigroupCon :=
  ⟨fun h ↦ ⟨_, _, _, h, L.ker_toSyntacticSemigroup.le⟩,
    fun ⟨_, _, _, hT, h⟩ ↦ mem_languages_of_ker_le hT h⟩

/-- Whether a language of `V` contains the empty word is invisible to `V`. -/
@[simp] theorem insert_nil_mem_languages_iff :
    insert [] L ∈ V.languages α ↔ L ∈ V.languages α :=
  .of_eq <| congrArg (fun c : Con (FreeSemigroup α) ↦ V.mem c.Quotient)
    syntacticSemigroupCon_insert_nil

/-- The languages of `V` are closed under inverse images of homomorphisms of free semigroups: a
language whose nonempty words are the inverse image of those of a member is a member. -/
theorem comap_mem_languages {L : Language β} {L' : Language α} (h : L ∈ V.languages β)
    (φ : FreeSemigroup α →ₙ* FreeSemigroup β) (hL' : L'.nonemptyWords = φ ⁻¹' L.nonemptyWords) :
    L' ∈ V.languages α :=
  have ⟨P, hP⟩ := Con.ker_le_syntactic_iff.1 L.ker_toSyntacticSemigroup.le
  mem_languages_of_ker_le (η := L.toSyntacticSemigroup.comp φ) h <|
    Con.ker_le_syntactic_iff.2 ⟨P, hL'.trans (congrArg (φ ⁻¹' ·) hP)⟩

theorem leftQuotient_mem_languages (h : L ∈ V.languages α) (u : List α) :
    L.leftQuotient u ∈ V.languages α :=
  V.mem_quotient_of_le (L.syntacticSemigroupCon_le_leftQuotient u) h

theorem rightQuotient_mem_languages (h : L ∈ V.languages α) (u : List α) :
    L.rightQuotient u ∈ V.languages α :=
  V.mem_quotient_of_le (L.syntacticSemigroupCon_le_rightQuotient u) h

end Semigroup.Pseudovariety
