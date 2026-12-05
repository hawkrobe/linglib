/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Computability.SyntacticSemigroup`.
-/
module

public import Linglib.Core.Computability.SyntacticMonoid
public import Linglib.Core.GroupTheory.Congruence.Hom
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup

/-!
# The syntactic semigroup of a language

The *syntactic semigroup* of a language `L` is the quotient of the free semigroup, whose elements
are the nonempty words, by the syntactic congruence of the set of nonempty words of `L`. That
congruence is the restriction of the syntactic congruence of the free monoid, so the syntactic
semigroup embeds in the syntactic monoid, which has at most one more element, the class of the
empty word.

The definite, reverse definite and locally trivial pseudovarieties consist of semigroups, since a
monoid satisfying any of the three conditions is trivial, so their languages are read off the
syntactic semigroup.

## Main definitions

* `Language.nonemptyWords`, `Language.nonemptyWordsHom`: the nonempty words of a language as a
  subset of the free semigroup, and as a homomorphism of Boolean algebras.
* `Language.syntacticSemigroupCon`: the syntactic congruence of a language on the free semigroup.
* `Language.SyntacticSemigroup`, `Language.toSyntacticSemigroup`: the syntactic semigroup and the
  homomorphism from the free semigroup onto it.
* `Language.syntacticSemigroupToMonoid`: the embedding of the syntactic semigroup in the syntactic
  monoid.
* `Language.syntacticSemigroupReverseEquiv`: the syntactic semigroup of the reversal of `L` is the
  opposite of the syntactic semigroup of `L`.

## Main results

* `Language.syntacticSemigroupCon_eq_comap`: the syntactic congruence on the free semigroup is the
  restriction of the syntactic congruence on the free monoid.
* `Language.syntacticSemigroupToMonoid_injective`: the syntactic semigroup embeds in the syntactic
  monoid.
* `Language.isRegular_iff_finite_syntacticSemigroup`: a language is regular exactly when its
  syntactic semigroup is finite.
* `Language.syntacticSemigroupCon_insert_nil`: adjoining the empty word to a language leaves its
  syntactic congruence on the free semigroup unchanged.

## References

* [eilenberg-1976]
* [pin-mfa]
-/

@[expose] public section

namespace Language

open FreeSemigroup

variable {α : Type*} {L : Language α}

/-! ### The syntactic congruence and semigroup -/

/-- The *nonempty words* of `L`, as a subset of the free semigroup. -/
def nonemptyWords (L : Language α) : Set (FreeSemigroup α) :=
  toFreeMonoid ⁻¹' (FreeMonoid.toList ⁻¹' L)

@[simp] theorem mem_nonemptyWords {u : FreeSemigroup α} :
    u ∈ L.nonemptyWords ↔ u.toFreeMonoid.toList ∈ L := Iff.rfl

@[simp] theorem nonemptyWords_insert_nil : (insert [] L).nonemptyWords = L.nonemptyWords :=
  Set.ext fun u ↦ Set.mem_insert_iff.trans <|
    or_iff_right (FreeMonoid.toListEquiv.injective.ne u.toFreeMonoid_ne_one)

/-- The nonempty words of a language, as a homomorphism of Boolean algebras. -/
def nonemptyWordsHom : BoundedLatticeHom (Language α) (Set (FreeSemigroup α)) where
  toFun := nonemptyWords
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp] theorem nonemptyWordsHom_apply (L : Language α) :
    nonemptyWordsHom L = L.nonemptyWords := rfl

/-- The *syntactic congruence* of `L` on the free semigroup is the syntactic congruence of the
nonempty words of `L`. -/
def syntacticSemigroupCon (L : Language α) : Con (FreeSemigroup α) :=
  Con.syntactic L.nonemptyWords

/-- The *syntactic semigroup* of `L` is the quotient of `FreeSemigroup α` by the syntactic
congruence. -/
abbrev SyntacticSemigroup (L : Language α) := (syntacticSemigroupCon L).Quotient

/-- The *syntactic morphism* of `L` projects `FreeSemigroup α` onto the syntactic semigroup. -/
def toSyntacticSemigroup (L : Language α) : FreeSemigroup α →ₙ* L.SyntacticSemigroup :=
  Con.mkMulHom (syntacticSemigroupCon L)

theorem toSyntacticSemigroup_eq_iff {u v : FreeSemigroup α} :
    L.toSyntacticSemigroup u = L.toSyntacticSemigroup v ↔ L.syntacticSemigroupCon u v :=
  Con.eq _

theorem toSyntacticSemigroup_surjective (L : Language α) :
    Function.Surjective L.toSyntacticSemigroup :=
  Con.mkMulHom_surjective

theorem ker_toSyntacticSemigroup (L : Language α) :
    Con.ker L.toSyntacticSemigroup = L.syntacticSemigroupCon :=
  Con.ker_mkMulHom_eq _

/-! ### Relation to the syntactic monoid -/

/-- The syntactic congruence of `L` on the free semigroup is the restriction of its syntactic
congruence on the free monoid, since every word is empty or nonempty. -/
theorem syntacticSemigroupCon_eq_comap :
    L.syntacticSemigroupCon = L.syntacticCon.comap toFreeMonoid (map_mul _) :=
  (Con.comap_syntactic eq_one_or_toFreeMonoid (FreeMonoid.toList ⁻¹' L)).symm

theorem syntacticSemigroupCon_iff {u v : FreeSemigroup α} :
    L.syntacticSemigroupCon u v ↔ L.syntacticCon u.toFreeMonoid v.toFreeMonoid := by
  rw [syntacticSemigroupCon_eq_comap]; rfl

/-- The syntactic congruence of `L` on the free semigroup is the kernel of the map sending a
nonempty word to its class in the syntactic monoid. -/
theorem syntacticSemigroupCon_eq_ker (L : Language α) :
    L.syntacticSemigroupCon = Con.ker (L.toSyntacticMonoid.toMulHom.comp toFreeMonoid) :=
  Con.ext fun _ _ ↦ syntacticSemigroupCon_iff.trans toSyntacticMonoid_eq_iff.symm

/-- The embedding of the syntactic semigroup into the syntactic monoid sends the class of a
nonempty word to its class in the monoid. -/
def syntacticSemigroupToMonoid (L : Language α) : L.SyntacticSemigroup →ₙ* L.SyntacticMonoid :=
  L.syntacticSemigroupCon.liftMulHom _ L.syntacticSemigroupCon_eq_ker.le

@[simp] theorem syntacticSemigroupToMonoid_apply (L : Language α) (u : FreeSemigroup α) :
    L.syntacticSemigroupToMonoid (L.toSyntacticSemigroup u) =
      L.toSyntacticMonoid u.toFreeMonoid := rfl

theorem syntacticSemigroupToMonoid_mk (L : Language α) (a : α) (l : List α) :
    L.syntacticSemigroupToMonoid (L.toSyntacticSemigroup ⟨a, l⟩) = L.syntacticClass (a :: l) := by
  rw [syntacticSemigroupToMonoid_apply, toFreeMonoid_mk_eq_cons]; rfl

theorem syntacticSemigroupToMonoid_injective (L : Language α) :
    Function.Injective L.syntacticSemigroupToMonoid :=
  Con.liftMulHom_injective_iff.2 L.syntacticSemigroupCon_eq_ker

instance [Finite L.SyntacticMonoid] : Finite L.SyntacticSemigroup :=
  .of_injective _ L.syntacticSemigroupToMonoid_injective

theorem eq_one_or_mem_range_syntacticSemigroupToMonoid (L : Language α) (s : L.SyntacticMonoid) :
    s = 1 ∨ s ∈ Set.range L.syntacticSemigroupToMonoid := by
  obtain ⟨x, rfl⟩ := Con.mk'_surjective s
  rcases eq_one_or_toFreeMonoid x with rfl | ⟨u, rfl⟩
  exacts [.inl (map_one _), .inr ⟨L.toSyntacticSemigroup u, rfl⟩]

theorem finite_syntacticMonoid_of_finite_syntacticSemigroup (L : Language α)
    [Finite L.SyntacticSemigroup] : Finite L.SyntacticMonoid :=
  Set.finite_univ_iff.mp <| ((Set.finite_range L.syntacticSemigroupToMonoid).insert 1).subset
    fun s _ ↦ L.eq_one_or_mem_range_syntacticSemigroupToMonoid s

/-! ### Reversal -/

/-- Sending a nonempty word to the syntactic class of its reversal is a homomorphism to the
opposite of the syntactic semigroup. -/
def reverseSyntacticSemigroupHom (L : Language α) :
    FreeSemigroup α →ₙ* L.SyntacticSemigroupᵐᵒᵖ :=
  FreeSemigroup.lift fun a ↦ .op (L.toSyntacticSemigroup (.of a))

theorem syntacticSemigroupToMonoid_unop_reverseSyntacticSemigroupHom (L : Language α)
    (u : FreeSemigroup α) :
    L.syntacticSemigroupToMonoid (L.reverseSyntacticSemigroupHom u).unop =
      L.syntacticClass u.toFreeMonoid.toList.reverse := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 a => rfl
  | ih2 x y hx hy => simp [map_mul, hx, hy, FreeMonoid.toList_mul]

theorem ker_reverseSyntacticSemigroupHom (L : Language α) :
    Con.ker L.reverseSyntacticSemigroupHom = L.reverse.syntacticSemigroupCon :=
  Con.ext fun u v ↦ by
    rw [Con.ker_rel, ← MulOpposite.unop_inj, ← L.syntacticSemigroupToMonoid_injective.eq_iff,
      syntacticSemigroupToMonoid_unop_reverseSyntacticSemigroupHom,
      syntacticSemigroupToMonoid_unop_reverseSyntacticSemigroupHom,
      ← syntacticClass_reverse_eq_iff, syntacticSemigroupCon_iff, ← toSyntacticMonoid_eq_iff]
    rfl

theorem reverseSyntacticSemigroupHom_surjective (L : Language α) :
    Function.Surjective L.reverseSyntacticSemigroupHom := fun x ↦ by
  obtain ⟨u, hu⟩ := L.toSyntacticSemigroup_surjective x.unop
  rw [← MulOpposite.op_unop x, ← hu]
  clear hu
  induction u using FreeSemigroup.recOnMul with
  | ih1 a => exact ⟨.of a, rfl⟩
  | ih2 x y hx hy =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hx, hy
    exact ⟨b * a, by rw [map_mul, map_mul, MulOpposite.op_mul, ha, hb]⟩

/-- The syntactic semigroup of the reversal of a language is the opposite of its syntactic
semigroup. -/
noncomputable def syntacticSemigroupReverseEquiv (L : Language α) :
    L.reverse.SyntacticSemigroup ≃* L.SyntacticSemigroupᵐᵒᵖ :=
  .ofBijective (L.reverse.syntacticSemigroupCon.liftMulHom L.reverseSyntacticSemigroupHom
      L.ker_reverseSyntacticSemigroupHom.ge)
    ⟨Con.liftMulHom_injective_iff.2 L.ker_reverseSyntacticSemigroupHom.symm,
      Con.liftMulHom_surjective_of_surjective _ L.reverseSyntacticSemigroupHom_surjective⟩

@[simp] theorem syntacticSemigroupReverseEquiv_apply (L : Language α) (u : FreeSemigroup α) :
    L.syntacticSemigroupReverseEquiv (L.reverse.toSyntacticSemigroup u) =
      L.reverseSyntacticSemigroupHom u := rfl

/-! ### Myhill–Nerode -/

theorem IsRegular.finite_syntacticSemigroup (h : L.IsRegular) : Finite L.SyntacticSemigroup :=
  haveI := IsRegular.finite_syntacticMonoid h
  inferInstance

theorem IsRegular.of_finite_syntacticSemigroup (h : Finite L.SyntacticSemigroup) : L.IsRegular :=
  IsRegular.of_finite_syntacticMonoid L.finite_syntacticMonoid_of_finite_syntacticSemigroup

/-- A language is regular exactly when its syntactic semigroup is finite. -/
theorem isRegular_iff_finite_syntacticSemigroup :
    L.IsRegular ↔ Finite L.SyntacticSemigroup :=
  ⟨IsRegular.finite_syntacticSemigroup, IsRegular.of_finite_syntacticSemigroup⟩

/-! ### Quotients -/

theorem syntacticSemigroupCon_le_leftQuotient (L : Language α) (u : List α) :
    L.syntacticSemigroupCon ≤ (L.leftQuotient u).syntacticSemigroupCon := fun {_ _} h ↦
  syntacticSemigroupCon_iff.2 (L.syntacticCon_le_leftQuotient u (syntacticSemigroupCon_iff.1 h))

theorem syntacticSemigroupCon_le_rightQuotient (L : Language α) (u : List α) :
    L.syntacticSemigroupCon ≤ (L.rightQuotient u).syntacticSemigroupCon := fun {_ _} h ↦
  syntacticSemigroupCon_iff.2 (L.syntacticCon_le_rightQuotient u (syntacticSemigroupCon_iff.1 h))

/-- Adjoining the empty word leaves the syntactic congruence unchanged, since the congruence
sees only nonempty words. -/
theorem syntacticSemigroupCon_insert_nil :
    (insert [] L).syntacticSemigroupCon = L.syntacticSemigroupCon :=
  congrArg Con.syntactic nonemptyWords_insert_nil

end Language
