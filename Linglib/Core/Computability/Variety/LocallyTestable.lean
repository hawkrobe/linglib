/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Algebra.Group.LocallyIdempotent
public import Linglib.Core.Computability.LocallyTestable
public import Linglib.Core.Computability.Variety.Definite

/-!
# The syntactic semigroup of a locally testable language

The syntactic semigroup of a locally testable language is locally idempotent and locally
commutative: for an idempotent `e`, the elements `e * s * e` are idempotent and commute with one
another. An idempotent is the class of arbitrarily long words, and around a word `x` of length at
least `k - 1` the `k`-test vector of `x ++ s ++ x ++ t ++ x` records only the factors of
`x ++ s ++ x` and of `x ++ t ++ x`.

## Main results

* `Language.IsLocallyTestable.isLocallyIdempotent_syntacticSemigroup`,
  `Language.IsLocallyTestable.isLocallyCommutative_syntacticSemigroup`: the syntactic semigroup of
  a locally testable language is locally idempotent and locally commutative.

## TODO

The converse, that a language over a finite alphabet whose syntactic semigroup is finite, locally
idempotent and locally commutative is locally testable, is the theorem of Brzozowski and Simon and
of McNaughton. It is not proved.

## References

* [pin-mfa]
-/

@[expose] public section

namespace Language

open FreeSemigroup

variable {α : Type*} {L : Language α} {k : ℕ}

theorem IsLocallyTestable.isLocallyIdempotent_syntacticSemigroup (h : L.IsLocallyTestable k) :
    Semigroup.IsLocallyIdempotent L.SyntacticSemigroup :=
  .of_map_mul_map_mul_map_eq (k := k) L.toSyntacticSemigroup_surjective fun w hw s ↦ by
    obtain ⟨u, rfl⟩ := L.toSyntacticSemigroup_surjective s
    simp only [← map_mul]
    rw [toSyntacticSemigroup_eq_iff, syntacticSemigroupCon_iff, syntacticCon_iff]
    refine fun x y ↦ h (List.kTestVector_append_congr (List.kTestVector_append_congr rfl ?_) rfl)
    simp only [map_mul, FreeMonoid.toList_mul]
    exact List.kTestVector_local_idem (by rw [length_toList_toFreeMonoid]; omega) _

theorem IsLocallyTestable.isLocallyCommutative_syntacticSemigroup (h : L.IsLocallyTestable k) :
    Semigroup.IsLocallyCommutative L.SyntacticSemigroup :=
  .of_map_mul_map_mul_map_eq (k := k) L.toSyntacticSemigroup_surjective fun w hw s t ↦ by
    obtain ⟨u, rfl⟩ := L.toSyntacticSemigroup_surjective s
    obtain ⟨v, rfl⟩ := L.toSyntacticSemigroup_surjective t
    simp only [← map_mul]
    rw [toSyntacticSemigroup_eq_iff, syntacticSemigroupCon_iff, syntacticCon_iff]
    refine fun x y ↦ h (List.kTestVector_append_congr (List.kTestVector_append_congr rfl ?_) rfl)
    simp only [map_mul, FreeMonoid.toList_mul]
    exact List.kTestVector_local_comm (by rw [length_toList_toFreeMonoid]; omega) _ _

end Language
