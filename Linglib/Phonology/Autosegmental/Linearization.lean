/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.GroupTheory.FreeGroup.FreeMonoid
public import Linglib.Phonology.Autosegmental.Basic

/-!
# Linear encodings of autosegmental representations

A linear encoding writes each autosegmental representation as a single string. Kornai calls it
invertible when distinct representations receive distinct strings, and compositional when the
string of a concatenation is the concatenation of the strings, `E (X * Y) = E X * E Y`. On a
single tier the word itself is such an encoding. Wiebe showed that no linear encoding is both
once one tier carries two labels and another tier carries a third. A label alone on one tier and
a label alone on another tier commute under concatenation, since they share no tier, so a
compositional encoding sends them to commuting strings. In a free monoid, two strings that
commute with one nonempty string commute with each other, so the encoding sends the two orders of
two labels on one tier to the same string.

## Main results

* `AR.wordHom_injective`: on a single tier, the word is an injective monoid homomorphism.
* `AR.not_injective_mulHom_freeMonoid`: no multiplicative map from representations to strings
  is injective.

## Implementation notes

An encoding is a multiplicative map `AR τ →ₙ* FreeMonoid α`, with no condition on the empty
representation, as Wiebe defines compositionality.

## References

* [kornai-1995]
* [wiebe-1992]
-/

@[expose] public section

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*}

/-- On a single tier, a representation is determined by its word. -/
theorem wordHom_injective [Subsingleton ι] (i : ι) : Function.Injective (wordHom (τ := τ) i) :=
  fun X Y h ↦ ext (funext fun k ↦ Subsingleton.elim i k ▸ congrArg FreeMonoid.toList h)
    fun k l p q ↦ by simp [Subsingleton.elim l k, Link, lines_self]

/-- No multiplicative map from representations to strings is injective when one tier carries two
labels and another tier a third. -/
theorem not_injective_mulHom_freeMonoid {α : Type*} (f : AR τ →ₙ* FreeMonoid α) {i j : ι}
    (hij : i ≠ j) {x y : τ i} (hxy : x ≠ y) (z : τ j) : ¬ Function.Injective f := by
  classical
  intro hf
  let single (k : ι) (a : τ k) : AR τ := ofWords (Function.update (fun _ ↦ []) k [a])
  have word_single (k : ι) (a : τ k) : (single k a).word k = [a] := by simp [single]
  have support_single (k : ι) (a : τ k) : (single k a).support = {k} := by
    ext l
    rcases eq_or_ne l k with rfl | h
    · simp [word_single]
    · simp [single, h]
  have hcomm {a : τ i} : Commute (single i a) (single j z) :=
    commute_of_disjoint_support <| by
      rw [support_single, support_single]
      exact Set.disjoint_singleton.2 hij
  have hfz : f (single j z) ≠ 1 := fun h ↦ by
    have := congrArg (fun X ↦ ((X : AR τ).word j).length)
      (hf (show f (single j z * single j z) = f (single j z) by rw [map_mul, h, one_mul]))
    simp [word_single] at this
  have hxy' := congrArg (fun X ↦ (X : AR τ).word i) <| hf <| show
      f (single i x * single i y) = f (single i y * single i x) by
    rw [map_mul, map_mul]
    exact (FreeMonoid.commute_trans (hcomm.map f) (hcomm.symm.map f) hfz).eq
  simp [word_single] at hxy'
  exact hxy hxy'.1

end Autosegmental.AR
