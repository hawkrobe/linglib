/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Algebra.Group.LocallyTrivial

/-!
# Locally idempotent and locally commutative semigroups

For an idempotent `e` of a semigroup `S`, the elements `e * s * e` form the *local subsemigroup*
of `S` at `e`, a monoid with identity `e`. A semigroup is *locally idempotent* when every element
of every local subsemigroup is idempotent, and *locally commutative* when the elements of each
local subsemigroup commute. A semigroup with both properties has semilattices for its local
subsemigroups. A locally trivial semigroup, whose local subsemigroups are single points, has both.

Each condition follows from an equation on long products, which is the form in which the
syntactic semigroup of a language is shown to satisfy it.

## Main definitions

* `Semigroup.IsLocallyIdempotent`: every `e * s * e` with `e` idempotent is idempotent.
* `Semigroup.IsLocallyCommutative`: `e * s * e` and `e * t * e` commute for every idempotent `e`.

## Main results

* `Semigroup.IsLocallyIdempotent.of_map_mul_map_mul_map_eq`,
  `Semigroup.IsLocallyCommutative.of_map_mul_map_mul_map_eq`: a semigroup whose products beyond
  some length satisfy the equation of the class belongs to the class.
* `Semigroup.IsLocallyTrivial.isLocallyIdempotent`,
  `Semigroup.IsLocallyTrivial.isLocallyCommutative`: locally trivial semigroups have both
  properties.

## References

* [pin-mfa]
-/

@[expose] public section

namespace Semigroup

variable {S T : Type*} [Semigroup S] [Semigroup T]

/-- A semigroup is *locally idempotent* when `e * s * e` is idempotent for every idempotent
`e`. -/
def IsLocallyIdempotent (S : Type*) [Semigroup S] : Prop :=
  ∀ e : S, IsIdempotentElem e → ∀ s : S, IsIdempotentElem (e * s * e)

/-- A semigroup is *locally commutative* when `e * s * e` and `e * t * e` commute for every
idempotent `e`. -/
def IsLocallyCommutative (S : Type*) [Semigroup S] : Prop :=
  ∀ e : S, IsIdempotentElem e → ∀ s t : S, Commute (e * s * e) (e * t * e)

theorem IsLocallyTrivial.isLocallyIdempotent (h : IsLocallyTrivial S) : IsLocallyIdempotent S :=
  fun e he s ↦ by rw [h e he s]; exact he

theorem IsLocallyTrivial.isLocallyCommutative (h : IsLocallyTrivial S) :
    IsLocallyCommutative S :=
  fun e he s t ↦ by rw [h e he s, h e he t]

theorem IsLocallyIdempotent.of_injective {f : S →ₙ* T} (hf : Function.Injective f)
    (h : IsLocallyIdempotent T) : IsLocallyIdempotent S := fun e he s ↦ hf <| by
  simpa only [map_mul] using (h (f e) (he.map f) (f s)).eq

theorem IsLocallyCommutative.of_injective {f : S →ₙ* T} (hf : Function.Injective f)
    (h : IsLocallyCommutative T) : IsLocallyCommutative S := fun e he s t ↦ hf <| by
  simpa only [map_mul] using (h (f e) (he.map f) (f s) (f t)).eq

/-! ### Long products -/

variable {α : Type*} {f : FreeSemigroup α →ₙ* S} {k : ℕ}

/-- A semigroup in which every product `x` of at least `k` generators satisfies
`x * s * x * s * x = x * s * x` is locally idempotent. -/
theorem IsLocallyIdempotent.of_map_mul_map_mul_map_eq (hf : Function.Surjective f)
    (h : ∀ w, k ≤ w.length → ∀ s, f w * s * f w * s * f w = f w * s * f w) :
    IsLocallyIdempotent S := by
  intro e he s
  obtain ⟨u, rfl⟩ := hf e
  obtain ⟨v, hv, hfv⟩ := FreeSemigroup.exists_le_length_map_eq f he k
  have key := h v hv s
  rw [hfv] at key
  calc f u * s * f u * (f u * s * f u) = f u * s * (f u * f u) * s * f u := by
        simp only [mul_assoc]
    _ = f u * s * f u := by rw [he.eq, key]

/-- A semigroup in which every product `x` of at least `k` generators satisfies
`x * s * x * t * x = x * t * x * s * x` is locally commutative. -/
theorem IsLocallyCommutative.of_map_mul_map_mul_map_eq (hf : Function.Surjective f)
    (h : ∀ w, k ≤ w.length → ∀ s t, f w * s * f w * t * f w = f w * t * f w * s * f w) :
    IsLocallyCommutative S := by
  intro e he s t
  obtain ⟨u, rfl⟩ := hf e
  obtain ⟨v, hv, hfv⟩ := FreeSemigroup.exists_le_length_map_eq f he k
  have key := h v hv s t
  rw [hfv] at key
  calc f u * s * f u * (f u * t * f u) = f u * s * (f u * f u) * t * f u := by
        simp only [mul_assoc]
    _ = f u * t * (f u * f u) * s * f u := by rw [he.eq, key]
    _ = f u * t * f u * (f u * s * f u) := by simp only [mul_assoc]

end Semigroup
