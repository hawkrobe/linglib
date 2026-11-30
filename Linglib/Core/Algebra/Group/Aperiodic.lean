/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Algebra.Group.Aperiodic`; mathlib has `IsMulTorsion` and
`Monoid.ExponentExists` but no aperiodicity notion.
-/
module

public import Linglib.Core.Algebra.Group.IdempotentPower
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.MinMax

/-!
# Aperiodic monoids

A monoid is *aperiodic* when the powers of each element stabilize: for every `x` there is an `n`
with `x ^ (n + 1) = x ^ n`. The finite aperiodic monoids are the finite monoids all of whose
subgroups are trivial, and by Schützenberger's theorem the languages they recognize are the
star-free ones.

This file defines aperiodicity, proves that it passes to submonoids, quotients and binary
products, and proves the simplification lemma, by which `p * q * r = q` forces `p * q = q` and
`q * r = q`. For a finite monoid it gives three equivalent conditions: a single exponent
stabilizes every element, every idempotent power of `x` absorbs `x`, and every element generating
a cyclic group is idempotent.

## Main definitions

* `Monoid.IsAperiodic`: the powers of each element stabilize.

## Main results

* `Monoid.IsAperiodic.mul_eq_right`, `Monoid.IsAperiodic.mul_eq_left`: the simplification lemma.
* `Monoid.IsAperiodic.mul_eq_one_iff`: a product is `1` only when both factors are.
* `Monoid.IsAperiodic.apply_eq_apply_one`: a multiplicative map from a group into an aperiodic
  monoid is constant, so every group inside the monoid is trivial.
* `Monoid.isAperiodic_iff_subsingleton`: a cancellative monoid is aperiodic only when trivial.
* `Monoid.isAperiodic_iff_exists_forall`: a finite monoid is aperiodic exactly when one exponent
  stabilizes every element.
* `Monoid.isAperiodic_iff_forall_pow_mul_eq`: a finite monoid is aperiodic exactly when it
  satisfies $x^\omega x = x^\omega$.
* `Monoid.isAperiodic_iff_forall_isIdempotentElem`: a finite monoid is aperiodic exactly when
  `x ^ (n + 1) = x` with `n ≠ 0` forces `x` to be idempotent.

## Implementation notes

Aperiodicity is defined elementwise, as `IsMulTorsion` is, and the existence of a common exponent
is a theorem about finite monoids, as it is for torsion with `Monoid.ExponentExists`. The closure
properties and the simplification lemma then hold for every monoid.

## References

* [schutzenberger-1965]
* [pin-mfa]
-/

@[expose] public section

namespace Monoid

variable (M : Type*) [Monoid M]

/-- A monoid is *aperiodic* when the powers of each element stabilize. -/
@[to_additive
/-- An additive monoid is *aperiodic* when the multiples of each element stabilize. -/]
def IsAperiodic : Prop := ∀ x : M, ∃ n : ℕ, x ^ (n + 1) = x ^ n

variable {M} {N : Type*} [Monoid N] {x p q r : M} {m n : ℕ}

@[to_additive]
theorem pow_succ_eq_pow_of_le (h : x ^ (n + 1) = x ^ n) (hnm : n ≤ m) :
    x ^ (m + 1) = x ^ m := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [pow_succ x (k + 1), ih, ← pow_succ, ih]

/-! ### Closure properties -/

@[to_additive]
theorem IsAperiodic.of_subsingleton [Subsingleton M] : IsAperiodic M :=
  fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- The image of an aperiodic monoid under a surjective homomorphism is aperiodic. -/
@[to_additive
/-- The image of an aperiodic additive monoid under a surjective homomorphism is aperiodic. -/]
theorem IsAperiodic.of_surjective {f : M →* N} (hf : Function.Surjective f)
    (hM : IsAperiodic M) : IsAperiodic N := fun y ↦ by
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨n, hn⟩ := hM x
  exact ⟨n, by rw [← map_pow, ← map_pow, hn]⟩

/-- A monoid that embeds in an aperiodic monoid is aperiodic. -/
@[to_additive /-- An additive monoid that embeds in an aperiodic additive monoid is aperiodic. -/]
theorem IsAperiodic.of_injective {f : M →* N} (hf : Function.Injective f)
    (hN : IsAperiodic N) : IsAperiodic M := fun x ↦
  have ⟨n, hn⟩ := hN (f x)
  ⟨n, hf (by rw [map_pow, map_pow, hn])⟩

/-- The product of two aperiodic monoids is aperiodic. -/
@[to_additive /-- The product of two aperiodic additive monoids is aperiodic. -/]
theorem IsAperiodic.prod (hM : IsAperiodic M) (hN : IsAperiodic N) : IsAperiodic (M × N) :=
  fun x ↦
    have ⟨m, hm⟩ := hM x.1
    have ⟨n, hn⟩ := hN x.2
    ⟨max m n, Prod.ext (pow_succ_eq_pow_of_le hm (le_max_left m n))
      (pow_succ_eq_pow_of_le hn (le_max_right m n))⟩

/-! ### The simplification lemma -/

@[to_additive]
private theorem pow_mul_mul_pow_eq (hpqr : p * q * r = q) (k : ℕ) : p ^ k * q * r ^ k = q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', mul_assoc (p ^ k), mul_assoc (p ^ k), ← mul_assoc (p * q), hpqr,
      ← mul_assoc, ih]

/-- The *simplification lemma*, left half: in an aperiodic monoid `p * q * r = q` forces
`p * q = q` ([pin-mfa], Lemma VI.3.5). -/
@[to_additive]
theorem IsAperiodic.mul_eq_right (h : IsAperiodic M) (hpqr : p * q * r = q) : p * q = q := by
  obtain ⟨n, hn⟩ := h p
  calc p * q = p ^ (n + 1) * q * r ^ n := by
        rw [pow_succ', mul_assoc p, mul_assoc p, pow_mul_mul_pow_eq hpqr]
    _ = q := by rw [hn, pow_mul_mul_pow_eq hpqr]

/-- The *simplification lemma*, right half: in an aperiodic monoid `p * q * r = q` forces
`q * r = q` ([pin-mfa], Lemma VI.3.5). -/
@[to_additive]
theorem IsAperiodic.mul_eq_left (h : IsAperiodic M) (hpqr : p * q * r = q) : q * r = q := by
  obtain ⟨n, hn⟩ := h r
  calc q * r = p ^ n * q * r ^ (n + 1) := by rw [pow_succ, ← mul_assoc, pow_mul_mul_pow_eq hpqr]
    _ = q := by rw [hn, pow_mul_mul_pow_eq hpqr]

/-- In an aperiodic monoid a product is `1` only when both factors are. -/
@[to_additive]
theorem IsAperiodic.mul_eq_one_iff (h : IsAperiodic M) {a b : M} :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  refine ⟨fun hab ↦ ?_, by rintro ⟨rfl, rfl⟩; exact one_mul 1⟩
  have hab' : a * 1 * b = 1 := by rwa [mul_one]
  exact ⟨by simpa using h.mul_eq_right hab', by simpa using h.mul_eq_left hab'⟩

/-! ### Groups in an aperiodic monoid -/

/-- A left cancellative monoid is aperiodic exactly when it is trivial. -/
@[to_additive]
theorem isAperiodic_iff_subsingleton {G : Type*} [LeftCancelMonoid G] :
    IsAperiodic G ↔ Subsingleton G := by
  refine ⟨fun h ↦ subsingleton_of_forall_eq 1 fun x ↦ ?_, fun _ ↦ .of_subsingleton⟩
  obtain ⟨n, hn⟩ := h x
  rwa [pow_succ, mul_eq_left] at hn

/-- A multiplicative map from a group into an aperiodic monoid is constant: every group inside an
aperiodic monoid is trivial. -/
theorem IsAperiodic.apply_eq_apply_one (h : IsAperiodic M) {G : Type*} [Group G] (f : G →ₙ* M)
    (g : G) : f g = f 1 := by
  have map_pow_succ (k : ℕ) : f (g ^ (k + 1)) = f g ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, map_mul, ih, ← pow_succ]
  obtain ⟨n, hn⟩ := h (f g)
  have hn' := pow_succ_eq_pow_of_le hn n.le_succ
  rw [← map_pow_succ, ← map_pow_succ] at hn'
  calc f g = f (g ^ (n + 1 + 1)) * f (g ^ (n + 1))⁻¹ := by
        rw [← map_mul, pow_succ' g (n + 1), mul_inv_cancel_right]
    _ = f 1 := by rw [hn', ← map_mul, mul_inv_cancel]

/-- In an aperiodic monoid, an element generating a cyclic group is idempotent. -/
theorem IsAperiodic.isIdempotentElem_of_pow_succ_eq (h : IsAperiodic M) (hn : n ≠ 0)
    (hx : x ^ (n + 1) = x) : IsIdempotentElem x := by
  obtain ⟨N, hN⟩ := h x
  have key (k : ℕ) : x ^ (k * n + 1) = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Nat.add_right_comm, pow_add, ih, ← pow_succ', hx]
  have hle : N ≤ N * n + 1 := (Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero hn)).trans (by omega)
  have := pow_succ_eq_pow_of_le hN hle
  rwa [pow_succ', key, ← sq, sq] at this

/-- In an aperiodic monoid, an idempotent positive power of `x` absorbs `x`. -/
theorem IsAperiodic.pow_mul_eq_of_isIdempotentElem (h : IsAperiodic M) (hn : n ≠ 0)
    (he : IsIdempotentElem (x ^ n)) : x ^ n * x = x ^ n := by
  obtain ⟨N, hN⟩ := h x
  rw [← he.pow_eq N.add_one_ne_zero, ← pow_mul, ← pow_succ]
  exact pow_succ_eq_pow_of_le hN
    (N.le_succ.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)))

/-! ### Finite monoids -/

section Finite

variable [Finite M]

/-- In a finite aperiodic monoid a single exponent stabilizes every element. -/
@[to_additive]
theorem IsAperiodic.exists_forall_pow_succ_eq (h : IsAperiodic M) :
    ∃ n : ℕ, ∀ x : M, x ^ (n + 1) = x ^ n := by
  choose n hn using h
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max n
  exact ⟨n x₀, fun x ↦ pow_succ_eq_pow_of_le (hn x) (hx₀ x)⟩

/-- A finite monoid is aperiodic exactly when a single exponent stabilizes every element
([pin-mfa], Proposition VI.2.1). -/
@[to_additive]
theorem isAperiodic_iff_exists_forall :
    IsAperiodic M ↔ ∃ n : ℕ, ∀ x : M, x ^ (n + 1) = x ^ n :=
  ⟨IsAperiodic.exists_forall_pow_succ_eq, fun ⟨n, hn⟩ x ↦ ⟨n, hn x⟩⟩

/-- A finite monoid is aperiodic exactly when every idempotent positive power of `x` absorbs `x`,
the identity $x^\omega x = x^\omega$. -/
theorem isAperiodic_iff_forall_pow_mul_eq :
    IsAperiodic M ↔ ∀ (x : M) (n : ℕ), n ≠ 0 → IsIdempotentElem (x ^ n) → x ^ n * x = x ^ n :=
  ⟨fun h _ _ ↦ h.pow_mul_eq_of_isIdempotentElem, fun h x ↦
    have ⟨n, hn, he⟩ := exists_pos_pow_isIdempotent x
    ⟨n, (pow_succ x n).trans (h x n hn.ne' he)⟩⟩

/-- A finite monoid is aperiodic exactly when its groups are trivial: an element generating a
cyclic group, `x ^ (n + 1) = x` with `n ≠ 0`, is idempotent ([pin-mfa], Proposition VI.2.1). -/
theorem isAperiodic_iff_forall_isIdempotentElem :
    IsAperiodic M ↔ ∀ (x : M) (n : ℕ), n ≠ 0 → x ^ (n + 1) = x → IsIdempotentElem x := by
  refine ⟨fun h _ _ ↦ h.isIdempotentElem_of_pow_succ_eq, fun h x ↦ ?_⟩
  obtain ⟨n, hn, he⟩ := exists_pos_pow_isIdempotent x
  -- `x ^ (n + 1)` lies in the cyclic group with identity `x ^ n`.
  have hx : (x ^ (n + 1)) ^ (n + 1) = x ^ (n + 1) := by
    rw [pow_succ (x ^ (n + 1)) n, ← pow_mul, mul_comm, pow_mul, he.pow_eq n.succ_ne_zero,
      pow_succ x n, ← mul_assoc, he.eq]
  have hsq : x ^ (n + 1 + (n + 1)) = x ^ (n + 1) := by
    rw [pow_add]; exact h _ n hn.ne' hx
  exact ⟨n + 1, calc
    x ^ (n + 1 + 1) = x ^ n * x ^ n * x ^ 2 := by rw [he.eq, ← pow_add]
    _ = x ^ (n + 1) := by rw [← pow_add, ← pow_add, ← hsq]; congr 1; omega⟩

end Finite

end Monoid
