/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.GroupTheory.Congruence.Syntactic`.
-/
module

public import Linglib.Core.GroupTheory.Congruence.Defs
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.PFilter

/-!
# The syntactic congruence of a subset

The *syntactic congruence* of a subset `S` of a magma is the greatest congruence of which `S` is a
union of classes. In a monoid it relates `u` and `v` when no two-sided context distinguishes them,
that is when $xuy \in S \iff xvy \in S$ for all `x` and `y`. Over a free monoid or a free
semigroup it is the syntactic congruence of a language.

A set is *saturated* by a filter of congruences when its syntactic congruence lies in the filter,
that is when it is a union of classes of some member of the filter. The saturated sets form a
Boolean algebra.

## Main definitions

* `Con.syntactic`: the syntactic congruence of a subset of a magma.
* `Con.saturated`: the Boolean algebra of sets saturated by a filter of congruences.

## Main results

* `Con.le_syntactic_iff`: a congruence lies below the syntactic congruence of `S` exactly when `S`
  is a union of its classes.
* `Con.ker_le_syntactic_iff`: the kernel of a homomorphism lies below the syntactic congruence of
  `S` exactly when `S` is the inverse image of a set.
* `Con.syntactic_iff`: in a monoid, two elements are syntactically congruent exactly when no
  two-sided context distinguishes them.
* `Con.comap_syntactic`: the syntactic congruence of an inverse image is the inverse image of the
  syntactic congruence, along a homomorphism whose range together with `1` is the whole target.

## Implementation notes

The congruence is defined by its universal property, so one definition serves magmas, semigroups
and monoids, and the description by contexts is a theorem where contexts exist.

## References

* [pin-mfa]
-/

@[expose] public section

namespace Con

section Mul

variable {M N F : Type*} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N]
  {S T : Set M} {c : Con M} {u v : M}

/-- The *syntactic congruence* of `S` is the greatest congruence of which `S` is a union of
classes. -/
@[to_additive /-- The *syntactic congruence* of `S` is the greatest additive congruence of which
`S` is a union of classes. -/]
def syntactic (S : Set M) : Con M :=
  sSup {c | ∀ ⦃u v⦄, c u v → (u ∈ S ↔ v ∈ S)}

/-- Membership in `S` respects the syntactic congruence of `S`, since a supremum of congruences is
their supremum as equivalence relations. -/
@[to_additive]
theorem mem_iff_of_syntactic (h : syntactic S u v) : u ∈ S ↔ v ∈ S :=
  have hle : (syntactic S).toSetoid ≤ Setoid.ker (· ∈ S) :=
    (sSup_toSetoid _).trans_le <| sSup_le <| Set.forall_mem_image.2 fun _ hc _ _ h ↦ propext (hc h)
  iff_of_eq (hle h)

/-- The syntactic congruence of `S` is the greatest congruence of which `S` is a union of
classes. -/
@[to_additive]
theorem le_syntactic_iff : c ≤ syntactic S ↔ ∀ ⦃u v⦄, c u v → (u ∈ S ↔ v ∈ S) :=
  ⟨fun h _ _ huv ↦ mem_iff_of_syntactic (h huv), fun h ↦ le_sSup h⟩

/-- The kernel of `f` lies below the syntactic congruence of `S` exactly when `S` is the preimage
of a set under `f`. -/
@[to_additive]
theorem ker_le_syntactic_iff {f : F} : ker f ≤ syntactic S ↔ ∃ P : Set N, S = f ⁻¹' P := by
  refine le_syntactic_iff.trans ⟨fun h ↦ ⟨f '' S, Set.ext fun u ↦ ⟨fun hu ↦ ⟨u, hu, rfl⟩, ?_⟩⟩, ?_⟩
  · rintro ⟨v, hv, hvu⟩
    exact (h ((ker_rel f).2 hvu)).1 hv
  · rintro ⟨P, rfl⟩ u v huv
    simp only [Set.mem_preimage, (ker_rel f).1 huv]

@[to_additive (attr := simp)]
theorem syntactic_compl : syntactic Sᶜ = syntactic S := by
  refine le_antisymm (le_syntactic_iff.2 fun _ _ h ↦ ?_) (le_syntactic_iff.2 fun _ _ h ↦ ?_) <;>
    simpa only [Set.mem_compl_iff, not_iff_not] using mem_iff_of_syntactic h

@[to_additive]
theorem inf_le_syntactic_inter : syntactic S ⊓ syntactic T ≤ syntactic (S ∩ T) :=
  le_syntactic_iff.2 fun _ _ h ↦ and_congr (mem_iff_of_syntactic h.1) (mem_iff_of_syntactic h.2)

@[to_additive]
theorem inf_le_syntactic_union : syntactic S ⊓ syntactic T ≤ syntactic (S ∪ T) :=
  le_syntactic_iff.2 fun _ _ h ↦ or_congr (mem_iff_of_syntactic h.1) (mem_iff_of_syntactic h.2)

@[to_additive]
theorem syntactic_le_syntactic_preimage_mul_left (a : M) :
    syntactic S ≤ syntactic ((a * ·) ⁻¹' S) :=
  le_syntactic_iff.2 fun _ _ h ↦
    mem_iff_of_syntactic (S := S) ((syntactic S).mul ((syntactic S).refl a) h)

@[to_additive]
theorem syntactic_le_syntactic_preimage_mul_right (a : M) :
    syntactic S ≤ syntactic ((· * a) ⁻¹' S) :=
  le_syntactic_iff.2 fun _ _ h ↦
    mem_iff_of_syntactic (S := S) ((syntactic S).mul h ((syntactic S).refl a))

@[to_additive (attr := simp)]
theorem syntactic_empty : syntactic (∅ : Set M) = ⊤ :=
  top_le_iff.1 <| le_syntactic_iff.2 fun _ _ _ ↦ Iff.rfl

/-! ### Saturated sets -/

/-- The sets *saturated* by a filter `F` of congruences are those whose syntactic congruence lies
in `F`, the unions of classes of some member of `F`. They form a Boolean subalgebra of `Set M`. For
the principal filter of `c` they are the unions of classes of `c`. -/
@[to_additive /-- The sets *saturated* by a filter `F` of additive congruences are those whose
syntactic congruence lies in `F`. They form a Boolean subalgebra of `Set M`. -/]
def saturated (F : Order.PFilter (Con M)) : BooleanSubalgebra (Set M) where
  carrier := {S | syntactic S ∈ F}
  supClosed' _ hS _ hT := F.mem_of_le inf_le_syntactic_union (F.inf_mem hS hT)
  infClosed' _ hS _ hT := F.mem_of_le inf_le_syntactic_inter (F.inf_mem hS hT)
  compl_mem' h := by simpa using h
  bot_mem' := by simp

variable {F : Order.PFilter (Con M)}

@[to_additive (attr := simp)]
theorem mem_saturated : S ∈ saturated F ↔ syntactic S ∈ F := .rfl

@[to_additive]
theorem mem_saturated_principal : S ∈ saturated (.principal c) ↔ c ≤ syntactic S := .rfl

end Mul

section Monoid

variable {M : Type*} [Monoid M] {S : Set M} {u v : M}

/-- In a monoid, the syntactic congruence of `S` identifies `u` and `v` when no two-sided context
distinguishes them as members of `S`. -/
@[to_additive]
theorem syntactic_iff : syntactic S u v ↔ ∀ x y, x * u * y ∈ S ↔ x * v * y ∈ S := by
  refine ⟨fun h x y ↦ mem_iff_of_syntactic
    ((syntactic S).mul ((syntactic S).mul ((syntactic S).refl x) h) ((syntactic S).refl y)),
    fun h ↦ ?_⟩
  let c : Con M :=
    { r u v := ∀ x y, x * u * y ∈ S ↔ x * v * y ∈ S
      iseqv := ⟨fun _ _ _ ↦ .rfl, fun h x y ↦ (h x y).symm,
        fun h h' x y ↦ (h x y).trans (h' x y)⟩
      mul' {a b _ d} hab hcd x y := by
        have h₁ := hcd (x * a) y
        have h₂ := hab x (d * y)
        simp only [mul_assoc] at h₁ h₂ ⊢
        exact h₁.trans h₂ }
  exact le_syntactic_iff.2 (fun _ _ h ↦ by simpa using h 1 1) (show c u v from h)

end Monoid

variable {M N F : Type*} [Mul M] [Monoid N] [FunLike F M N] [MulHomClass F M N] {f : F}

/-- The syntactic congruence of an inverse image is the inverse image of the syntactic congruence,
along a homomorphism whose range and `1` cover its target. -/
@[to_additive]
theorem comap_syntactic (hf : ∀ y, y = 1 ∨ y ∈ Set.range f) (S : Set N) :
    (syntactic S).comap f (map_mul f) = syntactic (f ⁻¹' S) := by
  refine le_antisymm (le_syntactic_iff.2 fun _ _ h ↦ mem_iff_of_syntactic (S := S) h)
    fun u v h ↦ ?_
  have hr {u v : M} (h : syntactic (f ⁻¹' S) u v) (y : N) : f u * y ∈ S ↔ f v * y ∈ S := by
    rcases hf y with rfl | ⟨b, rfl⟩
    · simpa using mem_iff_of_syntactic h
    · rw [← map_mul, ← map_mul]
      exact mem_iff_of_syntactic (S := f ⁻¹' S) ((syntactic _).mul h ((syntactic _).refl b))
  refine show syntactic S (f u) (f v) from syntactic_iff.2 fun x y ↦ ?_
  rcases hf x with rfl | ⟨a, rfl⟩
  · simpa using hr h y
  · rw [← map_mul, ← map_mul]
    exact hr ((syntactic _).mul ((syntactic _).refl a) h) y

end Con
