/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Obligatoriness

This file defines `Obligatoriness`, whether an element or process is obligatory, optional or
excluded in a context: a particle in a sentence type, overt case on an object of a given
prominence, a Case a language's verbs assign. The values are ordered by how far the element is
required. The distribution of an element gives its obligatoriness in each context, and it is
determined by its two zones, the contexts where the element is required and those where it may
occur.

## Main definitions

* `Obligatoriness`, with its linear order from `excluded` to `obligatory`.
* `Obligatoriness.required`, `Obligatoriness.possible`: the zones of a distribution.

## Main results

* `Obligatoriness.monotone_iff`: a distribution rises along an order iff both zones are upper sets.
* `Obligatoriness.eq_of_required_eq_of_possible_eq`: the zones determine the distribution.

## References

* [aissen-2003]
-/

@[expose] public section

/-- Whether an element or process is obligatory, optional or excluded in a context, the three
classes of objects that differential object marking distinguishes, in [aissen-2003]'s words. -/
inductive Obligatoriness where
  | excluded
  | optional
  | obligatory
  deriving DecidableEq, Repr, Fintype

namespace Obligatoriness

/-- Ordered by how far the element is required. -/
instance : LinearOrder Obligatoriness := .lift' (·.ctorIdx) (by decide)

instance : BoundedOrder Obligatoriness where
  bot := .excluded
  bot_le o := by cases o <;> decide
  top := .obligatory
  le_top o := by cases o <;> decide

@[simp] theorem bot_eq_excluded : (⊥ : Obligatoriness) = .excluded := rfl

@[simp] theorem top_eq_obligatory : (⊤ : Obligatoriness) = .obligatory := rfl

/-! ### Distributions

The distribution of an element gives its obligatoriness in each context. Its zones are the
contexts where it is required and those where it may occur, which differential object marking
calls the obligatory and the possible zone. -/

section Distribution

variable {C : Type*} (μ : C → Obligatoriness)

/-- The contexts in which the element is required. -/
def required : Set C := {c | .obligatory ≤ μ c}

/-- The contexts in which the element may occur. -/
def possible : Set C := {c | .optional ≤ μ c}

variable {μ} {c : C}

@[simp] theorem mem_required : c ∈ required μ ↔ μ c = .obligatory := by
  change _ ≤ μ c ↔ _; cases μ c <;> decide

@[simp] theorem mem_possible : c ∈ possible μ ↔ μ c ≠ .excluded := by
  change _ ≤ μ c ↔ _; cases μ c <;> decide

instance : DecidablePred (· ∈ required μ) :=
  fun c ↦ inferInstanceAs (Decidable (Obligatoriness.obligatory ≤ μ c))

instance : DecidablePred (· ∈ possible μ) :=
  fun c ↦ inferInstanceAs (Decidable (Obligatoriness.optional ≤ μ c))

theorem required_subset_possible : required μ ⊆ possible μ :=
  fun _ h ↦ le_trans (show Obligatoriness.optional ≤ .obligatory by decide) h

/-- A distribution rises along an order exactly when both its zones are upper sets. -/
theorem monotone_iff [Preorder C] :
    Monotone μ ↔ IsUpperSet (required μ) ∧ IsUpperSet (possible μ) := by
  refine ⟨fun h ↦ ⟨fun _ _ hab ha ↦ le_trans ha (h hab), fun _ _ hab ha ↦ le_trans ha (h hab)⟩,
    fun ⟨hr, hp⟩ a b hab ↦ ?_⟩
  cases ha : μ a
  · exact bot_le
  · exact hp hab (show .optional ≤ μ a from ha ▸ le_rfl)
  · exact hr hab (show .obligatory ≤ μ a from ha ▸ le_rfl)

/-- A distribution falls along an order exactly when both its zones are lower sets. -/
theorem antitone_iff [Preorder C] :
    Antitone μ ↔ IsLowerSet (required μ) ∧ IsLowerSet (possible μ) :=
  monotone_comp_ofDual_iff.symm.trans (monotone_iff (μ := μ ∘ OrderDual.ofDual))

/-- A distribution is determined by its two zones. -/
theorem eq_of_required_eq_of_possible_eq {ν : C → Obligatoriness} (hr : required μ = required ν)
    (hp : possible μ = possible ν) : μ = ν := by
  funext c
  have hr := Set.ext_iff.1 hr c
  have hp := Set.ext_iff.1 hp c
  simp only [mem_required, mem_possible] at hr hp
  cases hμ : μ c <;> cases hν : ν c <;> simp_all

end Distribution

end Obligatoriness
