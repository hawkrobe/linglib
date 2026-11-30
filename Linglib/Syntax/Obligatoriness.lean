/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Tactic.DeriveFintype

/-!
# Obligatoriness

This file defines `Obligatoriness`, whether an element or process is obligatory, optional or
excluded in a context: a particle in a sentence type, overt case on an object of a given
prominence, a Case a language's verbs assign. The values are ordered by how far the element is
required. A grammar that can supply up to some amount of the element admits all of it where the
element is obligatory, any amount where it is optional and none where it is excluded, and these
admitted amounts tell the three values apart exactly when the most is more than none. The
distribution of an element gives its obligatoriness in each context, and it is determined by its
two zones, the contexts where the element is required and those where it may occur.

## Main definitions

* `Obligatoriness`, with its linear order from `excluded` to `obligatory`.
* `Obligatoriness.amounts`: the amounts of the element a grammar admits.
* `Obligatoriness.required`, `Obligatoriness.possible`: the zones of a distribution.
* `Obligatoriness.cutoff`: the distribution given by two cut-offs along a linear order.

## Main results

* `Obligatoriness.amounts_injective_iff`: the admitted amounts determine the obligatoriness iff the
  most that can be supplied is more than none.
* `Obligatoriness.monotone_iff`: a distribution rises along an order iff both zones are upper sets.
* `Obligatoriness.eq_of_required_eq_of_possible_eq`: the zones determine the distribution.
* `Obligatoriness.monotone_iff_exists_cutoff`: along a well-order the rising distributions are
  those given by two cut-offs.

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

/-! ### Admitted amounts -/

section Amounts

variable {β : Type*} [PartialOrder β] [OrderBot β] [LocallyFiniteOrderBot β] {m x : β}
  {a : Obligatoriness}

/-- The amounts of an element a grammar admits where it can supply up to `m`: all of it where the
element is obligatory, any amount where it is optional, none where it is excluded. With `m` the
number of Cases a verb can assign these are the numbers it assigns. -/
def amounts (m : β) : Obligatoriness → Finset β
  | .obligatory => {m}
  | .optional => Finset.Iic m
  | .excluded => {⊥}

theorem le_of_mem_amounts (h : x ∈ amounts m a) : x ≤ m := by
  cases a <;> simp only [amounts, Finset.mem_singleton, Finset.mem_Iic] at h
  exacts [h ▸ bot_le, h, h.le]

@[simp] theorem amounts_bot : amounts (⊥ : β) a = {⊥} := by
  cases a <;> simp [amounts]

/-- Where nothing can be supplied the three values admit the same, and otherwise they differ. -/
theorem amounts_injective_iff : Function.Injective (amounts m) ↔ ⊥ < m := by
  refine ⟨fun h ↦ bot_lt_iff_ne_bot.2 fun hm ↦ ?_, fun h a b hab ↦ ?_⟩
  · exact absurd (h (a₁ := .obligatory) (a₂ := .excluded) (by simp [hm])) (by decide)
  · have hm : m ≠ ⊥ := h.ne'
    cases a <;> cases b <;> first | rfl | exfalso
    all_goals
      have h₁ := Finset.ext_iff.1 hab m
      have h₂ := Finset.ext_iff.1 hab ⊥
      simp [amounts, hm, hm.symm] at h₁ h₂

end Amounts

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

/-! ### Cut-offs

Along a linear order a rising distribution is given by two cut-offs, the point from which the
element is obligatory and the point from which it is possible, either of which may lie beyond
the order. -/

section Cutoff

variable [LinearOrder C]

/-- The distribution obligatory from `o` up and optional from `f` up to there, the cut-offs being
points of the order or, as `⊤`, beyond it. -/
def cutoff (o f : WithTop C) (c : C) : Obligatoriness :=
  if o ≤ c then .obligatory else if f ≤ c then .optional else .excluded

variable {o f : WithTop C}

@[simp] theorem required_cutoff : required (cutoff o f) = {c : C | o ≤ c} := by
  ext c; simp only [mem_required, cutoff, Set.mem_ofPred_eq]; split_ifs <;> simp [*]

@[simp] theorem possible_cutoff : possible (cutoff o f) = {c : C | o ≤ c ∨ f ≤ c} := by
  ext c; simp only [mem_possible, cutoff, Set.mem_ofPred_eq]; split_ifs <;> simp [*]

theorem monotone_cutoff : Monotone (cutoff o f) := by
  refine monotone_iff.2 ⟨?_, ?_⟩
  · rw [required_cutoff]
    exact fun a b h h' ↦ le_trans h' (WithTop.coe_le_coe.2 h)
  · rw [possible_cutoff]
    exact fun a b h h' ↦ h'.imp (le_trans · (WithTop.coe_le_coe.2 h))
      (le_trans · (WithTop.coe_le_coe.2 h))

private theorem exists_setOf_le {s : Set C} [WellFoundedLT C] (h : IsUpperSet s) :
    ∃ a : WithTop C, s = {c : C | a ≤ c} := by
  rcases h.eq_empty_or_Ici with rfl | ⟨a, rfl⟩
  · exact ⟨⊤, by simp⟩
  · exact ⟨a, by ext; simp⟩

/-- Along a well-order the rising distributions are those given by two cut-offs. -/
theorem monotone_iff_exists_cutoff [WellFoundedLT C] :
    Monotone μ ↔ ∃ o f : WithTop C, μ = cutoff o f := by
  refine ⟨fun h ↦ ?_, fun ⟨o, f, h⟩ ↦ h ▸ monotone_cutoff⟩
  obtain ⟨hr, hp⟩ := monotone_iff.1 h
  obtain ⟨o, ho⟩ := exists_setOf_le hr
  obtain ⟨f, hf⟩ := exists_setOf_le hp
  refine ⟨o, f, eq_of_required_eq_of_possible_eq (by simp [ho]) ?_⟩
  rw [possible_cutoff, hf]
  ext c
  have := ho ▸ required_subset_possible (μ := μ)
  simp only [Set.mem_ofPred_eq]
  exact ⟨.inr, fun h ↦ h.elim (fun h ↦ by simpa [hf] using this h) id⟩

end Cutoff

end Distribution

end Obligatoriness
