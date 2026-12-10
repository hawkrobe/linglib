/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.UpperLower.Basic

/-!
# Upper and lower sets carried by finsets

Whether the coercion of a finset is an upper or a lower set, `IsLowerSet (↑s : Set α)`, is
decidable over a finite type with decidable order, by a check that ranges over the members of the
finset. In a linear order a finset that is a lower set is the initial segment up to its maximum.

## Main results

* `IsLowerSet.mem_iff_le_max`: a lower finset of a linear order is the initial segment up to its
  maximum.
-/

public section

variable {α : Type*} {s : Finset α} {a : α}

section LE

variable [LE α] [Fintype α] [DecidableEq α] [DecidableLE α]

instance (s : Finset α) : Decidable (IsUpperSet (↑s : Set α)) :=
  decidable_of_iff (∀ a ∈ s, ∀ b, a ≤ b → b ∈ s)
    ⟨fun h _ _ hb ha ↦ h _ ha _ hb, fun h _ ha _ hb ↦ h hb ha⟩

instance (s : Finset α) : Decidable (IsLowerSet (↑s : Set α)) :=
  decidable_of_iff (∀ a ∈ s, ∀ b, b ≤ a → b ∈ s)
    ⟨fun h _ _ hb ha ↦ h _ ha _ hb, fun h _ ha _ hb ↦ h hb ha⟩

end LE

/-- A lower finset of a linear order is the initial segment up to its maximum. -/
theorem IsLowerSet.mem_iff_le_max [LinearOrder α] (h : IsLowerSet (↑s : Set α)) :
    a ∈ s ↔ ↑a ≤ s.max :=
  ⟨Finset.le_max, fun ha ↦
    let ⟨_, hb, hab⟩ := (Finset.le_sup_iff (WithBot.bot_lt_coe a)).1 ha
    h (WithBot.coe_le_coe.1 hab) hb⟩
