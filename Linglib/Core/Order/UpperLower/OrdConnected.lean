/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.UpperLower.Basic

/-!
# Lower and upper sets among the order-connected sets

A lower set is order-connected, and so is an upper set. In an order with a bottom element the
lower sets are the order-connected sets that, if nonempty, contain it, and dually for upper sets
and a top element.

## Main results

* `isLowerSet_iff_ordConnected`: the lower sets are the order-connected sets that contain `⊥` when
  they are nonempty.
* `isUpperSet_iff_ordConnected`: the upper sets are the order-connected sets that contain `⊤` when
  they are nonempty.
-/

public section

variable {α : Type*} [Preorder α] {s : Set α}

theorem isLowerSet_iff_ordConnected [OrderBot α] :
    IsLowerSet s ↔ s.OrdConnected ∧ (s.Nonempty → ⊥ ∈ s) :=
  ⟨fun h ↦ ⟨h.ordConnected, fun ⟨_, ha⟩ ↦ h bot_le ha⟩,
    fun ⟨hc, hb⟩ _ _ hba ha ↦ hc.out (hb ⟨_, ha⟩) ha ⟨bot_le, hba⟩⟩

theorem isUpperSet_iff_ordConnected [OrderTop α] :
    IsUpperSet s ↔ s.OrdConnected ∧ (s.Nonempty → ⊤ ∈ s) :=
  ⟨fun h ↦ ⟨h.ordConnected, fun ⟨_, ha⟩ ↦ h le_top ha⟩,
    fun ⟨hc, ht⟩ _ _ hab ha ↦ hc.out ha (ht ⟨_, ha⟩) ⟨hab, le_top⟩⟩
