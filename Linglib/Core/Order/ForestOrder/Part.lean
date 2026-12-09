/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.ForestOrder
public import Mathlib.Data.Part

/-!
# Partial values as a forest

The partial values of a type, ordered by definedness, form a forest: below a defined value lie
only itself and `⊥`, so two values below a common one are comparable.

## Implementation notes

`[UPSTREAM]` candidate, beside `IsForestOrder`. It is a file of its own so that a file about
partial values need not import forest orders.
-/

@[expose] public section

variable {α : Type*}

/-- Partial values form a forest: below a defined value lie only itself and `⊥`. -/
instance Part.isForestOrder : IsForestOrder (Part α) :=
  ⟨fun _ _ c ↦ Part.le_total_of_le_of_le c⟩
