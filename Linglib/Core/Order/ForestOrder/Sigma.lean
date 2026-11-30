/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.ForestOrder
public import Mathlib.Order.Sigma

/-!
# Disjoint sums of forests

The disjoint sum of a family of orders, mathlib's order on a sigma type, is a forest when each
summand is, and its order dual is a forest when the dual of each summand is.

## Implementation notes

`[UPSTREAM]` candidate, beside `IsForestOrder`. It is a file of its own because the order on a
sigma type is an instance, which a file that orders a sigma type otherwise must not import.
-/

@[expose] public section

variable {ι : Type*} {α : ι → Type*} [∀ i, LE (α i)]

instance Sigma.instIsForestOrder [∀ i, IsForestOrder (α i)] : IsForestOrder (Σ i, α i) where
  le_total_of_le_of_le
    | _, _, _, .fiber _ _ _ ha, .fiber _ _ _ hb =>
      (IsForestOrder.le_total_of_le_of_le ha hb).imp (.fiber _ _ _) (.fiber _ _ _)

instance Sigma.instIsForestOrderOrderDual [∀ i, IsForestOrder (α i)ᵒᵈ] :
    IsForestOrder (Σ i, α i)ᵒᵈ :=
  isForestOrder_orderDual_iff.2 fun
    | _, _, _, .fiber _ _ _ ha, .fiber _ _ _ hb =>
      (isForestOrder_orderDual_iff.1 inferInstance ha hb).imp (.fiber _ _ _) (.fiber _ _ _)
