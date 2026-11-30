/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.RelClasses

/-!
# Total relations below antisymmetric ones

A total relation contained in an antisymmetric relation is equal to it.
-/

public section

variable {α : Type*} {r s : α → α → Prop}

/-- A total relation contained in an antisymmetric relation is equal to it. -/
theorem total_eq_of_le [ht : Std.Total r] [ha : Std.Antisymm s] (h : r ≤ s) : r = s := by
  refine le_antisymm h fun a b hs ↦ ?_
  rcases ht.total a b with hr | hr
  · exact hr
  · obtain rfl := ha.antisymm _ _ hs (h b a hr)
    exact (ht.total a a).elim id id
