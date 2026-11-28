/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Negation.Strength.Basic
public import Mathlib.Order.PrimeIdeal
public import Mathlib.Order.SupClosed
public import Mathlib.Order.UpperLower.Basic

/-!
# Strengths of negation as ideals

A truth-valued map on a Boolean algebra is the set of elements it holds of. This file identifies
that set for each strength of negation: a lower set for a monotone decreasing map, a lower set
closed under joins for an anti-additive one, which is an ideal when the map holds of the least
element, and a prime ideal for an antimorphic one.

## Main results

* `Negation.hasStrength_monotoneDecreasing_iff_isLowerSet`
* `Negation.hasStrength_antiAdditive_iff_supClosed`: [zwarts-1998]'s quasi-ideal.
* `Negation.hasStrength_antiAdditive_iff_isIdeal`
* `Negation.hasStrength_antimorphic_iff_exists_isPrime`

## References

* [zwarts-1998]
-/

@[expose] public section

namespace Negation

open Strength

section TruthValued

variable {α : Type*} [BooleanAlgebra α] {f : α → Prop}

/-- A truth-valued map is monotone decreasing exactly when the elements it holds of form a lower
set. -/
theorem hasStrength_monotoneDecreasing_iff_isLowerSet :
    HasStrength f monotoneDecreasing ↔ IsLowerSet {x | f x} :=
  ⟨fun h _ _ hyx hx ↦ h hyx hx, fun h _ _ hxy hy ↦ h hxy hy⟩

/-- A truth-valued map is anti-additive exactly when the elements it holds of form a lower set
closed under joins, [zwarts-1998]'s quasi-ideal. -/
theorem hasStrength_antiAdditive_iff_supClosed :
    HasStrength f antiAdditive ↔ IsLowerSet {x | f x} ∧ SupClosed {x | f x} :=
  ⟨fun h ↦ ⟨hasStrength_monotoneDecreasing_iff_isLowerSet.1 (HasStrength.of_le h (by decide)),
      fun x hx y hy ↦ (eq_iff_iff.1 (h x y)).2 ⟨hx, hy⟩⟩,
    fun ⟨hl, hs⟩ x y ↦ propext
      ⟨fun hxy ↦ ⟨hl le_sup_left hxy, hl le_sup_right hxy⟩, fun ⟨hx, hy⟩ ↦ hs hx hy⟩⟩

/-- An anti-additive truth-valued map that holds of the least element is membership in an
ideal. -/
theorem hasStrength_antiAdditive_iff_isIdeal (h0 : f ⊥) :
    HasStrength f antiAdditive ↔ Order.IsIdeal {x | f x} := by
  rw [hasStrength_antiAdditive_iff_supClosed]
  refine ⟨fun ⟨hl, hs⟩ ↦
      ⟨hl, ⟨⊥, h0⟩, fun x hx y hy ↦ ⟨x ⊔ y, hs hx hy, le_sup_left, le_sup_right⟩⟩,
    fun h ↦ ⟨h.IsLowerSet, fun x hx y hy ↦ ?_⟩⟩
  obtain ⟨z, hz, hxz, hyz⟩ := h.Directed x hx y hy
  exact h.IsLowerSet (sup_le hxz hyz) hz

/-- A truth-valued map is antimorphic exactly when it is membership in a prime ideal. -/
theorem hasStrength_antimorphic_iff_exists_isPrime :
    HasStrength f antimorphic ↔ ∃ I : Order.Ideal α, I.IsPrime ∧ ∀ x, f x ↔ x ∈ I := by
  constructor
  · intro h
    have h0 : f ⊥ := by simpa using h.map_bot
    have hI := (hasStrength_antiAdditive_iff_isIdeal h0).1 (h.of_le (by decide))
    have : hI.toIdeal.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) <| by
      show ¬f ⊤
      simpa using h.map_top
    refine ⟨hI.toIdeal, Order.Ideal.isPrime_of_mem_or_compl_mem fun {x} ↦ ?_, fun x ↦ Iff.rfl⟩
    show f x ∨ f xᶜ
    rw [h.2 x]
    exact em _
  · rintro ⟨I, hI, hf⟩
    obtain rfl : f = (· ∈ I) := funext fun x ↦ propext (hf x)
    exact ⟨fun x y ↦ propext Order.Ideal.sup_mem_iff, fun x ↦ propext
      ⟨fun hc ↦ hI.toIsProper.notMem_of_compl_mem hc, fun hx ↦ hI.mem_or_compl_mem.resolve_left hx⟩⟩

end TruthValued

end Negation
