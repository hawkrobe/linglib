/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Antichain

/-!
# Antichains in a product

A product of two sets is an antichain of the product order when both sets are antichains, and
only then if both are nonempty: two pairs of the product with one comparable below the other
agree in each component.

## Main statements

* `IsAntichain.prod`
* `isAntichain_prod_iff`
-/

@[expose] public section

variable {α β : Type*} [Preorder α] [Preorder β] {s : Set α} {t : Set β}

theorem IsAntichain.prod (hs : IsAntichain (· ≤ ·) s) (ht : IsAntichain (· ≤ ·) t) :
    IsAntichain (· ≤ ·) (s ×ˢ t) := by
  rintro ⟨a, c⟩ ⟨ha, hc⟩ ⟨b, d⟩ ⟨hb, hd⟩ hne ⟨hab, hcd⟩
  obtain rfl : a = b := hs.eq ha hb hab
  exact hne (Prod.ext rfl (ht.eq hc hd hcd))

theorem isAntichain_prod_iff (hs : s.Nonempty) (ht : t.Nonempty) :
    IsAntichain (· ≤ ·) (s ×ˢ t) ↔ IsAntichain (· ≤ ·) s ∧ IsAntichain (· ≤ ·) t :=
  ⟨fun h ↦
    ⟨fun a ha b hb hne hab ↦ let ⟨c, hc⟩ := ht
      h (x := (a, c)) ⟨ha, hc⟩ (y := (b, c)) ⟨hb, hc⟩ (fun he ↦ hne (congrArg Prod.fst he))
        ⟨hab, le_rfl⟩,
    fun c hc d hd hne hcd ↦ let ⟨a, ha⟩ := hs
      h (x := (a, c)) ⟨ha, hc⟩ (y := (a, d)) ⟨ha, hd⟩ (fun he ↦ hne (congrArg Prod.snd he))
        ⟨le_rfl, hcd⟩⟩,
    fun h ↦ h.1.prod h.2⟩
