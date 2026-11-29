/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Functions that keep or swap the bounds

A function between two orders with a least and a greatest element *keeps the bounds* when it
takes each to the same one, and *swaps* them when it takes each to the other. The behaviour is
recorded by a sign, zero for no condition, and behaviours compose as signs multiply. A function
that keeps distinct bounds is not antitone, and one that swaps them is not monotone, so the sign
shows what a class of monotone or antitone maps cannot: that a function of the class is not
also of the opposite one.

## Main definitions

* `MapsBounds`: a function keeps the bounds, swaps them, or is under no condition.

## Main results

* `MapsBounds.comp`: the behaviour of a composite is the product of the signs.
* `MapsBounds.not_antitone`, `MapsBounds.not_monotone`: a function that keeps distinct bounds is
  not antitone, and one that swaps them is not monotone.
-/

@[expose] public section

variable {α β γ : Type*}

section Defs

variable [Bot α] [Top α] [Bot β] [Top β] [Bot γ] [Top γ]

/-- A function keeps the bounds (`1`), swaps them (`-1`), or is under no condition (`0`). -/
def MapsBounds : SignType → (α → β) → Prop
  | .zero, _ => True
  | .pos, f => f ⊥ = ⊥ ∧ f ⊤ = ⊤
  | .neg, f => f ⊥ = ⊤ ∧ f ⊤ = ⊥

@[simp]
theorem mapsBounds_zero (f : α → β) : MapsBounds 0 f :=
  trivial

theorem mapsBounds_one_iff {f : α → β} : MapsBounds 1 f ↔ f ⊥ = ⊥ ∧ f ⊤ = ⊤ :=
  Iff.rfl

theorem mapsBounds_neg_one_iff {f : α → β} : MapsBounds (-1) f ↔ f ⊥ = ⊤ ∧ f ⊤ = ⊥ :=
  Iff.rfl

theorem mapsBounds_one_id : MapsBounds 1 (id : α → α) :=
  ⟨rfl, rfl⟩

theorem MapsBounds.comp {s t : SignType} {g : β → γ} {f : α → β} (hg : MapsBounds s g)
    (hf : MapsBounds t f) : MapsBounds (s * t) (g ∘ f) := by
  rcases s with _ | _ | _ <;> rcases t with _ | _ | _
  · trivial
  · trivial
  · trivial
  · trivial
  · exact ⟨by rw [Function.comp_apply, hf.1, hg.2], by rw [Function.comp_apply, hf.2, hg.1]⟩
  · exact ⟨by rw [Function.comp_apply, hf.1, hg.1], by rw [Function.comp_apply, hf.2, hg.2]⟩
  · trivial
  · exact ⟨by rw [Function.comp_apply, hf.1, hg.2], by rw [Function.comp_apply, hf.2, hg.1]⟩
  · exact ⟨by rw [Function.comp_apply, hf.1, hg.1], by rw [Function.comp_apply, hf.2, hg.2]⟩

end Defs

variable [Preorder α] [BoundedOrder α] [PartialOrder β] [BoundedOrder β] {f : α → β}

theorem MapsBounds.not_antitone (h : MapsBounds 1 f) (hne : (⊥ : β) ≠ ⊤) : ¬Antitone f :=
  fun ha ↦ hne (le_antisymm bot_le (by
    have := ha (bot_le : (⊥ : α) ≤ ⊤)
    rwa [h.1, h.2] at this))

theorem MapsBounds.not_monotone (h : MapsBounds (-1) f) (hne : (⊥ : β) ≠ ⊤) : ¬Monotone f :=
  fun hm ↦ hne (le_antisymm bot_le (by
    have := hm (bot_le : (⊥ : α) ≤ ⊤)
    rwa [h.1, h.2] at this))
