/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.WithBot
public import Linglib.Core.Data.Part
public import Linglib.Core.Order.BoundedComplete

/-!
# Feature-checking slots

This file defines the checking slot of one feature dimension on an item, for a type `α` of
values of the dimension. A slot is `absent`, the slot of an item that lacks the dimension,
`unvalued`, the slot of an item that bears the dimension without a value, or `valued v`. A probe
bears an unvalued slot, and a nominal whose case has not been assigned bears an unvalued case
slot.

Slots are ordered by the information they hold: `absent < unvalued < valued v`, and distinct
values are incomparable. The value of a slot, if it has one, is `FeatureSlot.value?`, which
forgets whether an item without a value bears the dimension.

Unifying a slot with a value or none is `FeatureSlot.unify`. An absent slot is unchanged, since
an item that lacks a dimension cannot be valued in it, and unifying a borne slot is taking a
join.

## Main definitions

* `FeatureSlot α`: a checking slot over the values `α`.
* `FeatureSlot.value?`: the value of a slot, if it is valued.
* `FeatureSlot.offer`: the slot an unvalued item has once offered a value or none.
* `FeatureSlot.unify`: a slot unified with a value or none.

## Main results

* `FeatureSlot.unify_eq_coe_iff`: unifying a slot the item bears is taking a join.

## Implementation notes

The order is that of `WithBot (Part α)`, where the new bottom element is the absent slot and a
borne slot is the partial value it holds.

## References

* [chomsky-2000]
-/

@[expose] public section

/-- A checking slot over the values `α`: absent, borne without a value, or borne with one. -/
inductive FeatureSlot (α : Type*) where
  /-- The slot of an item that lacks the dimension. -/
  | absent
  /-- The slot of an item that bears the dimension without a value. -/
  | unvalued
  /-- The slot of an item that bears the value `v`. -/
  | valued (v : α)
  deriving DecidableEq, Repr

namespace FeatureSlot

variable {α β : Type*} {s s' : FeatureSlot α} {v w : α} {o : Option α}

instance (priority := 100) decidableEqAbsent : (s : FeatureSlot α) → Decidable (s = absent)
  | absent => isTrue rfl
  | unvalued => isFalse nofun
  | valued _ => isFalse nofun

instance (priority := 100) decidableEqUnvalued : (s : FeatureSlot α) → Decidable (s = unvalued)
  | absent => isFalse nofun
  | unvalued => isTrue rfl
  | valued _ => isFalse nofun

/-- The value of a slot, if it is valued. -/
def value? : FeatureSlot α → Option α
  | valued v => some v
  | _ => none

@[simp] theorem value?_absent : (absent : FeatureSlot α).value? = none := rfl
@[simp] theorem value?_unvalued : (unvalued : FeatureSlot α).value? = none := rfl
@[simp] theorem value?_valued (v : α) : (valued v).value? = some v := rfl

/-- The slot an unvalued item has once offered `o`: valued if `o` is a value, unvalued otherwise. -/
def offer (o : Option α) : FeatureSlot α := o.elim unvalued valued

@[simp] theorem offer_none : offer (none : Option α) = unvalued := rfl
@[simp] theorem offer_some (v : α) : offer (some v) = valued v := rfl

@[simp] theorem offer_eq_valued_iff : offer o = valued v ↔ o = some v := by
  cases o <;> simp

@[simp] theorem offer_ne_absent (o : Option α) : offer o ≠ absent := by
  cases o <;> simp

@[simp] theorem value?_offer (o : Option α) : (offer o).value? = o := by
  cases o <;> rfl

/-- The least slot with the value `o`, absent where there is none. -/
def ofOption : Option α → FeatureSlot α
  | none => absent
  | some v => valued v

@[simp] theorem value?_ofOption (o : Option α) : (ofOption o).value? = o := by
  cases o <;> rfl

/-- A slot with its value, if any, sent through `g`. -/
def map (g : α → β) : FeatureSlot α → FeatureSlot β
  | absent => absent
  | unvalued => unvalued
  | valued v => valued (g v)

@[simp] theorem map_absent (g : α → β) : (absent : FeatureSlot α).map g = absent := rfl
@[simp] theorem map_unvalued (g : α → β) : (unvalued : FeatureSlot α).map g = unvalued := rfl
@[simp] theorem map_valued (g : α → β) (v : α) : (valued v).map g = valued (g v) := rfl

@[simp] theorem map_eq_valued_iff {g : α → β} {w : β} :
    s.map g = valued w ↔ ∃ v, s = valued v ∧ g v = w := by
  cases s <;> simp [map]

@[simp] theorem map_eq_unvalued_iff {g : α → β} : s.map g = unvalued ↔ s = unvalued := by
  cases s <;> simp [map]

@[simp] theorem value?_map (g : α → β) (s : FeatureSlot α) :
    (s.map g).value? = s.value?.map g := by
  cases s <;> rfl

@[simp] theorem map_offer (g : α → β) (o : Option α) : (offer o).map g = offer (o.map g) := by
  cases o <;> rfl

@[simp] theorem map_map {γ : Type*} (g : α → β) (h : β → γ) (s : FeatureSlot α) :
    (s.map g).map h = s.map (h ∘ g) := by
  cases s <;> rfl

/-! ### The order of slots -/

/-- A slot as a partial value or the bottom element: bottom when absent, and the partial value
it holds when borne. -/
def toPart : FeatureSlot α → WithBot (Part α)
  | absent => ⊥
  | unvalued => ↑(⊥ : Part α)
  | valued v => ↑(Part.some v)

theorem toPart_injective : Function.Injective (toPart : FeatureSlot α → WithBot (Part α)) := by
  rintro (_ | _ | v) (_ | _ | w) h <;> simp_all [toPart, Part.bot_eq_none]

/-- Slots are ordered by the information they hold: `absent < unvalued < valued v`, and distinct
values are incomparable. -/
instance : PartialOrder (FeatureSlot α) := .lift toPart toPart_injective

theorem le_def : s ≤ s' ↔ s.toPart ≤ s'.toPart := .rfl

instance : OrderBot (FeatureSlot α) where
  bot := absent
  bot_le _ := le_def.2 bot_le

@[simp] theorem bot_eq_absent : (⊥ : FeatureSlot α) = absent := rfl

@[simp] theorem unvalued_le_iff : unvalued ≤ s ↔ s ≠ absent := by
  cases s <;> simp [le_def, toPart]

@[simp] theorem valued_le_iff : valued v ≤ s ↔ s = valued v := by
  cases s <;> simp [le_def, toPart, Part.some_le_iff, Part.bot_eq_none, eq_comm]

theorem unvalued_le_valued (v : α) : unvalued ≤ valued v := by simp

theorem unvalued_le_offer (o : Option α) : unvalued ≤ offer o := by simp

instance [DecidableEq α] : DecidableLE (FeatureSlot α)
  | absent, _ => isTrue bot_le
  | unvalued, _ => decidable_of_iff _ unvalued_le_iff.symm
  | valued _, _ => decidable_of_iff _ valued_le_iff.symm

/-- Two slots are compatible exactly when they are comparable. -/
theorem compat_iff : Compat s s' ↔ s ≤ s' ∨ s' ≤ s := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ .of_le h le_rfl) fun h ↦ .of_le le_rfl h⟩
  obtain ⟨hs, hs'⟩ := mem_upperBounds_pair.1 hu
  rcases s with _ | _ | v
  · exact .inl bot_le
  · rcases s' with _ | _ | w
    · exact .inr bot_le
    · exact .inl le_rfl
    · exact .inl (unvalued_le_valued w)
  · rcases s' with _ | _ | w
    · exact .inr bot_le
    · exact .inr (unvalued_le_valued v)
    · exact .inl ((valued_le_iff.1 hs).symm.trans (valued_le_iff.1 hs')).le

instance [DecidableEq α] (s s' : FeatureSlot α) : Decidable (Compat s s') :=
  decidable_of_iff _ compat_iff.symm

/-! ### Unification -/

section Unify

variable [DecidableEq α]

/-- The slot `s` unified with the value `o` or none, `⊤` where a valued slot meets another
value. An absent slot is unchanged. -/
def unify : FeatureSlot α → Option α → WithTop (FeatureSlot α)
  | absent, _ => ↑(absent : FeatureSlot α)
  | unvalued, o => ↑(offer o)
  | valued v, none => ↑(valued v)
  | valued v, some w => if v = w then ↑(valued v) else ⊤

@[simp] theorem unify_absent (o : Option α) : unify absent o = ↑(absent : FeatureSlot α) := rfl
@[simp] theorem unify_unvalued (o : Option α) : unify unvalued o = ↑(offer o) := rfl

@[simp] theorem unify_none (s : FeatureSlot α) : unify s none = ↑s := by
  cases s <;> rfl

/-- Unifying a slot the item bears with a value or none is their join. -/
theorem unify_eq_coe_iff (hs : s ≠ absent) : unify s o = ↑s' ↔ IsLUB {s, offer o} s' := by
  rw [isLUB_pair_iff_forall_le]
  rcases s with _ | _ | v
  · exact absurd rfl hs
  · rw [unify_unvalued, WithTop.coe_inj]
    refine ⟨fun h ↦ h ▸ ⟨unvalued_le_offer o, le_rfl, fun _ _ h ↦ h⟩, fun ⟨_, h₁, h₂⟩ ↦
      le_antisymm h₁ (h₂ _ (unvalued_le_offer o) le_rfl)⟩
  · rcases o with _ | w
    · simp only [unify_none, WithTop.coe_inj, offer_none, valued_le_iff]
      exact ⟨fun h ↦ h ▸ ⟨rfl, by simp, fun _ h _ ↦ h.ge⟩, fun h ↦ h.1.symm⟩
    · by_cases hvw : v = w
      · subst hvw
        simp only [unify, ite_true, WithTop.coe_inj, offer_some, valued_le_iff]
        exact ⟨fun h ↦ h ▸ ⟨rfl, rfl, fun _ h _ ↦ h.ge⟩, fun h ↦ h.1.symm⟩
      · simp only [unify, hvw, ite_false, offer_some, valued_le_iff]
        exact iff_of_false WithTop.top_ne_coe fun h ↦ hvw (valued.inj (h.1.symm.trans h.2.1))

end Unify

end FeatureSlot
