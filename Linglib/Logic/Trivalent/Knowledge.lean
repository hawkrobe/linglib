/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Basic
public import Linglib.Logic.Bilattice.Involution

/-!
# The knowledge order on three-valued truth

The three truth values are ordered by truth, with false below undefined and undefined below true.
They can also be ordered by how much they say. In the **knowledge order** undefined is below both
true and false, since it says nothing, and true and false are incomparable, since neither says more
than the other. Kleene's negation and his strong conjunction and disjunction respect this order: a
compound with better-informed parts is at least as well informed. This is Kleene's regularity
condition. The knowledge order has meets and a bottom but no top, since no value says both true and
false; Belnap's four values add one, and Kleene's three are their consistent part.

## Main definitions

* the `PartialOrder`, `OrderBot` and `SemilatticeInf` instances on `Know Trivalent`.

## Main results

* `Trivalent.kLE_iff`: the knowledge order, characterized.
* `Trivalent.truthOrder_ne_knowledgeOrder`: the two orders differ.
* the `Negation Trivalent` instance, `Trivalent.inf_kLE_inf_left`, `Trivalent.sup_kLE_sup_left`: the
  Strong Kleene connectives are knowledge-monotone.
* `Trivalent.kLE_ofProp_eq_true`: Bochvar's assertion operator only adds information.

## Implementation notes

The knowledge order `≤ₖ` is carried by the synonym `Know Trivalent`, as in
`Logic/Bilattice/Defs.lean`.

## References

* [kleene-1952]
* [fitting-1994]
* [belnap-1977]
-/

@[expose] public section

namespace Trivalent

open Bilattice

/-!
### The knowledge order

One value is below another in the knowledge order when the second says everything the first does.
Undefined says nothing and is below every value. True and false each say one thing, and each is
below itself only.
-/

/-- One truth value is below another in the **knowledge order** when it is undefined or the two are
equal. Undefined is therefore below every value, and true and false are incomparable. -/
protected inductive KLE : Trivalent → Trivalent → Prop
  | undefined (a) : Trivalent.KLE .undefined a
  | refl (a) : Trivalent.KLE a a

instance : DecidableRel Trivalent.KLE := fun a b => by
  cases a <;> cases b <;> first | exact isTrue (by constructor!) | exact isFalse (by rintro ⟨_⟩)

instance : Fintype (Know Trivalent) := inferInstanceAs (Fintype Trivalent)

/-- The truth values carry the knowledge order, written `≤ₖ`: undefined is below true and below
false, which are not comparable. -/
instance : LE (Know Trivalent) := ⟨fun a b ↦ Trivalent.KLE (ofKnow a) (ofKnow b)⟩

instance : DecidableLE (Know Trivalent) := fun a b ↦
  inferInstanceAs (Decidable (Trivalent.KLE (ofKnow a) (ofKnow b)))

/-- The knowledge order is a partial order. -/
instance : PartialOrder (Know Trivalent) where
  le_refl _ := KLE.refl _
  le_trans := by decide
  le_antisymm := by decide

/-- Undefined is the least value in the knowledge order. -/
instance : OrderBot (Know Trivalent) where
  bot := toKnow .undefined
  bot_le _ := KLE.undefined _

/-- Two values have a meet in the knowledge order: the value itself if they agree, and undefined if
they differ. -/
instance : SemilatticeInf (Know Trivalent) where
  inf a b := if a = b then a else ⊥
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- One value carries at most the information of another exactly when it is undefined or the two are
the same. -/
theorem kLE_iff {a b : Trivalent} : a ≤ₖ b ↔ a = .undefined ∨ a = b := by
  cases a <;> cases b <;> decide

@[simp] theorem undefined_kLE (a : Trivalent) : .undefined ≤ₖ a := KLE.undefined a

/-- One value carries at most the information of another exactly when the second is true if the
first is, and false if the first is. -/
theorem kLE_iff_eq_true_imp_eq_false_imp {a b : Trivalent} :
    a ≤ₖ b ↔ (a = .true → b = .true) ∧ (a = .false → b = .false) := by
  rw [kLE_iff]; cases a <;> cases b <;> decide

/-- The truth order and the knowledge order differ, since false is below undefined in the truth
order and not in the knowledge order. -/
theorem truthOrder_ne_knowledgeOrder :
    Trivalent.false ≤ .undefined ∧ ¬ Trivalent.false ≤ₖ .undefined := by decide

/-- Kleene's negation respects the knowledge order, which makes it regular in Kleene's sense. It is
the only extension of classical negation that does. -/
instance : Negation Trivalent := ⟨by decide⟩

/-- Strong Kleene conjunction respects the knowledge order in each conjunct, so it is regular. -/
theorem inf_kLE_inf_left {a a' : Trivalent} (b : Trivalent) (h : a ≤ₖ a') : a ⊓ b ≤ₖ a' ⊓ b := by
  revert h; cases a <;> cases a' <;> cases b <;> decide

/-- Strong Kleene disjunction respects the knowledge order in each disjunct, so it is regular. -/
theorem sup_kLE_sup_left {a a' : Trivalent} (b : Trivalent) (h : a ≤ₖ a') : a ⊔ b ≤ₖ a' ⊔ b := by
  revert h; cases a <;> cases a' <;> cases b <;> decide

/-- Bochvar's assertion of a value carries at least the information of the value, so asserting only
adds information. -/
theorem kLE_ofProp_eq_true (a : Trivalent) : a ≤ₖ ofProp (a = .true) := by
  cases a <;> decide

/-- A value carries at most the information of a two-valued proposition's value exactly when, if it
is defined, it is true just in case the proposition holds. -/
theorem kLE_ofProp_iff {a : Trivalent} {P : Prop} [Decidable P] :
    a ≤ₖ ofProp P ↔ (a ≠ .undefined → (a = .true ↔ P)) := by
  rw [kLE_iff]; by_cases h : P <;> cases a <;> simp [h]

end Trivalent
