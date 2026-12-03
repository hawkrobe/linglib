/-
Copyright (c) 2026 Patrick Elliott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Elliott
-/
module

public import Linglib.Logic.Trivalent.Supervaluation
public import Mathlib.Data.Fintype.Powerset

/-!
# Three-valued truth as sets of classical values

A three-valued truth value leaves open a set of classical values: true leaves only true open, false
only false, and undefined both. A classical value is left open by a truth value when it says at
least as much, so the knowledge order is reverse inclusion of these sets, and a truth value is the
supervaluation of the classical values it leaves open.

## Main definitions

* `Trivalent.toFinset`: the set of classical values a truth value leaves open.
* `Trivalent.orderIsoNonemptyFinset`: the truth values in the knowledge order are the nonempty sets
  of classical values under reverse inclusion.

## Main results

* `Trivalent.mem_toFinset`: a classical value is left open exactly when it says at least as much.
* `Trivalent.toFinset_supervaluation`: over a nonempty family, the supervaluation leaves open the
  classical values taken on the family.

## References

* [van-fraassen-1966]
-/

@[expose] public section

namespace Trivalent

open Bilattice

/-! ### Values as sets of classical values -/

/-- The **set of classical values** of a truth value is the set of values it leaves open: true
alone for true, false alone for false, and both for undefined. -/
def toFinset : Trivalent → Finset Bool
  | .true => {Bool.true}
  | .false => {Bool.false}
  | .undefined => {Bool.true, Bool.false}

@[simp] theorem toFinset_true : toFinset .true = {Bool.true} := rfl

@[simp] theorem toFinset_false : toFinset .false = {Bool.false} := rfl

@[simp] theorem toFinset_undefined : toFinset .undefined = {Bool.true, Bool.false} := rfl

/-- A classical value is left open by a truth value exactly when it says at least as much. -/
theorem mem_toFinset {a : Trivalent} {b : Bool} : b ∈ toFinset a ↔ a ≤ₖ ofProp b := by
  rw [kLE_iff]; cases a <;> cases b <;> decide

theorem true_mem_toFinset {a : Trivalent} : Bool.true ∈ toFinset a ↔ a ≠ .false := by
  cases a <;> decide

theorem false_mem_toFinset {a : Trivalent} : Bool.false ∈ toFinset a ↔ a ≠ .true := by
  cases a <;> decide

theorem toFinset_nonempty (a : Trivalent) : (toFinset a).Nonempty := by
  cases a <;> decide

theorem toFinset_injective : Function.Injective toFinset := by
  intro a b; cases a <;> cases b <;> decide

@[simp] theorem toFinset_inj {a b : Trivalent} : toFinset a = toFinset b ↔ a = b :=
  toFinset_injective.eq_iff

@[simp] theorem toFinset_ofProp (P : Prop) [Decidable P] : toFinset (ofProp P) = {decide P} := by
  by_cases h : P <;> simp [ofProp, h]

/-- The set of a value is the set of its two bivalent readings, its designations at K3 and LP. -/
theorem toFinset_eq_image_threshold_le (a : Trivalent) :
    toFinset a = Finset.univ.image fun d : Trivalent.Designation ↦ decide (d.threshold ≤ a) := by
  cases a <;> decide

@[simp] theorem toFinset_compl (a : Trivalent) : toFinset aᶜ = (toFinset a).image (!·) := by
  cases a <;> decide

/-- The knowledge order is reverse inclusion: a value says more when it leaves fewer classical
values open. -/
theorem kLE_iff_toFinset_subset {a b : Trivalent} : a ≤ₖ b ↔ toFinset b ⊆ toFinset a := by
  rw [kLE_iff]; cases a <;> cases b <;> decide

/-! ### Supervaluation -/

/-- A truth value is the supervaluation of the classical values it leaves open. -/
@[simp] theorem supervaluation_toFinset (a : Trivalent) :
    supervaluation (toFinset a) (· = Bool.true) = a := by
  cases a <;> decide

/-- Over a nonempty family, the supervaluation of `P` leaves open exactly the classical values `P`
takes on the family. -/
theorem toFinset_supervaluation {α : Type*} {s : Finset α} (P : α → Prop) [DecidablePred P]
    (hs : s.Nonempty) : toFinset (supervaluation s P) = s.image fun a ↦ decide (P a) := by
  ext b
  cases b
  · simp [false_mem_toFinset, supervaluation_eq_true_iff]
  · simp [true_mem_toFinset, supervaluation_eq_false_iff, hs]

/-- The truth values in the knowledge order correspond to the nonempty sets of classical values
under reverse inclusion. -/
def orderIsoNonemptyFinset : Know Trivalent ≃o {s : Finset Bool // s.Nonempty}ᵒᵈ where
  toFun a := .toDual ⟨toFinset (ofKnow a), toFinset_nonempty _⟩
  invFun s := toKnow (supervaluation s.ofDual.1 (· = Bool.true))
  left_inv a := supervaluation_toFinset (ofKnow a)
  right_inv s := Subtype.ext (a2 := s.ofDual) <|
    (toFinset_supervaluation _ s.ofDual.2).trans (by simp)
  map_rel_iff' := kLE_iff_toFinset_subset.symm

@[simp] theorem coe_orderIsoNonemptyFinset (a : Know Trivalent) :
    (orderIsoNonemptyFinset a).ofDual.1 = toFinset (ofKnow a) := rfl

end Trivalent
