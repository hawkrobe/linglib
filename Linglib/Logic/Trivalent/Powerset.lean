/-
Copyright (c) 2026 Patrick Elliott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Elliott
-/
module

public import Linglib.Logic.Trivalent.Knowledge
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Powerset

/-!
# Three-valued truth as sets of classical values

A three-valued truth value leaves open a set of classical values: true leaves only true open, false
only false, and undefined both. A classical value is left open by a truth value when it says at
least as much, so the knowledge order is reverse inclusion of these sets, and a truth value is the
supervaluation of the classical values it leaves open.

The strong extension of a Boolean operation is its supervaluation over the classical values its
arguments leave open. It agrees with the operation on classical values, it is regular, that is,
monotone for the knowledge order, and every regular operation that agrees with the Boolean one says
at most as much. Kleene's strong tables are the strong extensions of the classical ones, and his
weak conjunction and disjunction are the strong extension of no Boolean operation.

## Main definitions

* `Trivalent.toFinset`: the set of classical values a truth value leaves open.
* `Trivalent.orderIsoNonemptyFinset`: the truth values in the knowledge order are the nonempty sets
  of classical values under reverse inclusion.
* `Trivalent.strongExtension₂`: the strong extension of a binary Boolean operation.

## Main results

* `Trivalent.toFinset_supervaluation`: over a nonempty family, the supervaluation leaves open the
  classical values taken on the family.
* `Trivalent.kLE_strongExtension₂`: the strong extension is the greatest regular extension.
* `Trivalent.strongExtension₂_and`, `Trivalent.strongExtension₂_or`,
  `Trivalent.strongExtension₂_imp`, `Trivalent.strongExtension₂_beq`: the Strong Kleene
  connectives are the strong extensions of `&&`, `||`, the material conditional and `==`.
* `Trivalent.meetWeak_kLE_inf`, `Trivalent.joinWeak_kLE_sup`: the Weak Kleene connectives say at
  most what the strong ones do.

## References

* [kleene-1952]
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

/-! ### Strong extensions -/

section StrongExtension

variable {f : Bool → Bool → Bool} {a a' b b' : Trivalent}

/-- The **strong extension** of a binary Boolean operation is its supervaluation over the classical
values its arguments leave open: true or false where every way of settling the arguments gives that
value, and undefined otherwise. -/
def strongExtension₂ (f : Bool → Bool → Bool) (a b : Trivalent) : Trivalent :=
  supervaluation (toFinset a ×ˢ toFinset b) fun p ↦ f p.1 p.2

/-- The strong extension leaves open the values of the operation on the classical values its
arguments leave open. -/
theorem toFinset_strongExtension₂ (f : Bool → Bool → Bool) (a b : Trivalent) :
    toFinset (strongExtension₂ f a b) = Finset.image₂ f (toFinset a) (toFinset b) := by
  rw [strongExtension₂,
    toFinset_supervaluation _ ((toFinset_nonempty a).product (toFinset_nonempty b))]
  simp [Finset.image₂, Function.uncurry_def]

/-- The strong extension agrees with the operation on classical values. -/
@[simp] theorem strongExtension₂_ofProp (f : Bool → Bool → Bool) (P Q : Prop) [Decidable P]
    [Decidable Q] :
    strongExtension₂ f (ofProp P) (ofProp Q) = ofProp (f (decide P) (decide Q)) := by
  simp [strongExtension₂]

/-- The strong extension is regular: more information about the arguments gives more information
about the value. -/
theorem strongExtension₂_kLE_strongExtension₂ (f : Bool → Bool → Bool) (ha : a ≤ₖ a')
    (hb : b ≤ₖ b') : strongExtension₂ f a b ≤ₖ strongExtension₂ f a' b' :=
  supervaluation_kLE_supervaluation _
    (Finset.product_subset_product (kLE_iff_toFinset_subset.1 ha) (kLE_iff_toFinset_subset.1 hb))
    ((toFinset_nonempty a').product (toFinset_nonempty b'))

/-- The strong extension is the greatest regular extension: a regular operation that agrees with a
Boolean operation on classical values has the strong extension's value wherever it is defined.
This is the sense in which [kleene-1952] calls the strong tables the strongest regular extensions
of the classical ones. -/
theorem kLE_strongExtension₂ {g : Trivalent → Trivalent → Trivalent}
    (hg : ∀ ⦃a a' b b'⦄, a ≤ₖ a' → b ≤ₖ b' → g a b ≤ₖ g a' b')
    (hf : ∀ x y : Bool, g (ofProp x) (ofProp y) = ofProp (f x y)) (a b : Trivalent) :
    g a b ≤ₖ strongExtension₂ f a b := by
  refine (kLE_supervaluation_iff ((toFinset_nonempty a).product (toFinset_nonempty b))).2
    fun p hp ↦ ?_
  rw [Finset.mem_product, mem_toFinset, mem_toFinset] at hp
  exact hf p.1 p.2 ▸ hg hp.1 hp.2

/-- Strong Kleene conjunction is the strong extension of `&&`. -/
@[simp] theorem strongExtension₂_and (a b : Trivalent) :
    strongExtension₂ (· && ·) a b = a ⊓ b := by
  revert a b; decide

/-- Strong Kleene disjunction is the strong extension of `||`. -/
@[simp] theorem strongExtension₂_or (a b : Trivalent) :
    strongExtension₂ (· || ·) a b = a ⊔ b := by
  revert a b; decide

/-- The Strong Kleene conditional is the strong extension of the material conditional. -/
@[simp] theorem strongExtension₂_imp (a b : Trivalent) :
    strongExtension₂ (fun x y ↦ !x || y) a b = aᶜ ⊔ b := by
  revert a b; decide

/-- The Strong Kleene biconditional is the strong extension of `==`. -/
@[simp] theorem strongExtension₂_beq (a b : Trivalent) :
    strongExtension₂ (· == ·) a b = (aᶜ ⊔ b) ⊓ (a ⊔ bᶜ) := by
  revert a b; decide

/-- Weak Kleene conjunction is a regular extension of `&&`, so it says at most what the strong
conjunction does. -/
theorem meetWeak_kLE_inf (a b : Trivalent) : meetWeak a b ≤ₖ a ⊓ b :=
  strongExtension₂_and a b ▸ kLE_strongExtension₂ (by decide) (by decide) a b

/-- Weak Kleene disjunction is a regular extension of `||`, so it says at most what the strong
disjunction does. -/
theorem joinWeak_kLE_sup (a b : Trivalent) : joinWeak a b ≤ₖ a ⊔ b :=
  strongExtension₂_or a b ▸ kLE_strongExtension₂ (by decide) (by decide) a b

/-- Weak Kleene conjunction is the strong extension of no Boolean operation, since an undefined
operand makes it undefined even where every way of settling the operand gives the same value. -/
theorem meetWeak_ne_strongExtension₂ (f : Bool → Bool → Bool) :
    meetWeak ≠ strongExtension₂ f := by
  revert f; decide

/-- Weak Kleene disjunction is the strong extension of no Boolean operation. -/
theorem joinWeak_ne_strongExtension₂ (f : Bool → Bool → Bool) :
    joinWeak ≠ strongExtension₂ f := by
  revert f; decide

end StrongExtension

end Trivalent
