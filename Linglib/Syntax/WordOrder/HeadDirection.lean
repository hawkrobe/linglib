/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.Edge
public import Mathlib.Order.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Head direction

The order of a head relative to one of its dependents is head-initial or head-final. This file
defines the two directions, the direction at given positions, and the edge of its dependents at
which a head stands.

## Main definitions

* `HeadDirection`: head-initial or head-final.
* `HeadDirection.ofLT`: the direction at given positions.
* `HeadDirection.headEdge`, `HeadDirection.equivEdge`: the edge of its dependents at which the
  head stands, such as the edge of a coordination whose conjunct an adjacent selector or probe
  sees.

## References

* [dryer-1992]
* [greenberg-1963]
-/

@[expose] public section

/-- The order of a head and one of its dependents is head-initial if the head precedes, as a verb
precedes its object in VO order and a preposition its noun phrase, and head-final otherwise. -/
inductive HeadDirection where
  | headInitial
  | headFinal
  deriving DecidableEq, Repr, Fintype

namespace HeadDirection

/-- The opposite direction. -/
def swap : HeadDirection → HeadDirection
  | headInitial => headFinal
  | headFinal => headInitial

@[simp] theorem swap_headInitial : headInitial.swap = headFinal := rfl

@[simp] theorem swap_headFinal : headFinal.swap = headInitial := rfl

@[simp] theorem swap_swap : ∀ d : HeadDirection, d.swap.swap = d := by decide

theorem swap_involutive : Function.Involutive swap := swap_swap

theorem swap_injective : Function.Injective swap := swap_involutive.injective

theorem swap_ne_self : ∀ d : HeadDirection, d.swap ≠ d := by decide

theorem swap_eq_iff_eq_swap {d e : HeadDirection} : d.swap = e ↔ d = e.swap :=
  swap_involutive.eq_iff

theorem eq_or_eq_swap : ∀ d e : HeadDirection, e = d ∨ e = d.swap := by decide

section ofLT

variable {α : Type*} [LT α] [DecidableLT α] {head dep : α}

/-- The direction of a head at position `head` with a dependent at position `dep`. -/
def ofLT (head dep : α) : HeadDirection := if head < dep then headInitial else headFinal

@[simp] theorem ofLT_eq_headInitial : ofLT head dep = headInitial ↔ head < dep := by
  unfold ofLT; split <;> simp [*]

@[simp] theorem ofLT_eq_headFinal : ofLT head dep = headFinal ↔ ¬ head < dep := by
  unfold ofLT; split <;> simp [*]

end ofLT

theorem ofLT_swap {α : Type*} [LinearOrder α] {head dep : α} (h : head ≠ dep) :
    ofLT dep head = (ofLT head dep).swap := by
  rcases lt_or_gt_of_ne h with hlt | hlt <;> simp [ofLT, hlt, lt_asymm hlt]

/-- The edge of its dependents at which a head stands, the left one for a head-initial head, so
that `d.headEdge.takeAt 1 l` holds the dependent of `l` next to the head. -/
def headEdge : HeadDirection → Edge
  | headInitial => .left
  | headFinal => .right

@[simp] theorem headEdge_headInitial : headInitial.headEdge = .left := rfl

@[simp] theorem headEdge_headFinal : headFinal.headEdge = .right := rfl

@[simp] theorem headEdge_swap : ∀ d : HeadDirection, d.swap.headEdge = d.headEdge.swap := by
  decide

/-- Head directions correspond to edges, a head-initial head standing at the left edge of its
dependents. -/
def equivEdge : HeadDirection ≃ Edge where
  toFun := headEdge
  invFun
    | .left => headInitial
    | .right => headFinal
  left_inv := by decide
  right_inv := by decide

@[simp] theorem coe_equivEdge : ⇑equivEdge = headEdge := rfl

theorem headEdge_injective : Function.Injective headEdge := equivEdge.injective

end HeadDirection
