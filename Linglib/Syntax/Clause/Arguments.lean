/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.ArgumentStructure.Valency
public import Mathlib.Logic.Function.DependsOn

/-!
# Core arguments of a clause token

This file defines `Clause.Arguments α`, the assignment of an `α`, such as a DP, its φ-features or
its number, to each core-argument position of a clause token, with `none` at an unfilled position.
The filled positions are the clause's valency, which fixes the comparative role of each argument.
A property of clause tokens is a function out of `Arguments α`; that it is local to some positions
is mathlib's `DependsOn`, and a role conditions it when replacing the argument bearing that role
can change it. A property local to some positions is conditioned only at them, so one local to
the internal position is conditioned by S and P, an ergative pattern, and one local to the external
position by S and A, an accusative pattern.

## Main definitions

* `Clause.Arguments`, with the shapes `unaccusative`, `unergative`, `transitive` and `empty`.
* `Clause.Arguments.valency`: the filled positions.
* `Clause.Arguments.Conditions`: the roles whose argument conditions a property of clauses.

## Main results

* `Clause.Arguments.mem_of_dependsOn`: a local property is conditioned only at its positions.
* `Clause.Arguments.conditions_iff_of_dependsOn`: a property local to one position is conditioned
  by the roles that position bears.
* `Clause.Arguments.isErgative_conditions`, `Clause.Arguments.isAccusative_conditions`: a property
  local to the internal position is conditioned ergatively, and one local to the external position
  accusatively.

## References

* [harley-2014]
-/

@[expose] public section

namespace Clause

open ArgumentStructure Function

/-- What each core-argument position of a clause token bears, `none` where the
position is unfilled. -/
abbrev Arguments (α : Type*) := ArgPosition → Option α

namespace Arguments

variable {α β : Type*} (x obj subj : α)

/-- An intransitive clause whose sole argument is internal. -/
def unaccusative : Arguments α
  | .internal => some x
  | .external => none

/-- An intransitive clause whose sole argument is external. -/
def unergative : Arguments α
  | .internal => none
  | .external => some x

/-- A transitive clause: an internal argument `obj` and an external one
`subj`. -/
def transitive : Arguments α
  | .internal => some obj
  | .external => some subj

/-- A clause with no core argument filled. -/
def empty : Arguments α := fun _ ↦ none

/-- The filled positions. -/
def valency (c : Arguments α) : Valency := ({p | (c p).isSome} : Finset ArgPosition)

@[simp] theorem mem_valency {c : Arguments α} {p : ArgPosition} :
    p ∈ c.valency ↔ (c p).isSome := by
  simp [valency]

@[simp] theorem valency_unaccusative : (unaccusative x).valency = {.internal} := by
  ext p; cases p <;> simp [unaccusative]

@[simp] theorem valency_unergative : (unergative x).valency = {.external} := by
  ext p; cases p <;> simp [unergative]

@[simp] theorem valency_transitive : (transitive obj subj).valency = {.internal, .external} := by
  ext p; cases p <;> simp [transitive]

@[simp] theorem valency_empty : (empty : Arguments α).valency = ∅ := by
  ext p; simp [empty]

/-! ### Conditioning -/

/-- The argument bearing role `r` conditions the property `F` of clause tokens: in some clause,
replacing that argument alone changes `F`. -/
def Conditions (F : Arguments α → β) (r : ArgumentRole) : Prop :=
  ∃ (c : Arguments α) (p : ArgPosition), c.valency.role p = some r ∧
    ∃ x y : α, F (update c p (some x)) ≠ F (update c p (some y))

/-- A property depending on the positions `s` alone is conditioned only at them: in a clause
where replacing the argument at `p` changes it, `p ∈ s`. -/
theorem mem_of_dependsOn {F : Arguments α → β} {s : Set ArgPosition} (hF : DependsOn F s)
    {c : Arguments α} {p : ArgPosition} {x y : α}
    (h : F (update c p (some x)) ≠ F (update c p (some y))) : p ∈ s := by
  by_contra hp
  refine h (hF fun i hi ↦ ?_)
  rw [update_of_ne (ne_of_mem_of_not_mem hi hp), update_of_ne (ne_of_mem_of_not_mem hi hp)]

section Local

variable {F : Arguments α → β} {p : ArgPosition} {r : ArgumentRole} {x y : α}

private theorem apply_eq_of_dependsOn (hF : DependsOn F {p}) {c c' : Arguments α}
    (h : c p = c' p) : F c = F c' :=
  hF fun _ hi ↦ hi ▸ h

/-- A property local to one position that the argument there can change is conditioned by exactly
the roles that position bears. -/
theorem conditions_iff_of_dependsOn (hF : DependsOn F {p})
    (h : F (update empty p (some x)) ≠ F (update empty p (some y))) :
    Conditions F r ↔ ∃ v : Valency, v.role p = some r := by
  refine ⟨fun ⟨c, q, hr, _, _, hne⟩ ↦ ?_, fun ⟨v, hr⟩ ↦ ?_⟩
  · obtain rfl : q = p := mem_of_dependsOn hF hne
    exact ⟨_, hr⟩
  · refine ⟨fun q ↦ if q ∈ v then some x else none, p, ?_, x, y, fun h' ↦ h ?_⟩
    · rwa [show valency (fun q ↦ if q ∈ v then some x else none) = v by ext q; simp]
    · rw [apply_eq_of_dependsOn hF (c' := update _ p (some x)) (by simp), h']
      exact apply_eq_of_dependsOn hF (by simp)

/-- A property local to the internal position is conditioned ergatively, by S and P and not
by A. -/
theorem isErgative_conditions (hF : DependsOn F {.internal})
    (h : F (unaccusative x) ≠ F (unaccusative y)) : Alignment.IsErgative (Conditions F) := by
  have h' : F (update empty .internal (some x)) ≠ F (update empty .internal (some y)) := fun h' ↦
    h <| (apply_eq_of_dependsOn hF (by simp [unaccusative])).trans <|
      h'.trans (apply_eq_of_dependsOn hF (by simp [unaccusative]))
  simp [Alignment.IsErgative, conditions_iff_of_dependsOn hF h',
    Valency.exists_role_internal_eq_some_iff]

/-- A property local to the external position is conditioned accusatively, by S and A and not
by P. -/
theorem isAccusative_conditions (hF : DependsOn F {.external})
    (h : F (unergative x) ≠ F (unergative y)) : Alignment.IsAccusative (Conditions F) := by
  have h' : F (update empty .external (some x)) ≠ F (update empty .external (some y)) := fun h' ↦
    h <| (apply_eq_of_dependsOn hF (by simp [unergative])).trans <|
      h'.trans (apply_eq_of_dependsOn hF (by simp [unergative]))
  simp [Alignment.IsAccusative, conditions_iff_of_dependsOn hF h',
    Valency.exists_role_external_eq_some_iff]

end Local

end Arguments

end Clause
