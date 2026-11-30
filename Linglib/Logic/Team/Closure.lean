module

public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Ideal
public import Mathlib.Order.SupClosed
public import Linglib.Core.Order.UpperLower.OrdConnected

/-!
# Closure properties of team properties

A team is a finite set of points, and a team property is a set of teams. A formula of a team
logic defines the property of the teams that support it, and team logics are classified by the
closure properties of the team properties they define. A team property `P` is

* *downward closed* if it contains every subteam of each of its members, `IsLowerSet P`;
* *upward closed* if it contains every superteam of each of its members, `IsUpperSet P`;
* *convex* if it contains every team between two of its members, `P.OrdConnected`;
* *union closed* if it contains the union of any two of its members, `SupClosed P`;
* has the *empty team property* if `∅ ∈ P`;
* *flat* if a team is in it exactly when the singleton of each of its points is, `Team.IsFlat P`.

The first five are mathlib's predicates on a set in the lattice `Finset α` and are used as such.
This file defines flatness and relates the six.

## Main definitions

* `Team.TeamProperty`: the sets of teams over a type of points.
* `Team.IsFlat`: flatness.

## Main results

* `Team.isFlat_iff`: a team property is flat exactly when it is downward closed and union closed
  and has the empty team property.
* `Team.isFlat_iff_isIdeal`: the flat team properties are the ideals of `Finset α`.
* `Team.isLowerSet_iff_ordConnected`: a team property is downward closed exactly when it is convex
  and, if some team is in it, has the empty team property.
* `Team.isUpperSet_iff_ordConnected`: over finitely many points, a team property is upward closed
  exactly when it is convex and, if some team is in it, contains the team of all points.

## Implementation notes

Union closure is closure under the union of two teams. For a union-closed property this gives the
union of every nonempty finite family of its members, which over finitely many points is every
nonempty family.

## References

* [anttila-knudstorp-2025]
* [anttila-2021]
* [vaananen-2007]
-/

@[expose] public section

namespace Team

variable {α : Type*} {T : Set (Finset α)}

/-- A team property over the points `α` is a set of teams. -/
abbrev TeamProperty (α : Type*) : Type _ := Set (Finset α)

/-- A team property is flat if a team is in it exactly when the singleton of each of its points
is. -/
def IsFlat (T : TeamProperty α) : Prop :=
  ∀ s : Finset α, s ∈ T ↔ ∀ w ∈ s, ({w} : Finset α) ∈ T

/-- A team property is downward closed exactly when it is convex and, if some team is in it, has
the empty team property. -/
theorem isLowerSet_iff_ordConnected : IsLowerSet T ↔ T.OrdConnected ∧ (T.Nonempty → ∅ ∈ T) :=
  _root_.isLowerSet_iff_ordConnected

/-- Over finitely many points, a team property is upward closed exactly when it is convex and, if
some team is in it, contains the team of all points. -/
theorem isUpperSet_iff_ordConnected [Fintype α] :
    IsUpperSet T ↔ T.OrdConnected ∧ (T.Nonempty → Finset.univ ∈ T) :=
  _root_.isUpperSet_iff_ordConnected

variable [DecidableEq α]

/-- A team property is flat exactly when it is downward closed and union closed and has the empty
team property. -/
theorem isFlat_iff : IsFlat T ↔ IsLowerSet T ∧ SupClosed T ∧ ∅ ∈ T := by
  refine ⟨fun h ↦ ⟨fun a b hba ha ↦ (h b).2 fun w hw ↦ (h a).1 ha w (hba hw), fun a ha b hb ↦
      (h _).2 fun w hw ↦ (Finset.mem_union.1 hw).elim ((h a).1 ha w) ((h b).1 hb w),
      (h ∅).2 fun w hw ↦ absurd hw (Finset.notMem_empty w)⟩, fun ⟨hl, hs, he⟩ s ↦
    ⟨fun hs' w hw ↦ hl (Finset.singleton_subset_iff.2 hw) hs', fun h ↦ ?_⟩⟩
  induction s using Finset.induction with
  | empty => exact he
  | insert w t _ ih =>
    rw [Finset.insert_eq]
    exact hs (h w (Finset.mem_insert_self w t)) (ih fun v hv ↦ h v (Finset.mem_insert_of_mem hv))

theorem IsFlat.isLowerSet (h : IsFlat T) : IsLowerSet T := (isFlat_iff.1 h).1

theorem IsFlat.supClosed (h : IsFlat T) : SupClosed T := (isFlat_iff.1 h).2.1

theorem IsFlat.empty_mem (h : IsFlat T) : ∅ ∈ T := (isFlat_iff.1 h).2.2

theorem IsFlat.ordConnected (h : IsFlat T) : T.OrdConnected := h.isLowerSet.ordConnected

/-- The flat team properties are the ideals of `Finset α`. -/
theorem isFlat_iff_isIdeal : IsFlat T ↔ Order.IsIdeal T :=
  isFlat_iff.trans ⟨fun ⟨hl, hs, he⟩ ↦ ⟨hl, ⟨∅, he⟩, hs.directedOn⟩, fun ⟨hl, hne, hd⟩ ↦
    ⟨hl, hl.supClosed_iff_directedOn.2 hd, hl.bot_mem.2 hne⟩⟩

end Team
