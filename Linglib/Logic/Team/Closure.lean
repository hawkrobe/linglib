module

public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Order.Ideal
public import Mathlib.Order.SupClosed

/-!
# Closure properties of team properties

A team is a finite set of points, and a team property is a set of teams. A formula of a team
logic defines the property of the teams that support it, and team logics are classified by the
closure properties of the team properties they define. Each is a mathlib predicate on a set in
the lattice `Finset α`, and is used as such. A team property `P` is

* *downward closed* if it contains every subteam of each of its members, `IsLowerSet P`;
* *upward closed* if it contains every superteam of each of its members, `IsUpperSet P`;
* *convex* if it contains every team between two of its members, `P.OrdConnected`;
* *union closed* if it contains the union of any two of its members, `SupClosed P`;
* has the *empty team property* if `∅ ∈ P`;
* *flat* if a team is in it exactly when the singleton of each of its points is. The flat team
  properties are the ideals of `Finset α`, `Order.IsIdeal P`: the downward closed and union
  closed ones with the empty team property.

## Main definitions

* `Team.TeamProperty`: the sets of teams over a type of points.

## Main results

* `Team.isIdeal_iff_forall_singleton_mem`: a team property is an ideal exactly when it is flat.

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

/-- A team property over the points `α` is a set of teams. -/
abbrev TeamProperty (α : Type*) : Type _ := Set (Finset α)

variable {α : Type*} [DecidableEq α] {T : TeamProperty α}

/-- A team property is an ideal exactly when it is flat: a team is in it exactly when the
singleton of each of its points is. -/
theorem isIdeal_iff_forall_singleton_mem :
    Order.IsIdeal T ↔ ∀ s : Finset α, s ∈ T ↔ ∀ w ∈ s, ({w} : Finset α) ∈ T := by
  refine ⟨fun h s ↦ ⟨fun hs w hw ↦ h.IsLowerSet (Finset.singleton_subset_iff.2 hw) hs,
    fun hs ↦ ?_⟩, fun h ↦ ⟨fun a b hba ha ↦ (h b).2 fun w hw ↦ (h a).1 ha w (hba hw),
    ⟨∅, (h ∅).2 fun w hw ↦ absurd hw (Finset.notMem_empty w)⟩,
    SupClosed.directedOn fun a ha b hb ↦ (h _).2 fun w hw ↦
      (Finset.mem_union.1 hw).elim ((h a).1 ha w) ((h b).1 hb w)⟩⟩
  induction s using Finset.induction with
  | empty => exact h.IsLowerSet.bot_mem.2 h.Nonempty
  | insert w t _ ih =>
    rw [Finset.insert_eq]
    exact h.IsLowerSet.supClosed_iff_directedOn.2 h.Directed
      (hs w (Finset.mem_insert_self w t)) (ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv))

end Team
