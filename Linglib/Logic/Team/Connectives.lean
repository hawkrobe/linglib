module

public import Mathlib.Data.Fintype.Powerset
public import Linglib.Core.Data.Set.Sups
public import Linglib.Logic.Team.Closure

/-!
# Atoms and connectives of team logics

A propositional team logic is given by a choice of atoms and connectives, each an operation on
team properties. This file defines the flat property of a property of points and records how the
connectives that need no relation on the points act on it. The others are mathlib's operations
on sets in the lattice `Finset α`:

* the non-emptiness atom `NE` is `{∅}ᶜ`, and `⊥` is `{∅}`;
* conjunction is `∩` and the Boolean disjunction is `∪`;
* the tensor disjunction of `P` and `Q`, also called split disjunction, holds of the unions of a
  team in `P` with a team in `Q`: it is the pointwise sup `P ⊻ Q`;
* the non-empty teams of `P` are `P \ {∅}`;
* the epistemic might operator, which holds of the teams with a non-empty part in `P`, is the
  upper closure `upperClosure (P \ {∅})`.

Free choice is then mathlib's `upperClosure_sups`: the upper closure of the pointwise sups of two
sets is the intersection of their upper closures, so a team has a non-empty part that splits into
a non-empty part in `P` and one in `Q` exactly when it has a non-empty part in each.

## Main definitions

* `Team.flat`: the flat property of a property of points.

## Main results

* `Team.isIdeal_flat`: `flat p` is an ideal of teams, that is, flat.
* `Team.flat_inf`, `Team.flat_sups_flat`: on flat properties, conjunction and the tensor
  disjunction are the flat properties of the conjunction and the disjunction.
* `Team.mem_upperClosure_diff_empty`: a team is in the upper closure of the non-empty teams of
  `P` exactly when it has a non-empty part in `P`.

## Implementation notes

Points are left abstract: valuations for the propositional logics, worlds for the modal ones,
indices of a world and an assignment for the first-order ones. The tensor disjunction
`(P \ {∅}) ⊻ (Q \ {∅})` of the non-empty teams is the non-empty part of the nonempty disjunction of
Yang and Väänänen, which also holds of the empty team.

## References

* [yang-vaananen-2017]
* [anttila-knudstorp-2025]
* [anttila-2021]
-/

@[expose] public section

open scoped SetFamily

namespace Team

variable {α : Type*} {p q : α → Prop} {P Q : TeamProperty α} {t : Finset α}

/-! ### Flat properties -/

/-- `flat p` holds of the teams all of whose points satisfy `p`. Atoms, and every flat
connective, define such properties. -/
def flat (p : α → Prop) : TeamProperty α := {t | ∀ x ∈ t, p x}

@[simp] theorem mem_flat : t ∈ flat p ↔ ∀ x ∈ t, p x := Iff.rfl

theorem flat_inf (p q : α → Prop) : flat (p ⊓ q) = flat p ∩ flat q :=
  Set.ext fun _ ↦ by simp [flat, forall_and]

@[simp] theorem flat_top : flat (⊤ : α → Prop) = Set.univ := Set.ext fun _ ↦ by simp [flat]

@[simp] theorem flat_bot : flat (⊥ : α → Prop) = {∅} :=
  Set.ext fun _ ↦ by simp [flat, Finset.eq_empty_iff_forall_notMem]

theorem isLowerSet_flat (p : α → Prop) : IsLowerSet (flat p) :=
  fun _ _ hst h x hx ↦ h x (hst hx)

theorem empty_mem_flat (p : α → Prop) : ∅ ∈ flat p :=
  fun _ h ↦ absurd h (Finset.notMem_empty _)

theorem ordConnected_flat (p : α → Prop) : (flat p).OrdConnected :=
  (isLowerSet_flat p).ordConnected

/-! ### Non-empty teams -/

theorem isUpperSet_compl_empty : IsUpperSet ({∅}ᶜ : TeamProperty α) :=
  fun _ _ hst hs h ↦ hs (Finset.subset_empty.1 (h ▸ hst))

/-- A team is in the upper closure of the non-empty teams of `P` exactly when it has a non-empty
part in `P`. -/
theorem mem_upperClosure_diff_empty :
    t ∈ upperClosure (P \ {∅}) ↔ ∃ s ⊆ t, s.Nonempty ∧ s ∈ P :=
  ⟨fun ⟨s, hs, hst⟩ ↦ ⟨s, hst, Finset.nonempty_iff_ne_empty.2 hs.2, hs.1⟩,
    fun ⟨s, hst, hne, hs⟩ ↦ ⟨s, ⟨hs, hne.ne_empty⟩, hst⟩⟩

theorem exists_nonempty_subset_forall_iff (u : Finset α) (p : α → Prop) :
    (∃ t ⊆ u, t.Nonempty ∧ ∀ x ∈ t, p x) ↔ ∃ x ∈ u, p x where
  mp := fun ⟨_, htu, ⟨x, hx⟩, h⟩ ↦ ⟨x, htu hx, h x hx⟩
  mpr := fun ⟨x, hxu, hx⟩ ↦
    ⟨{x}, Finset.singleton_subset_iff.mpr hxu, Finset.singleton_nonempty x,
      fun _ hy ↦ Finset.mem_singleton.mp hy ▸ hx⟩

variable [DecidableEq α]

theorem supClosed_flat (p : α → Prop) : SupClosed (flat p) :=
  fun _ ha _ hb x hx ↦ (Finset.mem_union.1 hx).elim (ha x) (hb x)

/-- The teams throughout which `p` holds form an ideal of teams. -/
theorem isIdeal_flat (p : α → Prop) : Order.IsIdeal (flat p) :=
  ⟨isLowerSet_flat p, ⟨∅, empty_mem_flat p⟩, (supClosed_flat p).directedOn⟩

/-! ### The tensor disjunction -/

theorem mem_flat_sups_flat : t ∈ flat p ⊻ flat q ↔ ∀ x ∈ t, p x ∨ q x where
  mp := fun ⟨_, h₁, _, h₂, hu⟩ x hx ↦ by
    subst hu
    exact (Finset.mem_union.mp hx).imp (h₁ x) (h₂ x)
  mpr h := by
    classical
    exact ⟨t.filter p, fun x hx ↦ (Finset.mem_filter.mp hx).2, t.filter (¬ p ·),
      fun x hx ↦ (h x (Finset.mem_filter.mp hx).1).resolve_left (Finset.mem_filter.mp hx).2,
      Finset.filter_union_filter_not_eq _ _⟩

theorem flat_sups_flat (p q : α → Prop) : flat p ⊻ flat q = flat (p ⊔ q) :=
  Set.ext fun _ ↦ mem_flat_sups_flat

/-- The union of a non-empty team with any team is non-empty. -/
theorem empty_notMem_sups_diff_empty (P Q : TeamProperty α) : ∅ ∉ (P \ {∅}) ⊻ Q :=
  fun ⟨_, ha, _, _, h⟩ ↦ ha.2 (Finset.subset_empty.1 (h ▸ Finset.subset_union_left))

end Team
