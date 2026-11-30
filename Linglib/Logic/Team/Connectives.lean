module

public import Mathlib.Data.Fintype.Powerset
public import Linglib.Core.Data.Set.Sups
public import Linglib.Logic.Team.Closure

/-!
# Atoms and connectives of team logics

A propositional team logic is given by a choice of atoms and connectives, each an operation on
team properties. This file defines the ones that need no relation on the points and records the
closure properties of each.

The atoms are `Team.flat p`, the teams throughout which `p` holds; the non-emptiness atom
`Team.ne`; and `{∅}`, the meaning of `⊥`. Conjunction is intersection and the Boolean disjunction
is union. The tensor disjunction of `P` and `Q`, also called split disjunction, holds of the
unions of a team in `P` with a team in `Q`: it is the pointwise sup `P ⊻ Q` in the lattice of
teams. The epistemic might operator `Team.might P` holds of the teams with a non-empty part in
`P`.

## Main definitions

* `Team.flat`: the flat property of a property of points.
* `Team.ne`: the non-emptiness atom.
* `Team.might`: the epistemic might operator.

## Main results

* `Team.isFlat_flat`: `flat p` is flat.
* `Team.flat_inf`, `Team.flat_sups_flat`: on flat properties, conjunction and the tensor
  disjunction are the flat properties of the conjunction and the disjunction.
* `Team.might_eq_sups_univ`: `might P` is the tensor disjunction of `P ∩ ne` with every team.
* `Team.might_inter_ne_sups`: free choice, a team has a non-empty part that splits into a
  non-empty part in `P` and one in `Q` exactly when it has a non-empty part in each.
* `Team.flat_inter_ne_sups`: the tensor disjunction of the non-empty teams in two flat properties
  is the teams in the flat property of the disjunction that have a non-empty part in each.

## Implementation notes

The tensor disjunction is written `P ⊻ Q` and not given a name of its own, so that the lemmas
about pointwise sups apply to it. The tensor disjunction `(P ∩ ne) ⊻ (Q ∩ ne)` of the non-empty
teams is the non-empty part of the nonempty disjunction of Yang and Väänänen, which also holds of
the empty team. Points are left abstract: valuations for the propositional logics, worlds for the
modal ones, indices of a world and an assignment for the first-order ones.

## References

* [yang-vaananen-2017]
* [anttila-knudstorp-2025]
* [anttila-2021]
-/

@[expose] public section

open scoped SetFamily

namespace Team

variable {α : Type*} {p q : α → Prop} {P Q : TeamProperty α} {t : Finset α}

/-! ### The atoms -/

/-- `flat p` holds of the teams all of whose points satisfy `p`. Atoms, and every flat
connective, define such properties. -/
def flat (p : α → Prop) : TeamProperty α := {t | ∀ x ∈ t, p x}

/-- The non-emptiness atom `NE` holds of the non-empty teams. -/
def ne : TeamProperty α := {t | t.Nonempty}

@[simp] theorem mem_flat : t ∈ flat p ↔ ∀ x ∈ t, p x := Iff.rfl

@[simp] theorem mem_ne : t ∈ (ne : TeamProperty α) ↔ t.Nonempty := Iff.rfl

instance flat.instDecidableMem [DecidablePred p] (t : Finset α) : Decidable (t ∈ flat p) :=
  Finset.decidableDforallFinset

instance ne.instDecidableMem (t : Finset α) : Decidable (t ∈ (ne : TeamProperty α)) :=
  inferInstanceAs (Decidable t.Nonempty)

theorem isFlat_flat (p : α → Prop) : IsFlat (flat p) := fun t ↦ by simp

theorem flat_inf (p q : α → Prop) : flat (p ⊓ q) = flat p ∩ flat q :=
  Set.ext fun _ ↦ by simp [flat, forall_and]

@[simp] theorem flat_top : flat (⊤ : α → Prop) = Set.univ := Set.ext fun _ ↦ by simp [flat]

@[simp] theorem flat_bot : flat (⊥ : α → Prop) = {∅} :=
  Set.ext fun _ ↦ by simp [flat, Finset.eq_empty_iff_forall_notMem]

theorem isLowerSet_flat (p : α → Prop) : IsLowerSet (flat p) := (isFlat_flat p).isLowerSet

theorem empty_mem_flat (p : α → Prop) : ∅ ∈ flat p := (isFlat_flat p).empty_mem

theorem ordConnected_flat (p : α → Prop) : (flat p).OrdConnected := (isFlat_flat p).ordConnected

theorem isUpperSet_ne : IsUpperSet (ne : TeamProperty α) := fun _ _ hst hs ↦ hs.mono hst

theorem ordConnected_ne : (ne : TeamProperty α).OrdConnected := isUpperSet_ne.ordConnected

theorem isLowerSet_singleton_empty : IsLowerSet ({∅} : TeamProperty α) := by
  intro s t hts hs
  rw [Set.mem_singleton_iff] at hs ⊢
  exact Finset.subset_empty.mp (hs ▸ hts)

/-! ### The epistemic might operator -/

/-- The epistemic might operator holds of the teams with a non-empty part in `P`
([anttila-knudstorp-2025]). -/
def might (P : TeamProperty α) : TeamProperty α := ↑(upperClosure (P ∩ ne))

@[simp] theorem mem_might : t ∈ might P ↔ ∃ s ⊆ t, s.Nonempty ∧ s ∈ P :=
  ⟨fun ⟨s, ⟨hP, hne⟩, hs⟩ ↦ ⟨s, hs, hne, hP⟩, fun ⟨s, hs, hne, hP⟩ ↦ ⟨s, ⟨hP, hne⟩, hs⟩⟩

theorem isUpperSet_might (P : TeamProperty α) : IsUpperSet (might P) := (upperClosure _).upper

theorem might_union (P Q : TeamProperty α) : might (P ∪ Q) = might P ∪ might Q := by
  rw [might, might, might, Set.union_inter_distrib_right, upperClosure_union, UpperSet.coe_inf]

theorem might_min {U : TeamProperty α} (h : P ∩ ne ⊆ U) (hU : IsUpperSet U) : might P ⊆ U :=
  upperClosure_min h hU

theorem might_mono (h : P ⊆ Q) : might P ⊆ might Q :=
  might_min (fun _ ht ↦ mem_might.2 ⟨_, subset_rfl, ht.2, h ht.1⟩) (isUpperSet_might Q)

theorem exists_nonempty_subset_forall_iff (u : Finset α) (p : α → Prop) :
    (∃ t ⊆ u, t.Nonempty ∧ ∀ x ∈ t, p x) ↔ ∃ x ∈ u, p x where
  mp := fun ⟨_, htu, ⟨x, hx⟩, h⟩ ↦ ⟨x, htu hx, h x hx⟩
  mpr := fun ⟨x, hxu, hx⟩ ↦
    ⟨{x}, Finset.singleton_subset_iff.mpr hxu, Finset.singleton_nonempty x,
      fun _ hy ↦ Finset.mem_singleton.mp hy ▸ hx⟩

theorem mem_might_flat : t ∈ might (flat p) ↔ ∃ x ∈ t, p x :=
  mem_might.trans (exists_nonempty_subset_forall_iff t p)

/-! ### Closure properties of the atoms -/

variable [DecidableEq α]

theorem supClosed_flat (p : α → Prop) : SupClosed (flat p) := (isFlat_flat p).supClosed

theorem supClosed_ne : SupClosed (ne : TeamProperty α) := isUpperSet_ne.supClosed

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

/-- A team has a non-empty part in `P` exactly when it splits into such a part and a remainder:
`might P` is `(P ∧ NE) ∨ ⊤`. -/
theorem might_eq_sups_univ (P : TeamProperty α) : might P = (P ∩ ne) ⊻ Set.univ :=
  (Set.sups_univ _).symm

/-! ### Free choice -/

theorem inter_ne_sups_inter_ne_subset_ne (P Q : TeamProperty α) : (P ∩ ne) ⊻ (Q ∩ ne) ⊆ ne :=
  fun _ ⟨_, ha, _, _, h⟩ ↦ h ▸ ha.2.mono Finset.subset_union_left

/-- Free choice for the epistemic might operator: a team has a non-empty part that splits into a
non-empty part in `P` and a non-empty part in `Q` exactly when it has a non-empty part in each.
The upper closure of pointwise sups is the intersection of the upper closures. -/
theorem might_inter_ne_sups (P Q : TeamProperty α) :
    might ((P ∩ ne) ⊻ (Q ∩ ne)) = might P ∩ might Q := by
  rw [might, Set.inter_eq_left.2 (inter_ne_sups_inter_ne_subset_ne P Q), upperClosure_sups]
  rfl

theorem inter_ne_sups_inter_ne_subset (P Q : TeamProperty α) :
    (P ∩ ne) ⊻ (Q ∩ ne) ⊆ might P ∩ might Q := fun _ ht ↦
  (might_inter_ne_sups P Q).subset
    (subset_upperClosure ⟨ht, inter_ne_sups_inter_ne_subset_ne P Q ht⟩)

/-- A team splits into a non-empty part throughout which `p` holds and one throughout which `q`
holds exactly when `p ∨ q` holds throughout it and it meets both `p` and `q`. -/
theorem flat_inter_ne_sups (p q : α → Prop) : (flat p ∩ ne) ⊻ (flat q ∩ ne) =
    flat (p ⊔ q) ∩ (might (flat p) ∩ might (flat q)) := by
  classical
  refine Set.Subset.antisymm (fun t ht ↦ ⟨?_, inter_ne_sups_inter_ne_subset _ _ ht⟩) ?_
  · exact mem_flat_sups_flat.1 (Set.sups_subset Set.inter_subset_left Set.inter_subset_left ht)
  · rintro t ⟨hc, hp, hq⟩
    obtain ⟨x, hx, hpx⟩ := mem_might_flat.1 hp
    obtain ⟨y, hy, hqy⟩ := mem_might_flat.1 hq
    refine ⟨t.filter p, ⟨fun z hz ↦ (Finset.mem_filter.1 hz).2, x, Finset.mem_filter.2 ⟨hx, hpx⟩⟩,
      t.filter q, ⟨fun z hz ↦ (Finset.mem_filter.1 hz).2, y, Finset.mem_filter.2 ⟨hy, hqy⟩⟩, ?_⟩
    ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (·.1) (·.1), fun hz ↦ (hc z hz).imp (⟨hz, ·⟩) (⟨hz, ·⟩)⟩

end Team
