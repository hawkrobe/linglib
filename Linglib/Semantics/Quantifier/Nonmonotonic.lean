module

public import Linglib.Logic.Nonmonotonic.Ordering
public import Linglib.Semantics.Quantifier.Selection
public import Linglib.Semantics.Quantifier.Defs

/-!
# Selections and consequence relations

A selection `N` has the consequence relation that holds between `R` and `S` if
`N.select R ⊆ S`. A consequence relation between sets has the type of a determiner denotation.
This file relates the preferential and the rational consequence relations to the properties of
determiner denotations and to the selections of preorders.

## Main results

* `Nonmonotonic.IsPreferential.conservative`: a preferential consequence relation is a
  conservative determiner denotation.
* `Nonmonotonic.IsPreferential.filtrating`: the consequences of a set under a preferential
  consequence relation form a filter.
* `Quantifier.Selection.exists_eq_minimals_iff`: a selection is the selection of a well-founded
  total preorder if and only if its consequence relation is rational and no nonempty set has the
  empty set as a consequence.
* `Quantifier.Selection.exists_eq_minimals_iff_forall_inter`: a selection is the selection of a
  well-founded total preorder if and only if every nonempty set has a selected case and
  `select (R ∩ B) = select R ∩ B` whenever `select R ∩ B` is nonempty.

## Implementation notes

A selection with a selected case in every nonempty set and the intersection condition is a simple
conditional function in the sense of Spohn, who proves that each is the selection of exactly one
well-ordered partition. The intersection condition is Arrow's (C4).

## References

* [kraus-lehmann-magidor-1990]
* [lehmann-magidor-1992]
* [arrow-1959]
* [spohn-1988]
-/

@[expose] public section

open Set

namespace Nonmonotonic.IsPreferential

variable {X : Type*} {d : Quantifier.Det X}

/-- A preferential consequence relation is a conservative determiner denotation. -/
theorem conservative (h : IsPreferential d) : d.Conservative :=
  fun A _ ↦ ⟨fun hB ↦ h.and (h.refl A) hB, fun hB ↦ h.rightWeakening hB inter_subset_right⟩

/-- The consequences of a premise under a preferential relation form a filter. -/
theorem filtrating (h : IsPreferential d) : d.Filtrating :=
  ⟨fun _ _ _ hBC hB ↦ h.rightWeakening hB hBC, fun _ _ _ ↦ h.and⟩

end Nonmonotonic.IsPreferential

namespace Quantifier.Selection

open Nonmonotonic

variable {X : Type*} (N : Selection X)

/-- A selection selects the minimal cases of a well-founded total preorder exactly when its
consequence relation is rational and no nonempty set has the empty set as a consequence. -/
theorem exists_eq_minimals_iff :
    (∃ p : Preorder X, Std.Total p.le ∧ WellFounded p.lt ∧ N = minimals p) ↔
      IsRational (fun R S ↦ N.select R ⊆ S) ∧ ∀ R, N.select R ⊆ ∅ → R = ∅ := by
  refine Iff.trans ?_ (Nonmonotonic.exists_minimals_eq_iff (C := N.select))
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h ▸ rfl, fun h ↦ Selection.ext h.symm⟩

/-- A selection selects the minimal cases of a well-founded total preorder exactly when every
nonempty set has a selected case and the selected cases of `R` in `B`, where there are any, are the
selected cases of `R ∩ B`. -/
theorem exists_eq_minimals_iff_forall_inter :
    (∃ p : Preorder X, Std.Total p.le ∧ WellFounded p.lt ∧ N = minimals p) ↔
      (∀ R : Set X, R.Nonempty → (N.select R).Nonempty) ∧
        ∀ R B : Set X, (N.select R ∩ B).Nonempty → N.select (R ∩ B) = N.select R ∩ B := by
  rw [exists_eq_minimals_iff]
  refine ⟨fun ⟨h, hc⟩ ↦ ⟨fun R hR ↦ nonempty_iff_ne_empty.2 fun he ↦ hR.ne_empty (hc R he.subset),
    fun _ _ ↦ h.inter_eq⟩, fun ⟨hne, hi⟩ ↦ ⟨?_, fun R hR ↦ not_nonempty_iff_eq_empty.1 fun hR' ↦
      (hne R hR').ne_empty (subset_empty_iff.1 hR)⟩⟩
  refine ⟨⟨N.select_subset, fun h h' ↦ h.trans h', fun h h' ↦ subset_inter h h', ?_, ?_⟩, ?_⟩
  · intro φ ψ χ h h' x hx
    rcases N.select_subset _ hx with hφ | hψ
    · exact h (union_inter_cancel_left (s := φ) (t := ψ) ▸ (hi _ φ ⟨x, hx, hφ⟩).symm ▸ ⟨hx, hφ⟩)
    · exact h' (union_inter_cancel_right (s := φ) (t := ψ) ▸ (hi _ ψ ⟨x, hx, hψ⟩).symm ▸ ⟨hx, hψ⟩)
  · intro φ ψ χ h h'
    rcases (N.select φ ∩ ψ).eq_empty_or_nonempty with he | hn
    · have hφ : φ = ∅ := not_nonempty_iff_eq_empty.1 fun hφ ↦
        (hne φ hφ).ne_empty ((inter_eq_left.2 h).symm.trans he)
      exact fun x hx ↦ absurd (N.select_subset _ hx).1 (hφ ▸ notMem_empty x)
    · exact (hi φ ψ hn).subset.trans (inter_subset_left.trans h')
  · intro φ ψ χ h h'
    obtain ⟨x, hx, hxψ⟩ := not_subset.1 h'
    exact (hi φ ψ ⟨x, hx, not_not.1 hxψ⟩).subset.trans (inter_subset_left.trans h)

variable {N}

theorem unions_of_isPreferential (h : IsPreferential fun R S ↦ N.select R ⊆ S) : N.Unions :=
  unions_iff.2 fun _ _ _ ↦ h.or

theorem disjunctivelyRational_of_isRational (h : IsRational fun R S ↦ N.select R ⊆ S) :
    N.DisjunctivelyRational :=
  disjunctivelyRational_iff.2 fun _ _ _ ↦ h.disjunctiveRationality

end Quantifier.Selection
