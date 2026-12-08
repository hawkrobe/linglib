module

public import Linglib.Logic.Nonmonotonic.Ordering
public import Linglib.Logic.Nonmonotonic.Selection.Basic

/-!
# The selections of well-founded total preorders

This file characterizes the selections that select the minimal cases of a well-founded total
preorder, by their consequence relation and by a condition on the selection itself.

## Main results

* `Nonmonotonic.Selection.exists_eq_minimals_comp_restrict_iff`: the consequence relation of a
  selection is rational if and only if the selection selects the minimal cases of a well-founded
  total preorder among the cases of a fixed set.
* `Nonmonotonic.Selection.isRational_of_subsingleton`: a selection of at most one case, under
  which two sets each containing the case selected from the other have the same selected case,
  has a rational consequence relation.
* `Nonmonotonic.Selection.exists_eq_minimals_iff`: a selection is the selection of a well-founded
  total preorder if and only if its consequence relation is rational and no nonempty set has the
  empty set as a consequence.
* `Nonmonotonic.Selection.exists_eq_minimals_iff_forall_inter`: a selection is the selection of a
  well-founded total preorder if and only if every nonempty set has a selected case and
  `select (R ∩ B) = select R ∩ B` whenever `select R ∩ B` is nonempty.
* `Nonmonotonic.Selection.unions_of_isPreferential`: a selection whose consequence relation is
  preferential satisfies the unions condition.
* `Nonmonotonic.Selection.disjunctivelyRational_of_isRational`: a selection whose consequence
  relation is rational is disjunctively rational.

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

namespace Nonmonotonic.Selection

variable {X : Type*} (N : Selection X)

/-- The consequence relation of a selection is rational exactly when it selects the minimal cases
of a well-founded total preorder among the cases of a fixed set. -/
theorem exists_eq_minimals_comp_restrict_iff :
    (∃ (p : Preorder X) (K : Set X), Std.Total p.le ∧ WellFounded p.lt ∧
      N = (minimals p).comp (restrict K)) ↔ IsRational fun R S ↦ N.select R ⊆ S := by
  refine Iff.trans ?_ (Nonmonotonic.exists_minimals_inter_eq_iff (C := N.select))
  exact exists₂_congr fun p K ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h R ↦ h ▸ rfl, fun h ↦ Selection.ext (funext fun R ↦ (h R).symm)⟩

/-- A rational selection selects the minimal cases of its ordering among the cases it selects
from some set. -/
theorem eq_minimals_comp_restrict_support (h : IsRational fun R S ↦ N.select R ⊆ S) :
    N = (minimals h.preorder).comp (restrict N.support) :=
  Selection.ext (funext fun R ↦ (h.minimals_preorder R).symm)

/-- A selection of at most one case from each set, under which two sets each containing the case
selected from the other have the same selected case, has a rational consequence relation. -/
theorem isRational_of_subsingleton (hss : ∀ R, (N.select R).Subsingleton)
    (hN : ∀ R S, N.select S ⊆ R → N.select R ⊆ S → N.select R = N.select S) :
    IsRational fun R S ↦ N.select R ⊆ S where
  refl := N.select_subset
  rightWeakening h hBC := h.trans hBC
  and h h' := subset_inter h h'
  or {φ ψ _} h h' x hx := by
    have hsub {θ : Set X} (hθ : x ∈ θ) : N.select (φ ∪ ψ) ⊆ θ :=
      fun y hy ↦ hss _ hx hy ▸ hθ
    rcases N.select_subset _ hx with hxφ | hxψ
    · rw [hN _ _ ((N.select_subset _).trans subset_union_left) (hsub hxφ)] at hx
      exact h hx
    · rw [hN _ _ ((N.select_subset _).trans subset_union_right) (hsub hxψ)] at hx
      exact h' hx
  cautiousMonotonicity h h' := by
    rw [hN _ _ (subset_inter (N.select_subset _) h) ((N.select_subset _).trans inter_subset_left)]
    exact h'
  rationalMonotonicity {_ ψ _} h h' := by
    obtain ⟨x, hx, hxψ⟩ := not_subset.1 h'
    have hψ : N.select _ ⊆ ψ := fun y hy ↦ hss _ hx hy ▸ not_not.1 hxψ
    rw [hN _ _ (subset_inter (N.select_subset _) hψ)
      ((N.select_subset _).trans inter_subset_left)]
    exact h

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

end Nonmonotonic.Selection
