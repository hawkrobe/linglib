module

public import Linglib.Logic.Nonmonotonic.Selection.Basic
public import Linglib.Semantics.Quantifier.Basic
public import Mathlib.Order.Filter.Defs

/-!
# The generic operator of a selection

The generic operator GEN of characterizing sentences such as *a cat has a tail* relates a
restrictor to a matrix. Over a selection `N` of the normal cases of each restrictor, GEN is the
consequence relation of `N` as a determiner denotation: `N.gen R S ↔ N.select R ⊆ S`.

## Main definitions

* `Nonmonotonic.Selection.gen`: the generic operator of a selection.

## Main results

* `Nonmonotonic.Selection.conservative_gen`: GEN is conservative.
* `Nonmonotonic.Selection.gen_top`: GEN over the greatest selection is *every*.
* `Nonmonotonic.Selection.restrictorAntitone_gen_iff`: GEN is antitone in its restrictor if and
  only if the selection is monotone.
* `Nonmonotonic.Selection.Unions.gen_union`: under the unions condition a generic that holds of
  two restrictors holds of their union.
* `Nonmonotonic.Selection.DisjunctivelyRational.gen_or`: under disjunctive rationality a generic
  that holds of a union of restrictors holds of one of them.

## Implementation notes

GEN is a `Quantifier.Det`, so that it is compared with *every*, *most* and the frequency
determiners as one determiner among others.

## References

* [krifka-etal-1995]
* [asher-morreau-1995]
-/

@[expose] public section

namespace Nonmonotonic.Selection

open Quantifier Set

variable {X : Type*} (N : Selection X) {N₁ N₂ : Selection X} {R R' S S' : Set X}

/-- GEN with restrictor `R` and matrix `S` holds when every normal case of `R`, the cases the
selection selects, is a case of `S`. -/
def gen : Det X := fun R S ↦ N.select R ⊆ S

@[simp]
theorem gen_iff : N.gen R S ↔ N.select R ⊆ S := Iff.rfl

/-- The universal generalization entails the generic one. -/
theorem gen_of_subset (h : R ⊆ S) : N.gen R S :=
  (N.select_subset R).trans h

theorem disjoint_select_of_disjoint (hS : N.gen R S) (hS' : N.gen R' S') (h : Disjoint S S') :
    Disjoint (N.select R) (N.select R') :=
  h.mono hS hS'

theorem select_eq_empty_of_disjoint (hS : N.gen R S) (hS' : N.gen R S')
    (h : Disjoint (R ∩ S) S') : N.select R = ∅ :=
  disjoint_self.1 (h.mono (subset_inter (N.select_subset R) hS) hS')

theorem gen_singleton_iff {a : X} (h : (N.select {a}).Nonempty) : N.gen {a} S ↔ a ∈ S := by
  rw [gen_iff, N.select_singleton h, singleton_subset_iff]

theorem gen_anti (h : N₁ ≤ N₂) (hS : N₂.gen R S) : N₁.gen R S :=
  (h R).trans hS

theorem gen_select : N.gen (N.select R) S ↔ (N.comp N).gen R S := Iff.rfl

theorem gen_select_iff (h : IsIdempotentElem N) : N.gen (N.select R) S ↔ N.gen R S := by
  rw [gen_select, ← mul_def, h.eq]

theorem conservative_gen : N.gen.Conservative :=
  fun R S ↦ by simp [N.select_subset R]

theorem scopeMonotone_gen : N.gen.ScopeMonotone :=
  fun _ _ _ h hS ↦ hS.trans h

theorem scopeIntersective_gen : N.gen.ScopeIntersective :=
  fun _ _ _ hS hS' ↦ subset_inter hS hS'

/-- The matrices of GEN at a restrictor form a filter, the principal filter of the normal
cases. -/
theorem filtrating_gen : N.gen.Filtrating :=
  ⟨N.scopeMonotone_gen, N.scopeIntersective_gen⟩

theorem gen_iff_mem_principal : N.gen R S ↔ S ∈ Filter.principal (N.select R) :=
  Filter.mem_principal.symm

theorem gen_top : (⊤ : Selection X).gen = Det.every := rfl

/-- GEN weakens with its restrictor exactly when the selected cases grow with it. -/
theorem restrictorAntitone_gen_iff : N.gen.RestrictorAntitone ↔ Monotone N.select :=
  ⟨fun h _ R' hRR' ↦ h (N.select R') hRR' subset_rfl, fun h _ _ _ hRR' hS ↦ (h hRR').trans hS⟩

/-- Under the unions condition a generic that holds of two restrictors holds of their union. -/
theorem Unions.gen_union {N : Selection X} (h : N.Unions) (hS : N.gen R S) (hS' : N.gen R' S) :
    N.gen (R ∪ R') S :=
  unions_iff.1 h R R' S hS hS'

/-- Under disjunctive rationality a generic that holds of a union holds of one of its parts. -/
theorem DisjunctivelyRational.gen_or {N : Selection X} (h : N.DisjunctivelyRational)
    (hS : N.gen (R ∪ R') S) : N.gen R S ∨ N.gen R' S :=
  disjunctivelyRational_iff.1 h R R' S hS

end Nonmonotonic.Selection
