module

public import Linglib.Logic.Nonmonotonic.Selection
public import Linglib.Semantics.Quantifier.Basic

/-!
# The generic operator of a selection

The generic operator GEN of characterizing sentences such as *a cat has a tail* relates a
restrictor to a matrix. Over a selection `N` of the normal cases of each restrictor, GEN is the
consequence relation of `N` read as a determiner: the matrix holds of every normal case of the
restrictor. It is conservative and monotone in its matrix, it is *every* when every case is
normal, and it weakens with its restrictor exactly when the normal cases grow with it.

## Main definitions

* `Nonmonotonic.Selection.gen`: the generic operator of a selection, as a determiner.

## Main results

* `Nonmonotonic.Selection.conservative_gen`: GEN is conservative.
* `Nonmonotonic.Selection.gen_top`: GEN over the greatest selection is *every*.
* `Nonmonotonic.Selection.restrictorAntitone_gen_iff`: GEN is antitone in its restrictor exactly
  when the selection is monotone.
* `Nonmonotonic.Selection.Unions.gen_union`, `Nonmonotonic.Selection.DisjunctivelyRational.gen_or`:
  a generic over a union of restrictors and the generics over its parts.

## Implementation notes

GEN is a `Quantifier.Det`, so that it is compared with *every*, *most* and the frequency
determiners as one determiner among others.

## References

* [krifka-etal-1995]
* [asher-morreau-1995]
-/

@[expose] public section

/-! ### Consequence relations as determiner denotations -/

namespace Nonmonotonic.IsPreferential

variable {X : Type*} {d : Quantifier.Det X}

/-- A preferential consequence relation is a conservative determiner denotation. -/
theorem conservative (h : IsPreferential d) : d.Conservative :=
  fun A _ ↦ ⟨fun hB ↦ h.and (h.refl A) hB, fun hB ↦ h.rightWeakening hB Set.inter_subset_right⟩

/-- The consequences of a premise under a preferential relation form a filter. -/
theorem filtrating (h : IsPreferential d) : d.Filtrating :=
  ⟨fun _ _ _ hBC hB ↦ h.rightWeakening hB hBC, fun _ _ _ ↦ h.and⟩

end Nonmonotonic.IsPreferential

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

/-- Two generics with one restrictor whose matrices are disjoint on it leave the restrictor no
normal case. -/
theorem select_eq_empty_of_disjoint (hS : N.gen R S) (hS' : N.gen R S')
    (h : Disjoint (R ∩ S) S') : N.select R = ∅ :=
  disjoint_self.1 (h.mono (subset_inter (N.select_subset R) hS) hS')

/-- GEN restricted to a single case with a selected case says that the matrix holds of it. -/
theorem gen_singleton_iff {a : X} (h : (N.select {a}).Nonempty) : N.gen {a} S ↔ a ∈ S := by
  rw [gen_iff, N.select_singleton h, singleton_subset_iff]

/-- Fewer normal cases make more generics true. -/
theorem gen_anti (h : N₁ ≤ N₂) (hS : N₂.gen R S) : N₁.gen R S :=
  (h R).trans hS

/-- GEN over the selected cases of the restrictor is GEN of the selection composed with itself. -/
theorem gen_select : N.gen (N.select R) S ↔ (N.comp N).gen R S := Iff.rfl

/-- Under an idempotent selection, GEN restricted to the selected cases of a restrictor is GEN
restricted to it. -/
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
