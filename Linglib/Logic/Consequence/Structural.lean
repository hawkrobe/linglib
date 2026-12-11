/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.RelClasses
public import Mathlib.Order.Zorn

/-!
# Structural rules

A relation $\Gamma \vdash \Delta$ between sets of formulas, read as "if every member of $\Gamma$
holds then some member of $\Delta$ does", may obey the three structural rules of [scott-1974]. It
is monotone when it survives added premises and conclusions, reflexive when each formula yields
itself, and transitive when it is closed under cut. A monotone reflexive relation holds between
overlapping sets. A transitive one admits cut on a single formula, and if it is also monotone it
passes through sets of intermediate conclusions, so that its restriction to single formulas is
transitive in the ordinary sense.

A monotone relation is transitive exactly when every pair of sets that it does not relate extends
to such a pair whose union is the set of all formulas. A compact relation, one that relates two
sets only if it relates finite subsets of them, has such extensions as soon as it is closed under
cut on a single formula, the maximal unrelated pairs being covering.

## Main definitions

* `Consequence.IsTransitive`: closure of a relation between sets of formulas under cut for sets.

## Main results

* `Consequence.overlap`: a monotone reflexive relation holds between overlapping sets.
* `Consequence.IsTransitive.cut`: cut on a single formula.
* `Consequence.IsTransitive.trans`: a monotone transitive relation passes through a set of
  intermediate conclusions.
* `Consequence.IsTransitive.isTrans`: its restriction to single formulas is transitive.
* `Consequence.isTransitive_iff_forall_exists_union_eq_univ`: transitivity as the extension of
  unrelated pairs to covering ones.
* `Consequence.isTransitive_of_cut`: a compact monotone relation closed under cut on one formula
  is transitive.

## Implementation notes

For a relation `r` between sets of formulas, monotonicity is `Monotone (Function.uncurry r)`
and reflexivity is `Std.Refl fun φ ψ ↦ r {φ} {ψ}`. Transitivity is the cut for sets of
[shoesmith-smiley-1978], which quantifies over the partitions of a set `Z` of cut formulas; a
partition is given by its first block `Z₁ ⊆ Z`, the second being `Z \ Z₁`. Transitivity of `r` as
a binary relation on sets would be a different rule, since a set is read conjunctively as premises
and disjunctively as conclusions.

## References

* [scott-1974]
* [shoesmith-smiley-1978]
-/

@[expose] public section

namespace Consequence

variable {Formula : Type*} {r : Set Formula → Set Formula → Prop} {Γ Δ Θ : Set Formula}
  {φ : Formula}

/-- A relation between sets of formulas is transitive when it is closed under cut for sets
([shoesmith-smiley-1978], §2.1): `Γ ⇒ Δ` holds if `Γ, Z₁ ⇒ Z₂, Δ` holds for every partition
`Z₁, Z₂` of a set `Z` of cut formulas. -/
def IsTransitive (r : Set Formula → Set Formula → Prop) : Prop :=
  ∀ ⦃Γ Δ : Set Formula⦄ (Z : Set Formula), (∀ Z₁ ⊆ Z, r (Γ ∪ Z₁) (Z \ Z₁ ∪ Δ)) → r Γ Δ

/-- A monotone relation that holds between each formula and itself holds between overlapping
sets, rule (R) of [scott-1974]. -/
theorem overlap (hm : Monotone (Function.uncurry r)) (hr : Std.Refl fun φ ψ ↦ r {φ} {ψ})
    (h : (Γ ∩ Δ).Nonempty) : r Γ Δ :=
  let ⟨φ, hΓ, hΔ⟩ := h
  hm (show (({φ}, {φ}) : Set Formula × Set Formula) ≤ (Γ, Δ) from
    ⟨Set.singleton_subset_iff.2 hΓ, Set.singleton_subset_iff.2 hΔ⟩) (hr.refl φ)

namespace IsTransitive

/-- Cut on one formula, rule (T) of [scott-1974]. -/
theorem cut (ht : IsTransitive r) (h₁ : r (insert φ Γ) Δ) (h₂ : r Γ (insert φ Δ)) : r Γ Δ :=
  ht {φ} fun Z₁ hZ ↦ by
    rcases Set.subset_singleton_iff_eq.1 hZ with rfl | rfl
    · simpa using h₂
    · simpa using h₁

/-- Whatever follows from single conclusions of `Γ` follows from `Γ`. -/
theorem trans (ht : IsTransitive r) (hm : Monotone (Function.uncurry r))
    (h₁ : ∀ θ ∈ Θ, r Γ {θ}) (h₂ : r Θ Δ) : r Γ Δ :=
  ht Θ fun Z₁ _ ↦ by
    by_cases h : Θ ⊆ Z₁
    · exact hm (show (Θ, Δ) ≤ (Γ ∪ Z₁, Θ \ Z₁ ∪ Δ) from
        ⟨h.trans Set.subset_union_right, Set.subset_union_right⟩) h₂
    · obtain ⟨θ, hθ, hn⟩ := Set.not_subset.1 h
      exact hm (show ((Γ, {θ}) : Set Formula × Set Formula) ≤ (Γ ∪ Z₁, Θ \ Z₁ ∪ Δ) from
        ⟨Set.subset_union_left, Set.singleton_subset_iff.2 (.inl ⟨hθ, hn⟩)⟩) (h₁ θ hθ)

/-- The restriction of a monotone transitive relation to single formulas is transitive. -/
theorem isTrans (ht : IsTransitive r) (hm : Monotone (Function.uncurry r)) :
    IsTrans Formula fun φ ψ ↦ r {φ} {ψ} :=
  ⟨fun _ _ _ h₁ h₂ ↦ ht.trans hm (Set.forall_mem_singleton.2 h₁) h₂⟩

end IsTransitive

/-- A monotone relation is transitive exactly when every pair of sets that it does not relate
extends to such a pair that covers the formulas. -/
theorem isTransitive_iff_forall_exists_union_eq_univ (hm : Monotone (Function.uncurry r)) :
    IsTransitive r ↔
      ∀ Γ Δ, ¬ r Γ Δ → ∃ T U, Γ ⊆ T ∧ Δ ⊆ U ∧ T ∪ U = Set.univ ∧ ¬ r T U := by
  refine ⟨fun ht Γ Δ h ↦ ?_, fun h Γ Δ Z hZ ↦ by_contra fun hn ↦ ?_⟩
  · obtain ⟨Z₁, -, hZ⟩ := not_forall₂.1 (mt (ht (Γ := Γ) (Δ := Δ) Set.univ) h)
    exact ⟨Γ ∪ Z₁, Set.univ \ Z₁ ∪ Δ, Set.subset_union_left, Set.subset_union_right,
      Set.eq_univ_of_forall fun φ ↦ by by_cases h : φ ∈ Z₁ <;> simp [h], hZ⟩
  · obtain ⟨T, U, hΓ, hΔ, hTU, hr⟩ := h Γ Δ hn
    exact hr (hm (show (Γ ∪ Z ∩ T, Z \ (Z ∩ T) ∪ Δ) ≤ (T, U) from
      ⟨Set.union_subset hΓ Set.inter_subset_right, Set.union_subset (fun φ hφ ↦
        (Set.eq_univ_iff_forall.1 hTU φ).resolve_left fun hT ↦ hφ.2 ⟨hφ.1, hT⟩) hΔ⟩)
      (hZ _ Set.inter_subset_left))

/-- A compact monotone relation closed under cut on one formula is closed under cut for sets
([shoesmith-smiley-1978], Theorem 2.9). -/
theorem isTransitive_of_cut (hm : Monotone (Function.uncurry r))
    (hc : ∀ Γ Δ, r Γ Δ → ∃ Γ' ⊆ Γ, ∃ Δ' ⊆ Δ, Γ'.Finite ∧ Δ'.Finite ∧ r Γ' Δ')
    (hcut : ∀ Γ Δ φ, r (insert φ Γ) Δ → r Γ (insert φ Δ) → r Γ Δ) : IsTransitive r := by
  refine (isTransitive_iff_forall_exists_union_eq_univ hm).2 fun Γ Δ h ↦ ?_
  have hub : ∀ c ⊆ {x : Set Formula × Set Formula | ¬ r x.1 x.2}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {x : Set Formula × Set Formula | ¬ r x.1 x.2}, ∀ z ∈ c, z ≤ ub := by
    refine fun c hcs hch y hy ↦ ⟨(⋃ x ∈ c, x.1, ⋃ x ∈ c, x.2), fun hr ↦ ?_, fun z hz ↦
      ⟨Set.subset_biUnion_of_mem (u := Prod.fst) hz, Set.subset_biUnion_of_mem (u := Prod.snd) hz⟩⟩
    obtain ⟨Γ', hΓ', Δ', hΔ', hfΓ, hfΔ, hr'⟩ := hc _ _ hr
    obtain ⟨a, ha, hΓa⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion ⟨y, hy⟩
      (f := Prod.fst) (fun a ha b hb ↦ (hch.total ha hb).elim (fun h ↦ ⟨b, hb, h.1, subset_rfl⟩)
        fun h ↦ ⟨a, ha, subset_rfl, h.1⟩) (s := hfΓ.toFinset) (by simpa using hΓ')
    obtain ⟨b, hb, hΔb⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion ⟨y, hy⟩
      (f := Prod.snd) (fun a ha b hb ↦ (hch.total ha hb).elim (fun h ↦ ⟨b, hb, h.2, subset_rfl⟩)
        fun h ↦ ⟨a, ha, subset_rfl, h.2⟩) (s := hfΔ.toFinset) (by simpa using hΔ')
    rw [Set.Finite.coe_toFinset] at hΓa hΔb
    rcases hch.total ha hb with hab | hba
    · exact hcs hb (hm (show (Γ', Δ') ≤ b from ⟨hΓa.trans hab.1, hΔb⟩) hr')
    · exact hcs ha (hm (show (Γ', Δ') ≤ a from ⟨hΓa, hΔb.trans hba.2⟩) hr')
  obtain ⟨⟨T, U⟩, ⟨hΓ, hΔ⟩, hmax⟩ := zorn_le_nonempty₀ _ hub (Γ, Δ) h
  refine ⟨T, U, hΓ, hΔ, Set.eq_univ_of_forall fun φ ↦ by_contra fun hφ ↦ ?_, hmax.prop⟩
  refine hmax.prop (hcut T U φ (by_contra fun hn ↦ hφ (.inl ?_))
    (by_contra fun hn ↦ hφ (.inr ?_)))
  · exact (hmax.le_of_ge (y := (insert φ T, U)) hn ⟨Set.subset_insert _ _, subset_rfl⟩).1
      (Set.mem_insert _ _)
  · exact (hmax.le_of_ge (y := (T, insert φ U)) hn ⟨subset_rfl, Set.subset_insert _ _⟩).2
      (Set.mem_insert _ _)

end Consequence
