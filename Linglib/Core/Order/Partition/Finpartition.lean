/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Partition.Finpartition

/-!
# The partition into minterms

A finite family `φ : ι → α` in a Boolean algebra has a minterm at each polarity assignment
`σ : ι → Bool`: the meet of `φ i` for the `i` with `σ i` true and of `(φ i)ᶜ` for the others.
Distinct minterms are disjoint and together they join to `⊤`, so the nonzero ones are the parts of
a partition of `⊤`. A family indexed by `ι` has at most `2 ^ card ι` of them, the minterms of the
union of two families are the meets of a minterm of each, and those of a pairwise disjoint family
are its nonzero members and the complement of their join.

## Main definitions

* `minterm φ σ`: the meet of `φ i` for the `i` with `σ i` true and of `(φ i)ᶜ` for the others.
* `Finpartition.minterms φ`: the partition of `⊤` into the nonzero minterms of `φ`.
* `Finpartition.equivPartsMinterms φ`: the nonzero minterms correspond to the polarity
  assignments at which the minterm does not vanish.

## Main results

* `disjoint_minterm`, `sup_minterm`: distinct minterms are disjoint and the minterms join to `⊤`.
* `Finpartition.card_parts_minterms_le_two_pow`: a family indexed by `ι` has at most
  `2 ^ card ι` nonzero minterms.
* `Finpartition.minterms_sumElim`: the minterms of a union of two families are the meet of the
  two partitions.
* `Finpartition.parts_minterms_of_pairwise_disjoint`: the nonzero minterms of a pairwise disjoint
  family are its nonzero members and the complement of their join.

## Implementation notes

Mathlib's `Finpartition.atomise` is the analogous partition of a finset cut along a family of
finsets.

[UPSTREAM] candidates for `Mathlib.Order.Partition.Finpartition`.
-/

@[expose] public section

open Finset

/-! ### Minterms -/

section Minterm

variable {α ι κ : Type*} [BooleanAlgebra α] [Fintype ι] [Fintype κ]

/-- The minterm of `φ` at `σ` is the meet of `φ i` for the `i` with `σ i` true and of `(φ i)ᶜ`
for the others. -/
def minterm (φ : ι → α) (σ : ι → Bool) : α :=
  univ.inf fun i ↦ if σ i then φ i else (φ i)ᶜ

variable {φ : ι → α} {σ τ : ι → Bool} {i : ι}

theorem minterm_le_of_true (h : σ i = true) : minterm φ σ ≤ φ i :=
  (inf_le (f := fun i ↦ if σ i then φ i else (φ i)ᶜ) (mem_univ i)).trans_eq (by simp [h])

theorem minterm_le_compl_of_false (h : σ i = false) : minterm φ σ ≤ (φ i)ᶜ :=
  (inf_le (f := fun i ↦ if σ i then φ i else (φ i)ᶜ) (mem_univ i)).trans_eq (by simp [h])

theorem minterm_false : minterm φ (fun _ ↦ false) = (univ.sup φ)ᶜ := by
  simp [minterm, Finset.compl_sup]

theorem minterm_le_iff (h : minterm φ σ ≠ ⊥) : minterm φ σ ≤ φ i ↔ σ i = true :=
  ⟨fun hle ↦ by_contra fun hσ ↦ h <| le_bot_iff.1 <| (le_inf hle <|
    minterm_le_compl_of_false (Bool.eq_false_iff.2 hσ)).trans_eq (inf_compl_self _),
    minterm_le_of_true⟩

theorem disjoint_minterm (h : σ ≠ τ) : Disjoint (minterm φ σ) (minterm φ τ) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  cases hσ : σ i
  · have hτ : τ i = true := by simpa [hσ] using hi.symm
    exact (disjoint_compl_left.mono_left (minterm_le_compl_of_false hσ)).mono_right
      (minterm_le_of_true hτ)
  · have hτ : τ i = false := by simpa [hσ] using hi.symm
    exact (disjoint_compl_right.mono_left (minterm_le_of_true hσ)).mono_right
      (minterm_le_compl_of_false hτ)

/-- An element lies in a minterm of a family of finsets when it lies in exactly the members the
polarity assignment makes true. -/
theorem mem_minterm {β : Type*} [Fintype β] [DecidableEq β] {s : ι → Finset β} {b : β} :
    b ∈ minterm s σ ↔ ∀ i, (b ∈ s i ↔ σ i = true) := by
  simp only [minterm, Finset.mem_inf, mem_univ, true_implies]
  refine forall_congr' fun i ↦ ?_
  cases σ i <;> simp

theorem minterm_sumElim (φ : ι → α) (ψ : κ → α) (σ : ι ⊕ κ → Bool) :
    minterm (Sum.elim φ ψ) σ = minterm φ (σ ∘ .inl) ⊓ minterm ψ (σ ∘ .inr) := by
  simp only [minterm, ← univ_disjSum_univ, inf_disjSum]
  rfl

theorem minterm_comp_equiv (e : κ ≃ ι) (φ : ι → α) (σ : κ → Bool) :
    minterm (φ ∘ e) σ = minterm φ (σ ∘ e.symm) := by
  rw [minterm, minterm, ← univ_map_equiv_to_embedding e, inf_map]
  congr 1
  funext k
  simp

variable [DecidableEq ι]

variable (φ) in
/-- The minterms of a family join to `⊤`. -/
theorem sup_minterm : univ.sup (minterm φ) = ⊤ := by
  suffices ∀ s : Finset ι,
      univ.sup (fun σ : ι → Bool ↦ s.inf fun i ↦ if σ i then φ i else (φ i)ᶜ) = ⊤ from this univ
  intro s
  induction s using Finset.induction with
  | empty => simp [sup_const univ_nonempty]
  | insert j s hj ih =>
    refine eq_top_iff.2 (ih.symm.trans_le (Finset.sup_le fun σ _ ↦ ?_))
    set g : (ι → Bool) → α := fun τ ↦ s.inf fun i ↦ if τ i then φ i else (φ i)ᶜ
    have hg (b : Bool) : g (Function.update σ j b) = g σ :=
      Finset.inf_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    calc g σ = (φ j ⊓ g σ) ⊔ ((φ j)ᶜ ⊓ g σ) := by rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
      _ ≤ _ := by
        refine sup_le (le_sup_of_le (mem_univ (Function.update σ j true)) (le_of_eq ?_))
          (le_sup_of_le (mem_univ (Function.update σ j false)) (le_of_eq ?_))
        · rw [Finset.inf_insert, Function.update_self, ← hg true]; rfl
        · rw [Finset.inf_insert, Function.update_self, ← hg false]; rfl

/-- A nonzero element meets some minterm. -/
theorem exists_not_disjoint_minterm {x : α} (hx : x ≠ ⊥) : ∃ σ, ¬ Disjoint x (minterm φ σ) := by
  by_contra! h
  exact hx (disjoint_top.1 (sup_minterm φ ▸ Finset.disjoint_sup_right.2 fun σ _ ↦ h σ))

section PairwiseDisjoint

open Function

variable (h : Pairwise (Disjoint on φ))
include h

omit [DecidableEq ι] in
theorem minterm_eq_bot_of_pairwise_disjoint {j : ι} (hij : i ≠ j) (hi : σ i = true)
    (hj : σ j = true) : minterm φ σ = ⊥ :=
  le_bot_iff.1 <| (le_inf (minterm_le_of_true hi) (minterm_le_of_true hj)).trans (h hij).le_bot

/-- In a pairwise disjoint family, the minterm true at `i` alone is `φ i`. -/
theorem minterm_single_of_pairwise_disjoint (i : ι) :
    minterm φ (fun j ↦ decide (j = i)) = φ i :=
  le_antisymm (minterm_le_of_true (by simp)) <| Finset.le_inf fun j _ ↦ by
    by_cases hj : j = i
    · simp [hj]
    · simpa [hj] using (h (Ne.symm hj)).le_compl_right

end PairwiseDisjoint

end Minterm

namespace Finpartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The partition into minterms -/

section Minterms

variable {α κ : Type*} [BooleanAlgebra α] [DecidableEq α]

variable (φ : ι → α) in
/-- The partition of `⊤` generated by a family has its nonzero minterms as parts. -/
def minterms : Finpartition (⊤ : α) :=
  .ofErase (univ.image (minterm φ))
    (Set.PairwiseDisjoint.supIndep fun a ha b hb hab ↦ by
      obtain ⟨σ, -, rfl⟩ := mem_image.1 ha
      obtain ⟨τ, -, rfl⟩ := mem_image.1 hb
      exact disjoint_minterm fun h ↦ hab (h ▸ rfl))
    (by rw [sup_image, Function.id_comp, sup_minterm])

theorem mem_minterms_parts {φ : ι → α} {a : α} :
    a ∈ (minterms φ).parts ↔ a ≠ ⊥ ∧ ∃ σ, minterm φ σ = a := by
  simp [minterms]

variable (φ : ι → α) in
/-- The nonzero minterms of a family correspond to the polarity assignments at which its minterm
does not vanish. -/
noncomputable def equivPartsMinterms : {σ // minterm φ σ ≠ ⊥} ≃ (minterms φ).parts :=
  .ofBijective (fun σ ↦ ⟨minterm φ σ, mem_minterms_parts.2 ⟨σ.2, σ, rfl⟩⟩)
    ⟨fun σ τ h ↦ Subtype.ext <| by_contra fun hne ↦ σ.2 <| disjoint_self.1 <|
      (disjoint_minterm hne).mono_right (congrArg Subtype.val h).le,
    fun a ↦ by
      obtain ⟨ha, σ, hσ⟩ := mem_minterms_parts.1 a.2
      exact ⟨⟨σ, hσ ▸ ha⟩, Subtype.ext hσ⟩⟩

@[simp] theorem coe_equivPartsMinterms {φ : ι → α} (σ : {σ // minterm φ σ ≠ ⊥}) :
    (equivPartsMinterms φ σ : α) = minterm φ σ :=
  rfl

variable (φ : ι → α) in
theorem card_parts_minterms : #(minterms φ).parts = #{σ | minterm φ σ ≠ ⊥} := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (equivPartsMinterms φ), Fintype.card_subtype]

variable (φ : ι → α) in
/-- A family indexed by `ι` has at most `2 ^ card ι` nonzero minterms. -/
theorem card_parts_minterms_le_two_pow : #(minterms φ).parts ≤ 2 ^ Fintype.card ι :=
  (card_parts_minterms φ).trans_le <| (card_filter_le _ _).trans_eq <| by simp

theorem parts_minterms_comp_equiv [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (φ : ι → α) :
    (minterms (φ ∘ e)).parts = (minterms φ).parts := by
  ext a
  simp only [mem_minterms_parts, minterm_comp_equiv]
  refine and_congr_right fun _ ↦ ⟨fun ⟨σ, h⟩ ↦ ⟨_, h⟩, fun ⟨τ, h⟩ ↦ ⟨τ ∘ e, ?_⟩⟩
  simpa [Function.comp_assoc] using h

/-- The minterms of the union of two families form the meet of their partitions into minterms. -/
theorem minterms_sumElim [Fintype κ] [DecidableEq κ] (φ : ι → α) (ψ : κ → α) :
    minterms (Sum.elim φ ψ) = minterms φ ⊓ minterms ψ := by
  ext a
  simp only [parts_inf, mem_erase, mem_image, mem_product, mem_minterms_parts, Prod.exists,
    minterm_sumElim]
  refine and_congr_right fun ha ↦ ⟨?_, ?_⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨_, _, ⟨⟨ne_bot_of_le_ne_bot ha inf_le_left, _, rfl⟩,
      ne_bot_of_le_ne_bot ha inf_le_right, _, rfl⟩, rfl⟩
  · rintro ⟨-, -, ⟨⟨-, σ, rfl⟩, -, τ, rfl⟩, rfl⟩
    exact ⟨Sum.elim σ τ, by simp [Function.comp_def]⟩

open Function in
/-- The nonzero minterms of a pairwise disjoint family are its nonzero members and the complement
of their join, when that is nonzero. -/
theorem parts_minterms_of_pairwise_disjoint {φ : ι → α} (h : Pairwise (Disjoint on φ)) :
    (minterms φ).parts = (insert (univ.sup φ)ᶜ (univ.image φ)).erase ⊥ := by
  ext a
  simp only [mem_minterms_parts, mem_erase, mem_insert, mem_image, mem_univ, true_and]
  refine and_congr_right fun ha ↦ ⟨?_, ?_⟩
  · rintro ⟨σ, rfl⟩
    by_cases hσ : ∃ i, σ i = true
    · obtain ⟨i, hi⟩ := hσ
      have : σ = fun j ↦ decide (j = i) := funext fun j ↦ by
        by_cases hj : j = i
        · simp [hj, hi]
        · simpa [hj] using fun hσj ↦ ha (minterm_eq_bot_of_pairwise_disjoint h (Ne.symm hj) hi hσj)
      exact .inr ⟨i, by rw [this, minterm_single_of_pairwise_disjoint h]⟩
    · push Not at hσ
      exact .inl (by rw [show σ = fun _ ↦ false from funext fun j ↦ by simpa using hσ j,
        minterm_false])
  · rintro (rfl | ⟨i, rfl⟩)
    exacts [⟨_, minterm_false⟩, ⟨_, minterm_single_of_pairwise_disjoint h i⟩]

end Minterms

end Finpartition
