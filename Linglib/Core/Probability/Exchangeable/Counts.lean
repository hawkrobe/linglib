/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Group.Action
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Logic.Equiv.Fintype

/-!
# Count vectors and exchangeable laws of finite sequences

The count vector of a finite sequence records how often each value occurs in it. Two sequences
have the same count vector if and only if one is a rearrangement of the other, so on a countable
space the law of a finite sequence is invariant under permutations of the positions if and only
if the mass of a sequence depends only on its count vector.

## Main definitions

* `ProbabilityTheory.countVec`: how often each value occurs in a sequence.

## Main results

* `Function.exists_perm_comp_eq_iff`: two functions on a finite type differ by a permutation of
  the domain if and only if their fibres have the same cardinalities.
* `ProbabilityTheory.countVec_eq_countVec_iff`: sequences with the same count vector are
  rearrangements of each other.
* `ProbabilityTheory.card_filter_countVec_eq_multinomial`: the sequences with a given count vector
  number the multinomial coefficient of the counts.
* `ProbabilityTheory.smulInvariantMeasure_perm_iff_countVec`: a law on finite sequences is
  invariant under permutations if and only if its point masses depend only on the count vector.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat

/-- Two functions on a finite type differ by a permutation of the domain if and only if their
fibres have the same cardinalities. -/
theorem Function.exists_perm_comp_eq_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    {f g : ι → α} : (∃ σ : Equiv.Perm ι, f ∘ σ = g) ↔ ∀ c, #{i | f i = c} = #{i | g i = c} := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨σ, rfl⟩ c
    exact (card_bij (fun i _ ↦ σ i) (by simp) (fun _ _ _ _ h ↦ σ.injective h)
      fun j hj ↦ ⟨σ.symm j, by simpa using hj, by simp⟩).symm
  · have e (c : α) : {i // g i = c} ≃ {i // f i = c} :=
      Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using (h c).symm)
    exact ⟨(Equiv.sigmaFiberEquiv g).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)),
      funext fun i ↦ (e (g i) ⟨i, rfl⟩).2⟩

namespace ProbabilityTheory

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- The count vector of a sequence records how often each colour occurs in it. -/
def countVec (s : Fin n → α) (c : α) : ℕ :=
  #{i | s i = c}

@[simp]
theorem countVec_zero (s : Fin 0 → α) : countVec s = 0 := by
  funext c; simp [countVec]

theorem countVec_cons (c : α) (s : Fin n → α) :
    countVec (Fin.cons c s : Fin (n + 1) → α) = countVec s + Pi.single c 1 := by
  funext d
  simp only [countVec, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.add_apply]
  obtain rfl | hd := eq_or_ne d c
  · simp [add_comm]
  · simp [hd, Ne.symm hd]

theorem countVec_snoc (c : α) (s : Fin n → α) :
    countVec (Fin.snoc s c : Fin (n + 1) → α) = countVec s + Pi.single c 1 := by
  funext d
  simp only [countVec, card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Pi.add_apply]
  obtain rfl | hd := eq_or_ne d c
  · simp
  · simp [hd, Ne.symm hd]

/-- Sequences have the same count vector exactly when one is a rearrangement of the other. -/
theorem countVec_eq_countVec_iff {s t : Fin n → α} :
    countVec s = countVec t ↔ ∃ σ : Equiv.Perm (Fin n), s ∘ σ = t :=
  funext_iff.trans Function.exists_perm_comp_eq_iff.symm

theorem countVec_comp_perm (s : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    countVec (s ∘ σ) = countVec s :=
  (countVec_eq_countVec_iff.2 ⟨σ, rfl⟩).symm

theorem sum_countVec [Fintype α] (s : Fin n → α) : ∑ c, countVec s c = n := by
  simp only [countVec]
  rw [← card_eq_sum_card_fiberwise (f := s) (t := univ) fun _ _ ↦ mem_univ _, card_univ,
    Fintype.card_fin]

/-- The sequences with the count vector of `s` number `n !` over the product of the factorials of
the counts. -/
theorem card_filter_countVec_mul_prod_factorial [Fintype α] (s : Fin n → α) :
    #{t : Fin n → α | countVec t = countVec s} * ∏ c, (countVec s c)! = n ! := by
  have key (t : Fin n → α) (ht : t ∈ ({t | countVec t = countVec s} : Finset (Fin n → α))) :
      #{σ : Equiv.Perm (Fin n) | s ∘ σ = t} = ∏ c, (countVec s c)! := by
    obtain ⟨τ, rfl⟩ := countVec_eq_countVec_iff.1 (mem_filter.1 ht).2.symm
    calc #{σ : Equiv.Perm (Fin n) | s ∘ σ = s ∘ τ}
        = #{σ : Equiv.Perm (Fin n) | s ∘ σ = s} :=
          card_bij (fun σ _ ↦ σ * τ⁻¹)
            (fun σ hσ ↦ by
              simp only [mem_filter, mem_univ, true_and] at hσ ⊢
              rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hσ, Function.comp_assoc,
                ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, Function.comp_id])
            (fun _ _ _ _ h ↦ mul_right_cancel h)
            (fun σ hσ ↦ ⟨σ * τ, by
              simp only [mem_filter, mem_univ, true_and] at hσ ⊢
              rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hσ], by simp⟩)
      _ = ∏ c, (countVec s c)! := by
          rw [← Fintype.card_subtype, DomMulAct.stabilizer_card s]
          simp [countVec, Fintype.card_subtype]
  have hn : n ! = #(univ : Finset (Equiv.Perm (Fin n))) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hn, card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) ↦ s ∘ σ)
      (t := ({t | countVec t = countVec s} : Finset (Fin n → α)))
      (fun σ _ ↦ by simpa using countVec_comp_perm s σ),
    sum_congr rfl key, sum_const, smul_eq_mul]

/-- The sequences with a given count vector number the multinomial coefficient of the counts. -/
theorem card_filter_countVec_eq_multinomial [Fintype α] (s : Fin n → α) :
    #{t : Fin n → α | countVec t = countVec s} = Nat.multinomial univ (countVec s) := by
  have h := card_filter_countVec_mul_prod_factorial s
  have h' := Nat.multinomial_spec univ (countVec s)
  rw [sum_countVec, ← h, mul_comm] at h'
  exact (Nat.eq_of_mul_eq_mul_right (prod_pos fun c _ ↦ Nat.factorial_pos _) h').symm

/-- On a countable space, a law on finite sequences is invariant under permutations of the
positions exactly when the mass of a sequence depends only on its count vector. -/
theorem smulInvariantMeasure_perm_iff_countVec [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (Fin n → α)} :
    SMulInvariantMeasure (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → α) μ ↔
      ∀ s t, countVec s = countVec t → μ {s} = μ {t} := by
  refine ⟨fun _ s t h ↦ ?_, fun h ↦ smulInvariantMeasure_of_measure_singleton fun c s ↦
    h _ _ (countVec_comp_perm s (DomMulAct.mk.symm c))⟩
  obtain ⟨σ, rfl⟩ := countVec_eq_countVec_iff.1 h
  rw [← measure_smul (μ := μ) (DomMulAct.mk σ) {s}, Set.smul_set_singleton]
  rfl

end ProbabilityTheory
