/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.WordOrder.Projectivity
public import Linglib.Syntax.WordOrder
public import Mathlib.Data.Nat.Dist
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Set.Card
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# Dependency length

The length of a dependency is the distance in words between its head and its dependent. For a
digraph `G` on the positions of a sentence, the total dependency length `G.totalLength` is the sum
of `Nat.dist v w` over the arcs from `v` to `w`. A dependency is at least one word long, so the
total dependency length is at least the number of arcs, with equality exactly when every dependent
stands next to its head.

## Main definitions

* `Digraph.totalLength`: the sum of `Nat.dist` over the arcs.

## Main results

* `Digraph.totalLength_comap_symm`: transport along an isometry preserves total dependency length.
  In particular the mirror image of a digraph has the same length (`Digraph.totalLength_mirror`).
* `Digraph.card_arcs_le_totalLength` and `Digraph.totalLength_eq_card_arcs_iff`: the total
  dependency length is at least the number of arcs, with equality exactly when every dependent
  stands next to its head.
* `Digraph.totalLength_le_totalLength_comap`: a digraph in which every dependent stands next to
  its head is no longer than any reordering of its positions.
* `Digraph.card_arcs_lt_totalLength`: the bound is not attained when a head has two dependents on
  one side.

## References

* [futrell-levy-gibson-2020]
* [gildea-temperley-2007]
* [fedzechkina-chu-jaeger-2018]
-/

@[expose] public section


open Relation

variable {n : ℕ}

section Transport

variable (G : Digraph (Fin n)) [DecidableRel G.Adj]

/-- The total dependency length of a digraph on positions is the sum of `Nat.dist v w` over its arcs
from `v` to `w`. -/
def Digraph.totalLength : ℕ :=
  ∑ v : Fin n, ∑ w ∈ G.outNeighborFinset v, Nat.dist v w

/-! ### Transport -/

omit [DecidableRel G.Adj] in
theorem Digraph.mirror_comap_symm (σ : Equiv.Perm (Fin n)) :
    (G.comap σ.symm).mirror = G.comap (WordOrder.Arrangement.mirror σ).symm :=
  rfl

theorem Digraph.totalLength_comap_symm_eq_sum (σ : Equiv.Perm (Fin n)) :
    (G.comap σ.symm).totalLength = ∑ u, ∑ w ∈ G.outNeighborFinset u, Nat.dist (σ u) (σ w) := by
  unfold Digraph.totalLength
  simp only [Digraph.outNeighborFinset, Finset.sum_filter]
  refine Fintype.sum_equiv σ.symm _ _ fun u ↦ Fintype.sum_equiv σ.symm _ _ fun w ↦ ?_
  simp [Digraph.comap_adj]

theorem Digraph.totalLength_comap_symm (σ : Equiv.Perm (Fin n))
    (hσ : ∀ v w : Fin n, Nat.dist (σ v) (σ w) = Nat.dist v w) :
    (G.comap σ.symm).totalLength = G.totalLength := by
  rw [Digraph.totalLength_comap_symm_eq_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ hσ u w

theorem _root_.Fin.dist_rev_rev (v w : Fin n) :
    Nat.dist v.rev w.rev = Nat.dist v w := by
  have hv := v.isLt
  have hw := w.isLt
  simp only [Nat.dist, Fin.val_rev]
  omega

theorem Digraph.totalLength_mirror : G.mirror.totalLength = G.totalLength :=
  G.totalLength_comap_symm Fin.revPerm Fin.dist_rev_rev

@[simp] theorem Digraph.totalLength_comap_mirror_symm (σ : Equiv.Perm (Fin n)) :
    (G.comap (WordOrder.Arrangement.mirror σ).symm).totalLength =
      (G.comap σ.symm).totalLength := by
  rw [Digraph.totalLength_comap_symm_eq_sum, Digraph.totalLength_comap_symm_eq_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ Fin.dist_rev_rev _ _

end Transport

/-! ### The lower bound -/

section LowerBound

open Finset

@[simp] theorem Digraph.card_arcs_comap (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) : #(G.comap σ).arcs = #G.arcs :=
  card_equiv (σ.prodCongr σ) fun ⟨v, w⟩ ↦ by simp

@[simp] theorem Digraph.card_arcs_mirror (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    #G.mirror.arcs = #G.arcs :=
  G.card_arcs_comap Fin.revPerm

variable {G : Digraph (Fin n)} [DecidableRel G.Adj]

private theorem Digraph.one_le_dist_of_mem_outNeighborFinset (h : ∀ v, ¬ G.Adj v v) (v : Fin n) :
    ∀ w ∈ G.outNeighborFinset v, 1 ≤ Nat.dist v w := fun w hw ↦
  Nat.dist_pos_of_ne (Fin.val_ne_of_ne fun e ↦ h v (by simpa [← e] using hw))

/-- The total dependency length of a digraph without loops is at least the number of its arcs. -/
theorem Digraph.card_arcs_le_totalLength (h : ∀ v, ¬ G.Adj v v) : #G.arcs ≤ G.totalLength := by
  rw [G.card_arcs]
  exact sum_le_sum fun v _ ↦ card_eq_sum_ones (G.outNeighborFinset v) ▸
    sum_le_sum (Digraph.one_le_dist_of_mem_outNeighborFinset h v)

/-- The total dependency length equals the number of arcs exactly when every dependent stands next
to its head. -/
theorem Digraph.totalLength_eq_card_arcs_iff (h : ∀ v, ¬ G.Adj v v) :
    G.totalLength = #G.arcs ↔ ∀ ⦃v w⦄, G.Adj v w → Nat.dist v w = 1 := by
  rw [G.card_arcs, eq_comm, Digraph.totalLength]
  simp only [card_eq_sum_ones]
  rw [sum_eq_sum_iff_of_le fun v _ ↦ sum_le_sum (Digraph.one_le_dist_of_mem_outNeighborFinset h v)]
  refine forall_congr' fun v ↦ ?_
  rw [sum_eq_sum_iff_of_le (Digraph.one_le_dist_of_mem_outNeighborFinset h v)]
  simp [eq_comm]

theorem Digraph.totalLength_le_totalLength_comap (h : ∀ v, ¬ G.Adj v v)
    (h₁ : ∀ ⦃v w⦄, G.Adj v w → Nat.dist v w = 1) (σ : Equiv.Perm (Fin n)) :
    G.totalLength ≤ (G.comap σ).totalLength := by
  rw [(Digraph.totalLength_eq_card_arcs_iff h).2 h₁, ← G.card_arcs_comap σ]
  exact Digraph.card_arcs_le_totalLength fun v hv ↦ h _ hv

theorem Digraph.card_arcs_lt_totalLength (h : ∀ v, ¬ G.Adj v v) {d : HeadDirection}
    {v w₁ w₂ : Fin n} (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂) (hne : w₁ ≠ w₂)
    (o₁ : d.Orders v w₁) (o₂ : d.Orders v w₂) : #G.arcs < G.totalLength := by
  refine (Digraph.card_arcs_le_totalLength h).lt_of_ne fun e ↦ hne ?_
  have hd := (Digraph.totalLength_eq_card_arcs_iff h).1 e.symm
  have e₁ := hd h₁
  have e₂ := hd h₂
  cases d <;>
    simp only [HeadDirection.headInitial_orders, HeadDirection.headFinal_orders, Fin.lt_def,
      Nat.dist] at o₁ o₂ e₁ e₂ <;>
    exact Fin.ext (by omega)

end LowerBound

/-! ### Arc length and the dependent's phrase -/

theorem Digraph.ncard_reachSet_le_dist (G : Digraph (Fin n)) [DecidableRel G.Adj] {v w : Fin n}
    (hv : v ∉ G.reachSet w)
    (h : ∀ x ∈ G.reachSet w, x ∈ Set.uIcc v w) : (G.reachSet w).ncard ≤ Nat.dist v w := by
  have hsub : G.reachSet w ⊆ Set.uIcc v w \ {v} := Set.subset_sdiff_singleton h hv
  refine (Set.ncard_le_ncard hsub).trans (le_of_eq ?_)
  rw [Set.ncard_sdiff_singleton_of_mem Set.left_mem_uIcc, Set.ncard_uIcc, Fin.card_uIcc,
    Nat.add_sub_cancel]
  simp only [Nat.dist]
  omega
