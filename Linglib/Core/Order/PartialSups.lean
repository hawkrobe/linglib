/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.PartialSups
public import Mathlib.Order.UpperLower.Closure

/-!
# Functions determined by their partial supremums

`[UPSTREAM]` The partial supremums `partialSups f i = ⨆ j ≤ i, f j` of a function `f` are the
least monotone function above `f`. A function into a linear order is monotone exactly when its
value at each point is determined by its partial supremum there: the supremum of finitely many
values is one of them, attained at a point where the partial supremum is the same. Over a
lattice that is not linear the converse fails, since the partial supremums can separate points
where `f` takes incomparable values. The partial supremums of a predicate hold on its upper
closure.

Upstream home: `Mathlib/Order/PartialSups.lean`, beside `exists_partialSups_eq`.
-/

@[expose] public section

variable {ι α : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]

/-- A function into a linear order is a function of its partial supremums exactly when it is
monotone. -/
theorem factorsThrough_partialSups_iff [LinearOrder α] {f : ι → α} :
    f.FactorsThrough (partialSups f) ↔ Monotone f := by
  refine ⟨fun h ↦ ?_, fun hf a b hab ↦ by rwa [hf.partialSups_eq] at hab⟩
  suffices ⇑(partialSups f) = f from this ▸ partialSups_monotone f
  funext i
  obtain ⟨j, hji, hj⟩ := exists_partialSups_eq f i
  exact hj.trans <| h <| (partialSups_monotone f hji).antisymm (hj.trans_le (le_partialSups f j))

theorem partialSups_Prop_iff_mem_upperClosure {p : ι → Prop} {i : ι} :
    partialSups p i ↔ i ∈ upperClosure {j | p j} := by
  simp [partialSups_eq_biSup, and_comm]
