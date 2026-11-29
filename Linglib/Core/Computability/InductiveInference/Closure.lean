/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.InductiveInference.Basic
public import Mathlib.Order.Closure
public import Mathlib.Order.OrderIsoNat

/-!
# Closure learners

A closure operator on sets of strings gives a learner, which conjectures the closure of the strings
seen so far. It identifies the closure of every finite set, and its conjecture depends only on the
set of strings seen, contains them, changes only on a string it excludes, and only grows. The
closed sets as a whole are identifiable, by any learner, exactly when each of them is the closure
of a finite set. That holds when the closed sets have no infinite ascending chain, and the two
conditions agree when the closure of a set is the union of the closures of its finite subsets.

## Main definitions

* `InductiveInference.IsSetDriven`, `InductiveInference.IsConsistent`,
  `InductiveInference.IsConservative`, `InductiveInference.IsStronglyMonotone`: properties of
  learners.
* `InductiveInference.closureLearner`: the learner conjecturing the closure of the data.

## Main results

* `InductiveInference.identifies_closureLearner`: the closure learner identifies the closure of
  every finite set.
* `InductiveInference.identifiable_setOf_isClosed_iff`: the closed sets are identifiable exactly
  when each is the closure of a finite set.
* `InductiveInference.identifiable_setOf_isClosed_iff_wellFoundedGT`: when closures are unions of
  closures of finite subsets, the closed sets are identifiable exactly when they have no infinite
  ascending chain.
* `InductiveInference.Identifies.apply_eq`: a set-driven conservative learner that identifies a
  language conjectures it as soon as its conjecture contains it.

## References

* [gold-1967]
* [angluin-1980]
-/

@[expose] public section

open Filter Set

namespace InductiveInference

variable {α : Type*}

/-! ### Properties of learners -/

section Properties

variable (φ : Learner α)

/-- A learner is **set-driven** when its conjecture depends only on the content of the data. -/
def IsSetDriven : Prop := ∀ σ τ, content σ = content τ → φ σ = φ τ

/-- A learner is **consistent** when its conjecture always contains the data. -/
def IsConsistent : Prop := ∀ σ, content σ ⊆ φ σ

/-- A learner is **conservative** when it changes its conjecture only on a string the conjecture
excludes. -/
def IsConservative : Prop := ∀ σ x, φ σ ≠ φ (σ ++ [some x]) → x ∉ φ σ

/-- A learner is **strongly monotone** when its conjectures only grow. -/
def IsStronglyMonotone : Prop := ∀ σ x, φ σ ⊆ φ (σ ++ [some x])

end Properties

section

variable {φ : Learner α}

/-- A set-driven conservative learner keeps its conjecture on data the conjecture contains. -/
theorem IsSetDriven.apply_append (hsd : IsSetDriven φ) (hcv : IsConservative φ)
    (σ : List (Option α)) : ∀ τ, content τ ⊆ φ σ → φ (σ ++ τ) = φ σ := fun τ ↦ by
  induction τ using List.reverseRecOn with
  | nil => simp
  | append_singleton τ a ih =>
    intro hτ
    rw [content_append] at hτ
    have hσ := ih (subset_union_left.trans hτ)
    rw [← List.append_assoc]
    rcases a with _ | x
    · rw [← hσ]; exact hsd _ _ (by simp)
    · by_contra hne
      exact hcv (σ ++ τ) x (fun e ↦ hne (e.symm.trans hσ)) (hσ ▸ hτ (Or.inr (by simp)))

/-- A set-driven conservative learner that identifies `L` already conjectures `L` on any data
from `L` on which its conjecture contains `L`. -/
theorem Identifies.apply_eq [Countable α] {L : Set α} (hL : Identifies φ L)
    (hsd : IsSetDriven φ) (hcv : IsConservative φ) {σ : List (Option α)} (h₁ : content σ ⊆ L)
    (h₂ : L ⊆ φ σ) : φ σ = L := by
  obtain ⟨t, ht⟩ := Text.exists_content_eq L
  have htext : Text.content (σ ++ₛ t) = L := by
    rw [Text.content_appendStream, ht, union_eq_right.mpr h₁]
  obtain ⟨n, hn, hge⟩ := ((hL _ htext).and (eventually_ge_atTop σ.length)).exists
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
  rwa [Text.take_appendStream,
    hsd.apply_append hcv _ _ ((ht ▸ t.content_take_subset m).trans h₂)] at hn

end

/-! ### Closure learners -/

section Closure

variable (c : ClosureOperator (Set α))

/-- The learner that conjectures the closure of the strings seen so far. -/
def closureLearner : Learner α := fun σ ↦ c (content σ)

@[simp] theorem closureLearner_apply (σ : List (Option α)) :
    closureLearner c σ = c (content σ) := rfl

/-- The closure learner identifies the closure of every finite set. -/
theorem identifies_closureLearner {T : Set α} (hT : T.Finite) :
    Identifies (closureLearner c) (c T) := fun t ht ↦ by
  filter_upwards [Text.eventually_subset_content_take hT (ht ▸ c.le_closure T)] with n hn
  exact le_antisymm (c.closure_min (ht ▸ t.content_take_subset n) (c.isClosed_closure T))
    (c.monotone hn)

/-- The finitely generated closed sets of a closure operator are identifiable. -/
theorem identifiable_range_closure : Identifiable (range fun D : Finset α ↦ c ↑D) :=
  ⟨closureLearner c, by rintro _ ⟨D, rfl⟩; exact identifies_closureLearner c D.finite_toSet⟩

theorem isSetDriven_closureLearner : IsSetDriven (closureLearner c) :=
  fun _ _ h ↦ congrArg c h

theorem isConsistent_closureLearner : IsConsistent (closureLearner c) :=
  fun _ ↦ c.le_closure _

theorem isConservative_closureLearner : IsConservative (closureLearner c) := fun σ x hne hx ↦
  hne <| le_antisymm (c.monotone (by simp)) <| c.closure_min
    (by simpa [insert_subset_iff] using ⟨hx, c.le_closure (content σ)⟩) (c.isClosed_closure _)

theorem isStronglyMonotone_closureLearner : IsStronglyMonotone (closureLearner c) :=
  fun _ _ ↦ c.monotone (by simp)

/-- The closed sets of a closure operator are identifiable exactly when each is the closure of a
finite set. -/
theorem identifiable_setOf_isClosed_iff [Countable α] :
    Identifiable {L | c.IsClosed L} ↔ ∀ L, c.IsClosed L → ∃ D : Finset α, c ↑D = L := by
  refine ⟨fun h L hL ↦ ?_, fun h ↦ (identifiable_range_closure c).mono fun L hL ↦ h L hL⟩
  obtain ⟨T, hT, hTL, hno⟩ := (identifiable_iff.mp h).2 L hL
  refine ⟨hT.toFinset, ?_⟩
  rw [hT.coe_toFinset]
  exact (c.closure_min hTL hL).eq_of_not_ssubset (hno _ (c.isClosed_closure T) (c.le_closure T))

/-- When the closed sets have no infinite ascending chain, each is the closure of a finite set. -/
theorem exists_finset_closure_eq [WellFoundedGT c.Closeds] {L : Set α} (hL : c.IsClosed L) :
    ∃ D : Finset α, c ↑D = L := by
  classical
  obtain ⟨K, ⟨D, hDL, hDK⟩, hmax⟩ := wellFounded_gt.has_min
    {K : c.Closeds | ∃ D : Finset α, ↑D ⊆ L ∧ c ↑D = K.1}
    ⟨c.toCloseds ↑(∅ : Finset α), ∅, by simp, rfl⟩
  refine ⟨D, (c.closure_min hDL hL).antisymm fun x hx ↦ ?_⟩
  by_contra hxD
  have hins : ↑(insert x D) ⊆ L := by rw [Finset.coe_insert]; exact insert_subset hx hDL
  have hlt : c ↑D < c ↑(insert x D) := (c.monotone (by simp)).lt_of_not_ge fun h ↦
    hxD (h (c.le_closure _ (by simp)))
  exact hmax (c.toCloseds ↑(insert x D)) ⟨_, hins, rfl⟩ (Subtype.coe_lt_coe.mp (hDK ▸ hlt))

/-- The closed sets of a closure operator with no infinite ascending chain of closed sets are
identifiable. -/
theorem identifiable_setOf_isClosed_of_wellFoundedGT [WellFoundedGT c.Closeds] :
    Identifiable {L | c.IsClosed L} :=
  (identifiable_range_closure c).mono fun _ hL ↦ exists_finset_closure_eq c hL

/-- When the closure of a set is the union of the closures of its finite subsets, the closed sets
are identifiable exactly when they have no infinite ascending chain. -/
theorem identifiable_setOf_isClosed_iff_wellFoundedGT [Countable α]
    (hc : ∀ S x, x ∈ c S → ∃ D : Finset α, ↑D ⊆ S ∧ x ∈ c ↑D) :
    Identifiable {L | c.IsClosed L} ↔ WellFoundedGT c.Closeds := by
  refine ⟨fun h ↦ wellFoundedGT_iff_monotone_chain_condition.mpr fun a ↦ ?_,
    fun _ ↦ identifiable_setOf_isClosed_of_wellFoundedGT c⟩
  have key (D : Finset α) (hD : ↑D ⊆ ⋃ n, (a n).1) : ∃ n, ↑D ⊆ (a n).1 := by
    have hev : ∀ᶠ n in atTop, ∀ y ∈ (↑D : Set α), y ∈ (a n).1 :=
      (eventually_all_finite D.finite_toSet).mpr fun y hy ↦ by
        obtain ⟨m, hm⟩ := mem_iUnion.mp (hD hy)
        filter_upwards [eventually_ge_atTop m] with n hn
        exact (show (a m).1 ⊆ (a n).1 from a.monotone hn) hm
    exact hev.exists
  have hU : c.IsClosed (⋃ n, (a n).1) := c.isClosed_iff_closure_le.mpr fun x hx ↦ by
    obtain ⟨D, hD, hxD⟩ := hc _ x hx
    obtain ⟨n, hn⟩ := key D hD
    exact mem_iUnion.mpr ⟨n, c.closure_min hn (a n).2 hxD⟩
  obtain ⟨D, hD⟩ := (identifiable_setOf_isClosed_iff c).mp h _ hU
  obtain ⟨n, hn⟩ := key D (hD ▸ c.le_closure _)
  refine ⟨n, fun m hnm ↦ le_antisymm (a.monotone hnm) ?_⟩
  show (a m).1 ⊆ (a n).1
  exact fun x hx ↦ c.closure_min hn (a n).2 (hD ▸ mem_iUnion.mpr ⟨m, hx⟩)

end Closure

end InductiveInference
