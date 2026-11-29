module

public import Linglib.Pragmatics.BidirectionalOT.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.TransfiniteIteration
public import Mathlib.SetTheory.Ordinal.Family

/-!
# The stages of a harmony

The super-optimal pairs of a harmony are built cumulatively: each stage adds the most harmonic of
the pairs that share neither form nor meaning with a pair already added. This compares pairs that
do not compete, so it needs the harmony and not only the preferences it gives.

## Main definitions

* `BidirectionalOT.remaining`: the pairs sharing no component with a pair of a set.
* `BidirectionalOT.stage`: the stages, indexed by any well-order.

## Main results

* `BidirectionalOT.iUnion_stage`: the stages exhaust the super-optimal pairs.
* `BidirectionalOT.stage_eq_superoptimalSet_of_encard_le`: a generator with at most `n` harmonies
  is exhausted at stage `n`.

## References

* [jaeger-2002]
-/

@[expose] public section

namespace BidirectionalOT

open Function OrderDual Relation
open OrderHom hiding id

universe u v

variable {X : Type*} {F : Type u} {M : Type v} {α : Type*}

open Preferences

/-! ### Stages

The cumulative construction of the super-optimal pairs, the `transfiniteIterate` of a step adding
the most harmonic of the remaining pairs. The step is not monotone, so `OrdinalApprox` does not
apply to it. -/

section Stages

section Defs

variable (pairs : Set (F × M))

/-- The pairs of `pairs` sharing no component with a pair of `X`. -/
def remaining (X : Set (F × M)) : Set (F × M) := {p ∈ pairs | ∀ q ∈ X, ¬ Competes q p}

theorem remaining_antitone : Antitone (remaining pairs) :=
  fun _ _ hXY _ hp ↦ ⟨hp.1, fun q hq ↦ hp.2 q (hXY hq)⟩

variable {pairs} in
theorem notMem_of_mem_remaining {X : Set (F × M)} {p : F × M} (hp : p ∈ remaining pairs X) :
    p ∉ X := fun hpX ↦ hp.2 p hpX (.inl rfl)

variable [LE α] (f : F × M → α)

/-- One stage: add the most harmonic of the remaining pairs. -/
def stageStep (X : Set (F × M)) : Set (F × M) :=
  X ∪ {p | MinimalFor (· ∈ remaining pairs X) f p}

variable {J : Type*} [LinearOrder J] [WellFoundedLT J]

/-- The stages of the construction, indexed by any well-order: empty at the bottom (`stage_bot`),
one step further at a successor (`stage_succ`), the union of the earlier stages at a limit
(`stage_of_isSuccLimit`). -/
noncomputable def stage (j : J) : Set (F × M) := supTransfiniteIterate (stageStep pairs f) j ∅

@[simp] theorem stage_bot [OrderBot J] : stage pairs f (⊥ : J) = ∅ :=
  supTransfiniteIterate_bot _ _

theorem stage_succ [SuccOrder J] [NoMaxOrder J] (j : J) :
    stage pairs f (Order.succ j) = stageStep pairs f (stage pairs f j) :=
  supTransfiniteIterate_succ _ _ j

theorem stage_mono [OrderBot J] : Monotone (stage pairs f : J → _) :=
  supTransfiniteIterate_monotone _ fun _ ↦ Set.subset_union_left

theorem stage_of_isSuccLimit {a : J} (ha : Order.IsSuccLimit a) :
    stage pairs f a = ⋃ b < a, stage pairs f b := by
  rw [stage, supTransfiniteIterate_limit _ _ ha]
  ext x
  simp [stage]

end Defs

variable [LinearOrder α] {pairs : Set (F × M)} {f : F × M → α}

/-- The two invariants of the stages against the super-optimal pairs, preserved by one stage. -/
private theorem stageStep_invariant (hf : (f '' pairs).IsWF) {X : Set (F × M)}
    (hX : X ⊆ superoptimalSet pairs (ofHarmony f))
    (hr : superoptimalSet pairs (ofHarmony f) \ X ⊆ remaining pairs X) :
    stageStep pairs f X ⊆ superoptimalSet pairs (ofHarmony f) ∧
      superoptimalSet pairs (ofHarmony f) \ stageStep pairs f X ⊆
        remaining pairs (stageStep pairs f X) := by
  have hmin : ∀ p, MinimalFor (· ∈ remaining pairs X) f p →
      p ∈ superoptimalSet pairs (ofHarmony f) :=
    fun p hp ↦ (mem_superoptimalSet_ofHarmony hf).2 ⟨hp.1.1, fun ⟨e, he, hadj, hlt⟩ ↦ by
      by_cases heX : e ∈ X
      · exact hp.1.2 e heX hadj
      · exact hp.not_prop_of_lt hlt (hr ⟨he, heX⟩)⟩
  refine ⟨Set.union_subset hX hmin, fun p ⟨hpO, hpS⟩ ↦ ?_⟩
  have hp0 : p ∈ remaining pairs X := hr ⟨hpO, fun hpX ↦ hpS (.inl hpX)⟩
  refine ⟨hp0.1, fun q hq ↦ ?_⟩
  obtain hq | hq := hq
  · exact hp0.2 q hq
  · intro hadj
    have hqO := hmin q hq
    have h1 : ¬ f q < f p := fun hlt ↦
      ((mem_superoptimalSet_ofHarmony hf).1 hpO).2 ⟨q, hqO, hadj, hlt⟩
    have h2 : ¬ f p < f q := fun hlt ↦ ((mem_superoptimalSet_ofHarmony hf).1 hqO).2
      ⟨p, hpO, hadj.imp Eq.symm Eq.symm, hlt⟩
    have heq : f p = f q := (not_lt.1 h1).antisymm (not_lt.1 h2)
    exact hpS (.inr (minimalFor_iff_forall_lt.2 ⟨hp0, fun j hj ↦ hq.not_prop_of_lt (heq ▸ hj)⟩))

section Index

variable {J : Type*} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] [NoMaxOrder J]

private theorem stage_invariant (hf : (f '' pairs).IsWF) (a : J) :
    stage pairs f a ⊆ superoptimalSet pairs (ofHarmony f) ∧
      superoptimalSet pairs (ofHarmony f) \ stage pairs f a ⊆
        remaining pairs (stage pairs f a) := by
  induction a using SuccOrder.limitRecOn with
  | isMin a ha =>
    rw [ha.eq_bot, stage_bot]
    exact ⟨Set.empty_subset _,
      fun p hp ↦ ⟨superoptimalSet_subset pairs (ofHarmony f) hp.1, by simp⟩⟩
  | succ a _ ih =>
    rw [stage_succ]
    exact stageStep_invariant hf ih.1 ih.2
  | isSuccLimit a ha ih =>
    rw [stage_of_isSuccLimit pairs f ha]
    refine ⟨Set.iUnion₂_subset fun b hb ↦ (ih b hb).1, fun p ⟨hpO, hpS⟩ ↦
      ⟨superoptimalSet_subset pairs (ofHarmony f) hpO, fun q hq ↦ ?_⟩⟩
    obtain ⟨b, hb, hq⟩ := Set.mem_iUnion₂.1 hq
    exact ((ih b hb).2 ⟨hpO, fun hp ↦ hpS (Set.mem_iUnion₂.2 ⟨b, hb, hp⟩)⟩).2 q hq

/-- Every stage consists of super-optimal pairs. -/
theorem stage_subset_superoptimalSet (hf : (f '' pairs).IsWF) (a : J) :
    stage pairs f a ⊆ superoptimalSet pairs (ofHarmony f) :=
  (stage_invariant hf a).1

/-- A super-optimal pair outside a stage shares no component with it. -/
theorem superoptimalSet_diff_stage_subset_remaining (hf : (f '' pairs).IsWF) (a : J) :
    superoptimalSet pairs (ofHarmony f) \ stage pairs f a ⊆ remaining pairs (stage pairs f a) :=
  (stage_invariant hf a).2

/-- A stage leaving no pair remaining is the set of super-optimal pairs. -/
theorem stage_eq_of_remaining_eq_empty (hf : (f '' pairs).IsWF) {a : J}
    (ha : remaining pairs (stage pairs f a) = ∅) :
    stage pairs f a = superoptimalSet pairs (ofHarmony f) :=
  (stage_subset_superoptimalSet hf a).antisymm fun p hp ↦ by_contra fun hpS ↦
    Set.notMem_empty p (ha ▸ superoptimalSet_diff_stage_subset_remaining hf a ⟨hp, hpS⟩)

end Index

/-- Some stage leaves no pair remaining: otherwise the stages would be strictly increasing, an
injection of the ordinals into a set. -/
theorem exists_remaining_stage_eq_empty (hf : (f '' pairs).IsWF) :
    ∃ a : Ordinal.{max u v}, remaining pairs (stage pairs f a) = ∅ := by
  by_contra! hne
  refine not_injective_of_ordinal.{max u v} (stage pairs f : Ordinal.{max u v} → Set (F × M))
    (.of_lt_imp_ne fun a b hab heq ↦ ?_)
  obtain ⟨p, hp⟩ := Set.IsPWO.exists_minimalFor f _
    (hf.mono (Set.image_mono (Set.sep_subset _ _))).isPWO (hne a)
  refine notMem_of_mem_remaining hp.prop (heq ▸ stage_mono pairs f (Order.succ_le_of_lt hab) ?_)
  rw [stage_succ]
  exact .inr hp

/-- The stages exhaust the super-optimal pairs. -/
theorem iUnion_stage (hf : (f '' pairs).IsWF) :
    ⋃ a : Ordinal.{max u v}, stage pairs f a = superoptimalSet pairs (ofHarmony f) := by
  obtain ⟨a, ha⟩ := exists_remaining_stage_eq_empty hf
  exact (Set.iUnion_subset fun b ↦ stage_subset_superoptimalSet hf b).antisymm
    ((stage_eq_of_remaining_eq_empty hf ha).symm.subset.trans (Set.subset_iUnion _ a))

/-- A pair remaining after stage `n` has at least `n` harmonies below its own. -/
private theorem le_ncard_lt (hV : (f '' pairs).Finite) (n : ℕ) {p : F × M}
    (hp : p ∈ remaining pairs (stage pairs f n)) :
    n ≤ {v ∈ f '' pairs | v < f p}.ncard := by
  induction n generalizing p with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [← Order.succ_eq_add_one, stage_succ] at hp
    have hp0 := remaining_antitone pairs Set.subset_union_left hp
    obtain ⟨q, hq, hqp⟩ : ∃ q ∈ remaining pairs (stage pairs f n), f q < f p := by
      by_contra! hmin
      exact notMem_of_mem_remaining hp (.inr (minimalFor_iff_forall_lt.2
        ⟨hp0, fun j hj hmem ↦ absurd hj (not_lt.2 (hmin j hmem))⟩))
    calc n + 1 ≤ {v ∈ f '' pairs | v < f q}.ncard + 1 := Nat.succ_le_succ (ih hq)
      _ = (insert (f q) {v ∈ f '' pairs | v < f q}).ncard :=
        (Set.ncard_insert_of_notMem (s := {v ∈ f '' pairs | v < f q}) (fun h ↦ lt_irrefl _ h.2)
          (hV.subset (Set.sep_subset _ _))).symm
      _ ≤ {v ∈ f '' pairs | v < f p}.ncard := Set.ncard_le_ncard
        (Set.insert_subset ⟨⟨q, hq.1, rfl⟩, hqp⟩ fun _ hv ↦ ⟨hv.1, hv.2.trans hqp⟩)
        (hV.subset (Set.sep_subset _ _))

/-- When the generator has at most `n` harmonies, stage `n` is the set of super-optimal pairs. -/
theorem stage_eq_superoptimalSet_of_encard_le {n : ℕ} (hn : (f '' pairs).encard ≤ n) :
    stage pairs f n = superoptimalSet pairs (ofHarmony f) := by
  obtain ⟨hV, hn⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hn
  refine stage_eq_of_remaining_eq_empty hV.isWF (Set.eq_empty_of_forall_notMem fun p hp ↦ ?_)
  have hlt : {v ∈ f '' pairs | v < f p}.ncard < (f '' pairs).ncard := Set.ncard_lt_ncard
    ⟨Set.sep_subset _ _, fun h ↦ lt_irrefl _ (h ⟨p, hp.1, rfl⟩).2⟩ hV
  have := le_ncard_lt hV n hp
  omega

end Stages

end BidirectionalOT
