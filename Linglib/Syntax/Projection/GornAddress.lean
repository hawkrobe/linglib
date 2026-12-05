/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.SuccPred.Relation
public import Linglib.Core.Order.GornAddress
public import Linglib.Syntax.Projection.Basic

/-!
# Projection on Gorn addresses

On the positions of an ordered tree a head relation is given by the index of each position's head
daughter, `hd : GornAddress → Option ℕ`. The head relation, the levels of projection and the
maximal projection of a position are then decidable, and a set of segment positions splits the
head relation into projection and adjunction.

## Main definitions

* `PhraseStructure.headDaughterRel`: the head relation of a head-daughter index.
* `PhraseStructure.maximalProjectionAt`: the maximal projection of a position, computed by walking
  up while the position is its mother's head daughter.
* `PhraseStructure.projectionIndex`, `PhraseStructure.adjunctionIndex`: the head-daughter index
  away from the segment positions, and at them.

## Main results

* `PhraseStructure.isLeast_maximalProjectionAt`: `maximalProjectionAt` computes the maximal
  projection.
* `PhraseStructure.headDaughterRel_eq_sup`: the head relation is the join of projection and
  adjunction.

## References

* [gorn-1967]
* [barker-pullum-1990]
-/

@[expose] public section

namespace PhraseStructure

open scoped SetRel

/-! ### Head daughters at tree positions -/

section Positions


variable (hd : GornAddress → Option ℕ)

/-- `headDaughterRel hd m d` says that `d` is the daughter of `m` at the index `hd m`. -/
def headDaughterRel (m d : GornAddress) : Prop := ∃ i, hd m = some i ∧ d = m * .of i

instance : DecidableRel (headDaughterRel hd) := fun m d ↦
  match h : hd m with
  | none => isFalse (by rintro ⟨i, hi, -⟩; rw [h] at hi; cases hi)
  | some i => decidable_of_iff (d = m * .of i)
      ⟨fun hd' ↦ ⟨i, h, hd'⟩, fun ⟨j, hj, hd'⟩ ↦ by rw [h] at hj; cases hj; exact hd'⟩

theorem headDaughterRel_covBy {m d : GornAddress} (h : headDaughterRel hd m d) : m ⋖ d :=
  GornAddress.covBy_iff.2 ⟨h.choose, h.choose_spec.2⟩

theorem headDaughterRel_rightUnique : Relator.RightUnique (headDaughterRel hd) := by
  rintro m d d' ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
  rw [hi] at hj
  cases hj
  rfl

theorem isMinimalProjection_headDaughterRel_iff {p : GornAddress} :
    IsMinimalProjection (headDaughterRel hd) p ↔ hd p = none := by
  constructor
  · intro h
    cases hp : hd p with
    | none => rfl
    | some i => exact absurd ⟨i, hp, rfl⟩ (h (p * .of i))
  · rintro h d ⟨i, hi, -⟩
    rw [h] at hi
    cases hi

instance (p : GornAddress) : Decidable (IsMinimalProjection (headDaughterRel hd) p) :=
  decidable_of_iff _ (isMinimalProjection_headDaughterRel_iff hd).symm

theorem isMaximalProjection_headDaughterRel_iff {p : GornAddress} :
    IsMaximalProjection (headDaughterRel hd) p ↔ ¬ headDaughterRel hd p.parent p := by
  refine ⟨fun h ↦ h _, fun h m hm ↦ h ?_⟩
  obtain ⟨i, hi, rfl⟩ := hm
  rw [GornAddress.parent_mul_of]
  exact ⟨i, hi, rfl⟩

instance (p : GornAddress) : Decidable (IsMaximalProjection (headDaughterRel hd) p) :=
  decidable_of_iff _ (isMaximalProjection_headDaughterRel_iff hd).symm

theorem isProjectionOf_headDaughterRel_iff {h p : GornAddress} :
    IsProjectionOf (headDaughterRel hd) h p ↔
      p ≤ h ∧ ∀ q ∈ h.inits, p < q → headDaughterRel hd q.parent q := by
  have hH : ∀ m d, headDaughterRel hd m d → m ⋖ d := fun _ _ ↦ headDaughterRel_covBy hd
  refine ⟨fun hp ↦ ⟨hp.le hH, fun q hq hpq ↦ ?_⟩, fun ⟨hph, hall⟩ ↦ ?_⟩
  · obtain ⟨m, i, hi, rfl⟩ :=
      hp.exists_of_lt hH (hp.of_le_of_le hH hpq.le (GornAddress.mem_inits.1 hq)) hpq
    rw [GornAddress.parent_mul_of]
    exact ⟨i, hi, rfl⟩
  · exact Relation.reflTransGen_swap.1 <|
      reflTransGen_of_pred_of_ge (Function.swap (headDaughterRel hd))
        (fun q hq ↦ hall q (GornAddress.mem_inits.2 hq.2) hq.1) hph

instance (h p : GornAddress) : Decidable (IsProjectionOf (headDaughterRel hd) h p) :=
  decidable_of_iff _ (isProjectionOf_headDaughterRel_iff hd).symm

instance (h p : GornAddress) : Decidable (IsLexicalHeadOf (headDaughterRel hd) h p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The maximal projection of `h` is the lowest maximal projection dominating it. -/
def maximalProjectionAt (h : GornAddress) : GornAddress :=
  h.take (Nat.findGreatest (fun n ↦ IsMaximalProjection (headDaughterRel hd) (h.take n)) h.depth)

theorem maximalProjectionAt_le (h : GornAddress) : maximalProjectionAt hd h ≤ h :=
  GornAddress.take_le _ h

theorem isMaximalProjection_maximalProjectionAt (h : GornAddress) :
    IsMaximalProjection (headDaughterRel hd) (maximalProjectionAt hd h) :=
  Nat.findGreatest_spec (P := fun n ↦ IsMaximalProjection (headDaughterRel hd) (h.take n))
    (Nat.zero_le _) fun _ ⟨_, _, hi⟩ ↦ absurd (congrArg GornAddress.depth hi) (by simp)

/-- `maximalProjectionAt hd h` is the least projection of `h`. -/
theorem isLeast_maximalProjectionAt (h : GornAddress) :
    IsLeast {p | IsProjectionOf (headDaughterRel hd) h p} (maximalProjectionAt hd h) := by
  refine (isLeast_projections_iff fun _ _ ↦ headDaughterRel_covBy hd).2
    ⟨(isProjectionOf_headDaughterRel_iff hd).2 ⟨maximalProjectionAt_le hd h, ?_⟩,
      isMaximalProjection_maximalProjectionAt hd h⟩
  rintro q hq hlt
  have hqh := GornAddress.mem_inits.1 hq
  have hfg := Nat.findGreatest_is_greatest (k := q.depth)
    (by simpa [maximalProjectionAt, Nat.findGreatest_le] using GornAddress.depth_strictMono hlt)
    (GornAddress.depth_strictMono.monotone hqh)
  rw [GornAddress.take_depth_of_le hqh] at hfg
  by_contra hne
  exact hfg ((isMaximalProjection_headDaughterRel_iff hd).2 hne)

theorem isProjectionOf_maximalProjectionAt (h : GornAddress) :
    IsProjectionOf (headDaughterRel hd) h (maximalProjectionAt hd h) :=
  (isLeast_maximalProjectionAt hd h).1

/-! #### Projection and adjunction at positions -/

variable (seg : GornAddress → Prop) [DecidablePred seg]

/-- The head daughter of a position that is not a segment, a projection step. -/
def projectionIndex (p : GornAddress) : Option ℕ := if seg p then none else hd p

/-- The head daughter of a segment, its host. -/
def adjunctionIndex (p : GornAddress) : Option ℕ := if seg p then hd p else none

theorem headDaughterRel_eq_sup :
    headDaughterRel hd =
      headDaughterRel (projectionIndex hd seg) ⊔ headDaughterRel (adjunctionIndex hd seg) := by
  ext m d
  simp only [headDaughterRel, projectionIndex, adjunctionIndex, Pi.sup_apply]
  by_cases h : seg m <;> simp [h]

theorem not_projection_of_adjunction {m d : GornAddress}
    (h : headDaughterRel (adjunctionIndex hd seg) m d) :
    ¬ headDaughterRel (projectionIndex hd seg) m d := by
  obtain ⟨i, hi, -⟩ := h
  rintro ⟨j, hj, -⟩
  simp only [adjunctionIndex, projectionIndex] at hi hj
  split at hi <;> simp_all

theorem isMaximalCategory_iff_inits (x : GornAddress) :
    IsMaximalCategory (headDaughterRel (projectionIndex hd seg))
        (headDaughterRel (adjunctionIndex hd seg)) x ↔
      ∀ s ∈ x.inits,
        IsProjectionOf (headDaughterRel (adjunctionIndex hd seg)) x s →
          IsMaximalProjection (headDaughterRel (projectionIndex hd seg)) s := by
  rw [isMaximalCategory_iff_forall_above (fun _ _ ↦ headDaughterRel_covBy _)
    (fun _ _ ↦ headDaughterRel_covBy _) (headDaughterRel_rightUnique _)
    (fun _ _ ↦ not_projection_of_adjunction hd seg)]
  constructor
  · exact fun h s _ hs ↦ h s hs
  · exact fun h s hs ↦ h s
      (GornAddress.mem_inits.2 (IsProjectionOf.le (fun _ _ ↦ headDaughterRel_covBy _) hs)) hs

/-- A daughter other than the head of a mother that is no segment is a maximal category. -/
theorem isMaximalCategory_append_singleton {m : GornAddress} {i : ℕ} (hm : ¬ seg m)
    (hi : hd m ≠ some i) :
    IsMaximalCategory (headDaughterRel (projectionIndex hd seg))
      (headDaughterRel (adjunctionIndex hd seg)) (m * .of i) := by
  rw [isMaximalCategory_iff_forall_above (fun _ _ ↦ headDaughterRel_covBy _)
    (fun _ _ ↦ headDaughterRel_covBy _) (headDaughterRel_rightUnique _)
    (fun _ _ ↦ not_projection_of_adjunction hd seg)]
  intro s hs
  rcases Relation.ReflTransGen.cases_tail hs with rfl | ⟨c, -, j, hj, hc⟩
  · rintro c ⟨j, hj, hc⟩
    obtain ⟨rfl, rfl⟩ := GornAddress.mul_of_inj.1 hc
    exact hi (by simpa [projectionIndex, hm] using hj)
  · obtain ⟨rfl, rfl⟩ := GornAddress.mul_of_inj.1 hc
    simp [adjunctionIndex, hm] at hj

instance (x : GornAddress) : Decidable (IsMaximalCategory (headDaughterRel (projectionIndex hd seg))
    (headDaughterRel (adjunctionIndex hd seg)) x) :=
  decidable_of_iff _ (isMaximalCategory_iff_inits hd seg x).symm

instance (x : GornAddress) :
    Decidable (x ∈ maximalProjections (headDaughterRel (projectionIndex hd seg))
      (headDaughterRel (adjunctionIndex hd seg))) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem includes_iff_inits (x y : GornAddress) :
    Includes (headDaughterRel (adjunctionIndex hd seg)) x y ↔
      x ≤ y ∧ ∀ q ∈ y.inits,
        IsProjectionOf (headDaughterRel (adjunctionIndex hd seg)) q x →
          ∀ i, adjunctionIndex hd seg q = some i → q * .of i ≤ y := by
  rw [includes_iff_forall_le (fun _ _ ↦ headDaughterRel_covBy _) (headDaughterRel_rightUnique _)]
  exact and_congr_right fun _ ↦
    ⟨fun h q hqy hq i hi ↦ h q hq (GornAddress.mem_inits.1 hqy) _ ⟨i, hi, rfl⟩,
      fun h q hq hqy d ⟨i, hi, hd'⟩ ↦ hd' ▸ h q (GornAddress.mem_inits.2 hqy) hq i hi⟩

instance (x y : GornAddress) : Decidable (Includes (headDaughterRel (adjunctionIndex hd seg)) x y)
    :=
  decidable_of_iff _ (includes_iff_inits hd seg x y).symm

theorem excludes_iff_inits (x y : GornAddress) :
    Excludes (headDaughterRel (adjunctionIndex hd seg)) x y ↔
      ∀ s ∈ x.inits,
        IsProjectionOf (headDaughterRel (adjunctionIndex hd seg)) x s → ¬ s ≤ y := by
  rw [excludes_iff (fun _ _ ↦ headDaughterRel_covBy _) (headDaughterRel_rightUnique _)]
  exact ⟨fun h s _ hs ↦ h s hs, fun h s hs ↦ h s
    (GornAddress.mem_inits.2 (IsProjectionOf.le (fun _ _ ↦ headDaughterRel_covBy _) hs)) hs⟩

instance (x y : GornAddress) : Decidable (Excludes (headDaughterRel (adjunctionIndex hd seg)) x y)
    :=
  decidable_of_iff _ (excludes_iff_inits hd seg x y).symm

instance (x y : GornAddress) : Decidable (Contains (headDaughterRel (adjunctionIndex hd seg)) x y)
    :=
  decidable_of_iff _ not_excludes_iff_contains

end Positions

end PhraseStructure
