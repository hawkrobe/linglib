/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.OrdConnected
public import Linglib.Phonology.Autosegmental.Basic

/-!
# The association hull

`AR.hull m` replaces the set of positions that each node of the melody tier `m` is associated
with, on every other tier, by its order-connected hull: in `X.hull m` a melody node is associated
with a position iff that position lies between two positions it is associated with in `X`. The
hull is a closure operator on representations ordered by inclusion of lines, its closed elements
are the representations in which every melody node is associated with an interval of each tier,
and it preserves the No-Crossing Constraint, since the positions of an earlier melody node all
precede those of a later one. Applied after OCP
fusion, the hull of the fused H is the plateau of Hyman and Katamba's plateauing rule
(`Phonology/Tone/Plateauing`).

## Main definitions

* `AR.hull`: the hull of a representation at a melody tier.
* `AR.hullClosure`: the hull as a closure operator.

## Main results

* `AR.ofPred_link_hull`: the positions of a melody node in the hull are the order-connected hull
  of its positions.
* `AR.hull_eq_self_iff`: the hull fixes the representations whose melody nodes are associated
  with intervals.
* `AR.NoCrossing.hull`: the hull preserves the No-Crossing Constraint.

## References

* [hyman-katamba-2010]
-/

@[expose] public section

namespace Autosegmental

namespace AR

variable {ι : Type*} [DecidableEq ι] {τ : ι → Type*} (m : ι) (X : AR τ)

/-- The hull closes each tier-`m` node's association set to its interval hull on each
other tier. -/
def hull : AR τ :=
  fromRel X.word fun i j p q ↦
    (i = m ∧ ∃ q₁ < (X.word j).length, ∃ q₂ < (X.word j).length,
      X.Link i j p q₁ ∧ X.Link i j p q₂ ∧ q₁ ≤ q ∧ q ≤ q₂) ∨ (i ≠ m ∧ j ≠ m ∧ X.Link i j p q)

@[simp] theorem word_hull : (X.hull m).word = X.word := rfl

variable {m X}

/-- In the hull, melody node `p` links to `q` iff `q` lies between two of `p`'s links. -/
theorem link_hull_left {j : ι} {p q : ℕ} :
    (X.hull m).Link m j p q ↔
      ∃ q₁ q₂, X.Link m j p q₁ ∧ X.Link m j p q₂ ∧ q₁ ≤ q ∧ q ≤ q₂ := by
  rw [hull, link_fromRel]
  constructor
  · rintro ⟨hj, -, -, (⟨-, q₁, -, q₂, -, hfl⟩ | ⟨hne, -, -⟩) | (⟨rfl, -⟩ | ⟨-, hne, -⟩)⟩
    · exact ⟨q₁, q₂, hfl⟩
    · exact absurd rfl hne
    · exact absurd rfl hj
    · exact absurd rfl hne
  · rintro ⟨q₁, q₂, h₁, h₂, hle₁, hle₂⟩
    exact ⟨h₁.ne, h₁.lt_left, hle₂.trans_lt h₂.lt_right,
      .inl (.inl ⟨rfl, q₁, h₁.lt_right, q₂, h₂.lt_right, h₁, h₂, hle₁, hle₂⟩)⟩

theorem link_hull_of_ne {i j : ι} (hi : i ≠ m) (hj : j ≠ m) {p q : ℕ} :
    (X.hull m).Link i j p q ↔ X.Link i j p q := by
  rw [hull, link_fromRel]
  constructor
  · rintro ⟨-, -, -, (⟨rfl, -⟩ | ⟨-, -, hl⟩) | (⟨rfl, -⟩ | ⟨-, -, hl⟩)⟩
    · exact absurd rfl hi
    · exact hl
    · exact absurd rfl hj
    · exact hl.symm
  · intro hl
    exact ⟨hl.ne, hl.lt_left, hl.lt_right, .inl (.inr ⟨hi, hj, hl⟩)⟩

variable (m X) in
/-- The positions of a melody node in the hull are the order-connected hull of its positions. -/
theorem ofPred_link_hull (j : ι) (p : ℕ) :
    {q | (X.hull m).Link m j p q} = Set.ordConnectedHull {q | X.Link m j p q} := by
  ext q
  rw [Set.mem_ordConnectedHull]
  exact link_hull_left.trans
    ⟨fun ⟨q₁, q₂, h₁, h₂, h⟩ ↦ ⟨q₁, h₁, q₂, h₂, h⟩, fun ⟨q₁, h₁, q₂, h₂, h⟩ ↦ ⟨q₁, q₂, h₁, h₂, h⟩⟩

variable (m X) in
theorem ordConnected_ofPred_link_hull (j : ι) (p : ℕ) :
    {q | (X.hull m).Link m j p q}.OrdConnected :=
  ofPred_link_hull m X j p ▸ Set.ordConnected_ordConnectedHull _

/-- The hull extends the link relation. -/
theorem Link.hull {i j : ι} {p q : ℕ} (h : X.Link i j p q) : (X.hull m).Link i j p q := by
  rcases eq_or_ne i m with rfl | hi
  · exact link_hull_left.2 ⟨q, q, h, h, le_rfl, le_rfl⟩
  · rcases eq_or_ne j m with rfl | hj
    · exact (link_hull_left.2 ⟨p, p, h.symm, h.symm, le_rfl, le_rfl⟩).symm
    · exact (link_hull_of_ne hi hj).2 h

variable (m) in
/-- The hull as a closure operator on representations ordered by inclusion of lines. Its closed
elements are the representations in which each melody node is associated with an interval of
each tier. -/
def hullClosure : ClosureOperator (AR τ) :=
  .ofPred (hull m) (fun X ↦ ∀ j p, {q | X.Link m j p q}.OrdConnected)
    (fun _ ↦ le_iff_link.2 ⟨rfl, fun _ _ _ _ h ↦ h.hull⟩) (ordConnected_ofPred_link_hull m)
    fun X Y h hY ↦ le_iff_link.2 ⟨(word_hull m X).trans (word_eq_of_le h), fun i j p q hl ↦ by
      have key {j p q} (hl : (X.hull m).Link m j p q) : Y.Link m j p q := by
        obtain ⟨q₁, q₂, h₁, h₂, hle⟩ := link_hull_left.1 hl
        exact (hY j p).out (h₁.mono h) (h₂.mono h) hle
      rcases eq_or_ne i m with rfl | hi
      · exact key hl
      · rcases eq_or_ne j m with rfl | hj
        · exact (key hl.symm).symm
        · exact ((link_hull_of_ne hi hj).1 hl).mono h⟩

variable (m X) in
@[simp] theorem hullClosure_apply : hullClosure m X = X.hull m := rfl

variable (m X) in
theorem isClosed_hullClosure_iff :
    (hullClosure m).IsClosed X ↔ ∀ j p, {q | X.Link m j p q}.OrdConnected := .rfl

variable (m X) in
/-- The hull fixes a representation iff each melody node is associated with an interval of each
tier. -/
theorem hull_eq_self_iff : X.hull m = X ↔ ∀ j p, {q | X.Link m j p q}.OrdConnected :=
  (hullClosure m).isClosed_iff.symm

variable (m X) in
@[simp] theorem hull_hull : (X.hull m).hull m = X.hull m := (hullClosure m).idempotent X

variable (m) in
theorem hull_mono : Monotone (hull m : AR τ → AR τ) := (hullClosure m).monotone

/-- The hull preserves the No-Crossing Constraint: the positions of an earlier melody node all
precede those of a later one, and so do their hulls. -/
theorem NoCrossing.hull (h : X.NoCrossing) : (X.hull m).NoCrossing := by
  have key (j : ι) : IsNonCrossing ((X.hull m).lines m j : SetRel ℕ ℕ) :=
    isNonCrossing_lines_iff.2 fun p q p' q' h₁ h₂ hlt ↦ by
      obtain ⟨-, q₂, -, hq₂, -, hle⟩ := link_hull_left.1 h₁
      obtain ⟨q₁, -, hq₁, -, hle', -⟩ := link_hull_left.1 h₂
      exact hle.trans ((isNonCrossing_lines_iff.1 (h m j) hq₂ hq₁ hlt).trans hle')
  intro i j
  rcases eq_or_ne i m with rfl | hi
  · exact key j
  · rcases eq_or_ne j m with rfl | hj
    · exact isNonCrossing_lines_comm.1 (key i)
    · exact isNonCrossing_lines_iff.2 fun p q p' q' h₁ h₂ ↦
        isNonCrossing_lines_iff.1 (h i j) ((link_hull_of_ne hi hj).1 h₁)
          ((link_hull_of_ne hi hj).1 h₂)

end AR

end Autosegmental
