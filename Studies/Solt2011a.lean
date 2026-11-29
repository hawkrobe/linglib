module

public import Linglib.Semantics.Degree.Threshold
public import Linglib.Logic.Trivalent.Proposition
public import Mathlib.Order.Bounds.Basic

/-!
# Solt (2011): Notes on the Comparison Class

[solt-2011a] makes the comparison class an argument of the positive morpheme. The class fixes a
range of standard degrees around the median of its members' measures, and the positive form of a
gradable predicate holds of a member of the class when the predicate holds of it at every degree
in the range; of anything outside the class it is undefined. With *tall* true of `x` at `d` when
the height of `x` is at least `d`, and the range the degrees from `lo` to `hi`, *tall for a C*
holds of the members at least as tall as `hi`, and its antonym of those at most as tall as `lo`.
The members strictly between fall under neither. The positive form over the members of the class
is a threshold standard in the sense of [kennedy-2007], at the top of the range.

## Implementation notes

The range is given by its two ends. In the paper they are the median of the class less and plus
a multiple of its median absolute deviation, which are not computed here.

## References

* [solt-2011a]
* [kennedy-2007]
-/

@[expose] public section

namespace Solt2011a

open Quantifier Set

variable {α D : Type*} {C : Set α} {R : Set D} {P : α → D → Prop} {x : α}

open Classical in
/-- (33): the positive form, relative to a comparison class `C` with range of standard degrees
`R`, holds of a member of `C` when the gradable predicate `P` holds of it at every degree in `R`,
and is undefined outside `C`. -/
noncomputable def pos (C : Set α) (R : Set D) (P : α → D → Prop) : α → Trivalent :=
  Trivalent.restrict (· ∈ C) fun x ↦ .ofProp (Det.every R {d | P x d})

/-- The positive form is undefined exactly of what is outside the comparison class. -/
theorem pos_eq_undefined_iff : pos C R P x = .undefined ↔ x ∉ C := by
  simp [pos]

theorem pos_eq_true_iff : pos C R P x = .true ↔ x ∈ C ∧ ∀ d ∈ R, P x d := by
  simp [pos, Det.every, subset_def]

theorem pos_eq_false_iff : pos C R P x = .false ↔ x ∈ C ∧ ∃ d ∈ R, ¬ P x d := by
  simp [pos, Det.every, subset_def]

variable [LinearOrder D] {meas : α → D} {lo hi : D}

/-- (35): with a range from `lo` to `hi`, an adjective true at the degrees its measure reaches
holds in the positive form of the members of the class whose measure is at least `hi`. -/
theorem pos_le_eq_true_iff (h : lo ≤ hi) :
    pos C (Icc lo hi) (fun x d ↦ d ≤ meas x) x = .true ↔ x ∈ C ∧ hi ≤ meas x := by
  rw [pos_eq_true_iff]
  exact and_congr_right fun _ ↦ ⟨fun hx ↦ hx hi ⟨h, le_rfl⟩, fun hx d hd ↦ hd.2.trans hx⟩

-- the antonym holds of the members whose measure is at most `lo`
theorem pos_ge_eq_true_iff (h : lo ≤ hi) :
    pos C (Icc lo hi) (fun x d ↦ meas x ≤ d) x = .true ↔ x ∈ C ∧ meas x ≤ lo := by
  rw [pos_eq_true_iff]
  exact and_congr_right fun _ ↦ ⟨fun hx ↦ hx lo ⟨le_rfl, h⟩, fun hx d hd ↦ hx.trans hd.1⟩

/-- A member of the class whose measure lies strictly inside the range falls under neither the
adjective nor its antonym. -/
theorem pos_eq_false_of_mem_Ioo (hC : x ∈ C) (hx : meas x ∈ Ioo lo hi) :
    pos C (Icc lo hi) (fun x d ↦ d ≤ meas x) x = .false ∧
      pos C (Icc lo hi) (fun x d ↦ meas x ≤ d) x = .false := by
  simp only [pos_eq_false_iff, not_le]
  exact ⟨⟨hC, hi, ⟨hx.1.le.trans hx.2.le, le_rfl⟩, hx.2⟩,
    ⟨hC, lo, ⟨le_rfl, hx.1.le.trans hx.2.le⟩, hx.1⟩⟩

/-- Over the members of the class, the positive form is a threshold standard, that of the top of
the range. -/
theorem exists_mem_standards_contextual (h : lo ≤ hi) :
    ∃ U ∈ PositiveStandard.contextual.standards D,
      ∀ x ∈ C, pos C (Icc lo hi) (fun x d ↦ d ≤ meas x) x = .true ↔ meas x ∈ U := by
  obtain ⟨U, hU, hUeq⟩ := PositiveStandard.exists_mem_standards_contextual (isGreatest_Icc h)
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  rw [pos_le_eq_true_iff h, and_iff_right hx, ← SetLike.mem_coe, hUeq, mem_ofPred_eq,
    PositiveStandard.every_Iic_iff, upperBounds_Icc h, mem_Ici]

end Solt2011a
