module

public import Linglib.Semantics.Degree.PositiveStandard
public import Linglib.Semantics.Quantifier.Basic

/-!
# Standards as quantification over thresholds

The positive form of a gradable predicate says that a degree `a` meets a standard. This file
derives the kinds of standard from a universal quantifier over thresholds: `a` meets the
thresholds of a set `T` when every threshold in `T` is at most `a`, `Det.every T (Set.Iic a)`.

Over all the degrees of the scale this holds exactly of a greatest degree, so on a scale with a
top it is the maximum standard. The same statement for the reversed scale holds exactly of a
least degree, and its negation is the minimum standard on a linear scale with a bottom. On a
scale with no greatest degree the first is false of every degree, and with no least degree the
second is true of every degree, so that a scale without endpoints needs a set of thresholds
other than the whole scale. Over a set of thresholds with a greatest member `θ` the standard is
the threshold standard from `θ`.

## Main results

* `PositiveStandard.every_univ_Iic_iff`, `PositiveStandard.not_every_univ_Ici_iff`: quantifying
  over the whole scale picks out its endpoints.
* `PositiveStandard.exists_mem_standards_maxEndpoint`,
  `PositiveStandard.exists_mem_standards_minEndpoint`: these are the endpoint standards.
* `PositiveStandard.not_every_univ_Iic`, `PositiveStandard.not_every_univ_Ici`: on a scale
  without endpoints both are constant.
* `PositiveStandard.exists_mem_standards_contextual`: over thresholds with a greatest member the
  standard is a threshold standard.

## References

* [kennedy-2007]
* [guerrini-2026b]
-/

@[expose] public section

namespace PositiveStandard

open Quantifier Set

variable {D : Type*}

section Preorder

variable [Preorder D] {a θ : D} {T : Set D}

/-- Every degree of the scale is at most `a` exactly when `a` is a greatest degree. -/
theorem every_univ_Iic_iff : Det.every univ (Iic a) ↔ IsTop a :=
  ⟨fun h d ↦ h (mem_univ d), fun h d _ ↦ h d⟩

/-- Not every degree of the scale is at least `a` exactly when `a` is not a least degree. -/
theorem not_every_univ_Ici_iff : ¬ Det.every univ (Ici a) ↔ ¬ IsBot a :=
  not_congr ⟨fun h d ↦ h (mem_univ d), fun h d _ ↦ h d⟩

/-- On a scale with no greatest degree, no degree meets every threshold. -/
theorem not_every_univ_Iic [NoMaxOrder D] : ¬ Det.every univ (Iic a) :=
  fun h ↦ not_isTop a (every_univ_Iic_iff.1 h)

/-- On a scale with no least degree, every degree exceeds some threshold. -/
theorem not_every_univ_Ici [NoMinOrder D] : ¬ Det.every univ (Ici a) :=
  not_every_univ_Ici_iff.2 (not_isBot a)

/-- A degree meets the thresholds of a set exactly when it is an upper bound of the set. -/
theorem every_Iic_iff : Det.every T (Iic a) ↔ a ∈ upperBounds T :=
  ⟨fun h _ hd ↦ h hd, fun h _ hd ↦ h hd⟩

/-- Over thresholds with a greatest member, meeting them all is a threshold standard. -/
theorem exists_mem_standards_contextual (hθ : IsGreatest T θ) :
    ∃ U ∈ contextual.standards D, (U : Set D) = {a | Det.every T (Iic a)} :=
  ⟨.Ici θ, ⟨θ, .inr rfl⟩, by
    ext a
    show θ ≤ a ↔ Det.every T (Iic a)
    rw [every_Iic_iff, hθ.upperBounds_eq, mem_Ici]⟩

end Preorder

/-- On a scale with a top, meeting every threshold is the maximum standard. -/
theorem exists_mem_standards_maxEndpoint [PartialOrder D] [OrderTop D] :
    ∃ U ∈ maxEndpoint.standards D, (U : Set D) = {a | Det.every univ (Iic a)} :=
  ⟨.Ici ⊤, ⟨⊤, isTop_top, rfl⟩, by
    ext a
    show ⊤ ≤ a ↔ Det.every univ (Iic a)
    rw [every_univ_Iic_iff, isTop_iff_eq_top, top_le_iff]⟩

/-- On a linear scale with a bottom, exceeding some threshold, the negation of the maximum
standard of the reversed scale, is the minimum standard. -/
theorem exists_mem_standards_minEndpoint [LinearOrder D] [OrderBot D] :
    ∃ U ∈ minEndpoint.standards D, (U : Set D) = {a | ¬ Det.every univ (Ici a)} :=
  ⟨.Ioi ⊥, ⟨⊥, isBot_bot, rfl⟩, by
    ext a
    show ⊥ < a ↔ ¬ Det.every univ (Ici a)
    rw [not_every_univ_Ici_iff, isBot_iff_eq_bot, bot_lt_iff_ne_bot]⟩

end PositiveStandard
