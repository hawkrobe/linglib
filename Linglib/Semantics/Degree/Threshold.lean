module

public import Linglib.Semantics.Degree.PositiveStandard.Basic
public import Linglib.Semantics.Quantifier.Basic

/-!
# Endpoint standards as quantification over degrees

The positive form of a maximum-standard adjective holds of what a measure `g` maps to the
greatest degree in its range, and that of a minimum-standard adjective of what it maps above the
least. Equivalently, the first quantifies universally over degrees, `g x` is at least every
degree, and the second existentially, `g x` exceeds some degree. This file states the two
quantified forms with the determiners `Det.every` and `Det.some` and proves them equivalent to
the forms with a greatest and a least degree, over the range of a measure and over a whole scale.

On a scale with a top the universal form is the maximum standard, and on a linear scale with a
bottom the existential form is the minimum standard. Where there is no greatest degree the
universal form holds of nothing, and where there is no least degree the existential form holds
of everything, so neither gives the standard of an adjective whose scale lacks the endpoint.
Over a set of degrees with a greatest member the universal form is the threshold standard of that
member, which is how a standard that is a range of degrees enters the positive form.

## Main results

* `PositiveStandard.every_range_Iic_iff`, `PositiveStandard.some_range_Iio_iff`: the quantified
  forms over the range of a measure.
* `PositiveStandard.exists_mem_standards_maxEndpoint`,
  `PositiveStandard.exists_mem_standards_minEndpoint`: over a whole scale they are the endpoint
  standards.
* `PositiveStandard.not_every_univ_Iic`, `PositiveStandard.some_univ_Iio`: without the endpoint
  they are constant.
* `PositiveStandard.exists_mem_standards_contextual`: the universal form over a set of degrees
  with a greatest member is a threshold standard.

## Implementation notes

[kennedy-2007] states the two standards with the maximum and the minimum of the range of the
measure function, and [sassoon-2013] with a universal and an existential quantifier over
degrees, noting that the two formulations are equivalent. In both, the standard of a relative
adjective is a degree the context supplies. [solt-2011a] gives the positive form of a relative
adjective as a universal quantifier over a range of degrees around the median of a comparison
class; the range and the statistics that fix it are not formalized here.

## References

* [kennedy-2007]
* [sassoon-2013]
* [solt-2011a]
-/

@[expose] public section

namespace PositiveStandard

open Quantifier Set

variable {α D : Type*}

section Preorder

variable [Preorder D] {g : α → D} {x : α} {a : D}

/-- A measure maps `x` at least as high as every degree in its range exactly when it maps `x` to
the greatest degree in its range. -/
theorem every_range_Iic_iff :
    Det.every (range g) (Iic (g x)) ↔ IsGreatest (range g) (g x) :=
  ⟨fun h ↦ ⟨mem_range_self x, fun _ hd ↦ h hd⟩, fun h _ hd ↦ h.2 hd⟩

/-- Every degree of the scale is at most `a` exactly when `a` is a greatest degree. -/
theorem every_univ_Iic_iff : Det.every univ (Iic a) ↔ IsTop a :=
  ⟨fun h d ↦ h (mem_univ d), fun h d _ ↦ h d⟩

/-- A degree is at least every degree of a set exactly when it is an upper bound of the set. -/
theorem every_Iic_iff {T : Set D} : Det.every T (Iic a) ↔ a ∈ upperBounds T :=
  ⟨fun h _ hd ↦ h hd, fun h _ hd ↦ h hd⟩

/-- Being at least every degree of a set with a greatest member is a threshold standard, that of
the greatest member. -/
theorem exists_mem_standards_contextual {T : Set D} {θ : D} (hθ : IsGreatest T θ) :
    ∃ U ∈ contextual.standards D, (U : Set D) = {a | Det.every T (Iic a)} :=
  ⟨.Ici θ, ⟨θ, .inr rfl⟩, by
    ext a
    show θ ≤ a ↔ Det.every T (Iic a)
    rw [every_Iic_iff, hθ.upperBounds_eq, mem_Ici]⟩

/-- On a scale with no greatest degree, no degree is at least every degree. -/
theorem not_every_univ_Iic [NoMaxOrder D] : ¬ Det.every univ (Iic a) :=
  fun h ↦ not_isTop a (every_univ_Iic_iff.1 h)

end Preorder

/-- On a scale with a top, being at least every degree is the maximum standard. -/
theorem exists_mem_standards_maxEndpoint [PartialOrder D] [OrderTop D] :
    ∃ U ∈ maxEndpoint.standards D, (U : Set D) = {a | Det.every univ (Iic a)} :=
  ⟨.Ici ⊤, ⟨⊤, isTop_top, rfl⟩, by
    ext a
    show ⊤ ≤ a ↔ Det.every univ (Iic a)
    rw [every_univ_Iic_iff, isTop_iff_eq_top, top_le_iff]⟩

section LinearOrder

variable [LinearOrder D] {g : α → D} {x : α} {a : D}

/-- A measure maps `x` above some degree in its range exactly when it does not map `x` to the
least degree in its range. -/
theorem some_range_Iio_iff :
    Det.some (range g) (Iio (g x)) ↔ ¬ IsLeast (range g) (g x) :=
  ⟨fun ⟨_, hd, hlt⟩ h ↦ (h.2 hd).not_gt hlt, fun h ↦ by
    by_contra hne
    exact h ⟨mem_range_self x, fun d hd ↦ not_lt.1 fun hlt ↦ hne ⟨d, hd, hlt⟩⟩⟩

/-- A degree exceeds some degree of the scale exactly when it is not a least degree. -/
theorem some_univ_Iio_iff : Det.some univ (Iio a) ↔ ¬ IsBot a :=
  ⟨fun ⟨d, _, hlt⟩ h ↦ (h d).not_gt hlt, fun h ↦ by
    by_contra hne
    exact h fun d ↦ not_lt.1 fun hlt ↦ hne ⟨d, mem_univ d, hlt⟩⟩

/-- On a scale with no least degree, every degree exceeds some degree. -/
theorem some_univ_Iio [NoMinOrder D] : Det.some univ (Iio a) :=
  some_univ_Iio_iff.2 (not_isBot a)

/-- On a linear scale with a bottom, exceeding some degree is the minimum standard. -/
theorem exists_mem_standards_minEndpoint [OrderBot D] :
    ∃ U ∈ minEndpoint.standards D, (U : Set D) = {a | Det.some univ (Iio a)} :=
  ⟨.Ioi ⊥, ⟨⊥, isBot_bot, rfl⟩, by
    ext a
    show ⊥ < a ↔ Det.some univ (Iio a)
    rw [some_univ_Iio_iff, isBot_iff_eq_bot, bot_lt_iff_ne_bot]⟩

end LinearOrder

end PositiveStandard
