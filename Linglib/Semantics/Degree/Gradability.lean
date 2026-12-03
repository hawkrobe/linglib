module

public import Linglib.Semantics.Degree.ScalarDimension

/-!
# Gradability

A scale is a set of degrees with a total order and a dimension, and the two members of an antonym
pair measure on the same degrees and dimension under inverse orders. The degree semantics of a
gradable predicate of any category is therefore given by the dimension it measures and the pole it
measures towards, together with the positive standard its lexicon fixes, if any. The scale of the
predicate is the scale of its dimension, with the ends exchanged at the negative pole. Its
positive standard is the lexical one if there is one and otherwise the standard that Interpretive
Economy prefers on its scale, so that the adjective *wet* and the verb *believe* get their
standards by one definition.

## Main definitions

* `Gradability`: the dimension, the pole and the lexical standard of a gradable predicate.
* `Gradability.boundedness`: the endpoints of the scale the predicate measures on.
* `Gradability.standard`: the positive standard of the predicate.

## Main results

* `Gradability.complementary_standard_iff`: two predicates without lexical standards that measure
  on dual scales take complementary standards exactly when the scale has one endpoint.

## References

* [kennedy-2007]
* [kennedy-mcnally-2005]
-/

@[expose] public section

/-- The degree semantics of a gradable predicate is the dimension it measures, the pole it
measures towards, and the standard its lexicon fixes, `none` taking the scale's default. -/
structure Gradability where
  /-- The dimension measured. -/
  dimension : ScalarDimension
  /-- The pole measured towards, negative for the negative member of an antonym pair. -/
  polarity : Polarity := .positive
  /-- The lexically fixed positive standard, `none` taking the scale's default. -/
  lexicalStandard : Option PositiveStandard := none
  deriving DecidableEq, Repr

namespace Gradability

variable (g : Gradability)

/-- The scale is the dimension's, dualized at the negative pole. -/
def boundedness : Boundedness := g.polarity • g.dimension.boundedness

/-- The positive standard is the lexical one if any, and otherwise the one Interpretive Economy
prefers on the scale. -/
def standard : PositiveStandard := g.lexicalStandard.getD g.boundedness.defaultStandard

variable {g}

theorem standard_of_lexicalStandard_eq_none (h : g.lexicalStandard = none) :
    g.standard = g.boundedness.defaultStandard := by
  simp [standard, h]

theorem admits_standard (h : g.lexicalStandard = none) : g.boundedness.Admits g.standard :=
  standard_of_lexicalStandard_eq_none h ▸ Boundedness.admits_defaultStandard _

/-- Two predicates without lexical standards that measure on dual scales, as the two poles of one
dimension do, take complementary standards, so that they are contradictory, exactly when the
scale has one endpoint. -/
theorem complementary_standard_iff {g h : Gradability} (hb : h.boundedness = g.boundedness.dual)
    (hg : g.lexicalStandard = none) (hh : h.lexicalStandard = none) :
    g.standard.Complementary h.standard ↔
      g.boundedness = .lowerClosed ∨ g.boundedness = .upperClosed := by
  rw [standard_of_lexicalStandard_eq_none hg, standard_of_lexicalStandard_eq_none hh, hb]
  exact Boundedness.complementary_defaultStandard_dual_iff

end Gradability
