module

public import Linglib.Semantics.Degree.Gradability.Defs
public import Linglib.Semantics.Degree.PositiveStandard.Basic

/-!
# The standards of gradable predicates

Interpretive Economy admits the positive standard of a gradable predicate whose lexicon fixes
none, and two such predicates that measure on dual scales, as the two poles of one dimension do,
are contradictory exactly when the scale has one endpoint.

## Main results

* `Gradability.admits_standard`: Interpretive Economy admits the standard of a predicate without
  a lexical standard.
* `Gradability.complementary_standard_iff`: two predicates without lexical standards that measure
  on dual scales take complementary standards exactly when the scale has one endpoint.

## References

* [kennedy-2007]
* [kennedy-mcnally-2005]
-/

public section

namespace Gradability

variable {g : Gradability}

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
