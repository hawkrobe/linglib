module

public import Linglib.Logic.Nonmonotonic.Preferential
public import Linglib.Semantics.Quantifier.Defs

/-!
# Consequence relations as determiner denotations

A consequence relation between sets has the type of a determiner denotation, with the premise as
the restrictor and the consequence as the scope.

## Main results

* `Nonmonotonic.IsPreferential.conservative`: a preferential consequence relation is a
  conservative determiner denotation.
* `Nonmonotonic.IsPreferential.filtrating`: the consequences of a set under a preferential
  consequence relation form a filter.

## References

* [kraus-lehmann-magidor-1990]
-/

@[expose] public section

open Set

namespace Nonmonotonic.IsPreferential

variable {X : Type*} {d : Quantifier.Det X}

/-- A preferential consequence relation is a conservative determiner denotation. -/
theorem conservative (h : IsPreferential d) : d.Conservative :=
  fun A _ ↦ ⟨fun hB ↦ h.and (h.refl A) hB, fun hB ↦ h.rightWeakening hB inter_subset_right⟩

/-- The consequences of a premise under a preferential relation form a filter. -/
theorem filtrating (h : IsPreferential d) : d.Filtrating :=
  ⟨fun _ _ _ hBC hB ↦ h.rightWeakening hB hBC, fun _ _ _ ↦ h.and⟩

end Nonmonotonic.IsPreferential
