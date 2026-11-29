module

public import Linglib.Logic.Nonmonotonic.Selection
public import Linglib.Semantics.Quantifier.Basic

/-!
# The generic operator of a selection

The generic operator GEN of characterizing sentences such as *a cat has a tail* relates a
restrictor to a matrix. Over a selection `N` of the normal cases of each restrictor, GEN is the
consequence relation of `N` read as a determiner: the matrix holds of every normal case of the
restrictor. It is conservative and monotone in its matrix, it is *every* when every case is
normal, and it weakens with its restrictor exactly when the normal cases grow with it.

## Main results

* `Nonmonotonic.Selection.conservative_gen`: GEN is conservative.
* `Nonmonotonic.Selection.gen_top`: GEN over the greatest selection is *every*.
* `Nonmonotonic.Selection.restrictorAntitone_gen_iff`: GEN is antitone in its restrictor exactly
  when the selection is monotone.

## Implementation notes

GEN is a `Quantifier.Det`, so that it is compared with *every*, *most* and the frequency
determiners as one determiner among others.

## References

* [krifka-etal-1995]
* [asher-morreau-1995]
-/

@[expose] public section

namespace Nonmonotonic.Selection

open Quantifier Set

variable {X : Type*} (N : Selection X) {R S : Set X}

theorem conservative_gen : Det.Conservative N.gen :=
  fun R S ↦ by simp [N.select_subset R]

theorem scopeMonotone_gen : Det.ScopeMonotone N.gen :=
  fun _ _ _ h hS ↦ hS.trans h

theorem gen_top : ((⊤ : Selection X).gen : Det X) = Det.every := rfl

/-- GEN weakens with its restrictor exactly when the selected cases grow with it. -/
theorem restrictorAntitone_gen_iff : Det.RestrictorAntitone N.gen ↔ Monotone N.select :=
  ⟨fun h _ R' hRR' ↦ h (N.select R') hRR' subset_rfl, fun h _ _ _ hRR' hS ↦ (h hRR').trans hS⟩

end Nonmonotonic.Selection
