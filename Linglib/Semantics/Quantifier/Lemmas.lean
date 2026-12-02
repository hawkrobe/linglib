module

public import Linglib.Semantics.Quantifier.Basic
public import Linglib.Semantics.Quantifier.Conservative

/-!
# Left monotonicity and the universals of *every*, *some* and *no*

This file proves which of Peters and Westerståhl's left monotonicities *every*, *some* and *no*
have, and that each satisfies Barwise and Cooper's determiner universal and monotonicity
constraint.

## Main results

* `Quantifier.Det.smooth_every`: *every* is smooth.
* `Quantifier.Det.smooth_some`: *some* is smooth.
* `Quantifier.Det.coSmooth_no`: *no* is co-smooth.
* `Quantifier.Det.satisfiesUniversals_every`: *every* satisfies Barwise and Cooper's universals.

## References

* [barwise-cooper-1981]
* [peters-westerstahl-2006]
-/

@[expose] public section

namespace Quantifier

variable {α : Type*}

namespace Det

/-! ### Left monotonicity and smoothness -/

theorem upSE_some : (Det.some : Det α).UpSEMon := restrictorMonotone_some.upSE

theorem upSW_some : (Det.some : Det α).UpSWMon := restrictorMonotone_some.upSW

theorem downNW_every : (every : Det α).DownNWMon := restrictorAntitone_every.downNW

theorem downNE_every : (every : Det α).DownNEMon := restrictorAntitone_every.downNE

theorem downNW_no : (no : Det α).DownNWMon := restrictorAntitone_no.downNW

theorem downNE_no : (no : Det α).DownNEMon := restrictorAntitone_no.downNE

theorem downNE_some : (Det.some : Det α).DownNEMon :=
  fun _ _ _ _ h ⟨x, hx⟩ ↦ ⟨x, h hx, hx.2⟩

theorem smooth_some : (Det.some : Det α).Smooth := ⟨downNE_some, upSE_some⟩

theorem upSE_every : (every : Det α).UpSEMon :=
  fun _ _ _ _ h₂ h _ hx ↦ Classical.byContradiction fun hB ↦ hB (h (h₂ ⟨hx, hB⟩))

theorem smooth_every : (every : Det α).Smooth := ⟨downNE_every, upSE_every⟩

theorem coSmooth_no : (no : Det α).CoSmooth :=
  ⟨downNW_no, fun _ _ _ _ h₂ h _ hx hB ↦ h (h₂ ⟨hx, hB⟩) hB⟩

/-! ### Barwise and Cooper's universals -/

theorem satisfiesUniversals_some : (Det.some : Det α).SatisfiesUniversals :=
  satisfiesUniversals_iff.2 ⟨conservative_some, scopeMonotone_some.rightContinuous⟩

theorem satisfiesUniversals_every : (every : Det α).SatisfiesUniversals :=
  satisfiesUniversals_iff.2 ⟨conservative_every, scopeMonotone_every.rightContinuous⟩

theorem satisfiesUniversals_no : (no : Det α).SatisfiesUniversals :=
  satisfiesUniversals_iff.2 ⟨conservative_no, scopeAntitone_no.rightContinuous⟩

end Det

end Quantifier
