/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Polarity.Operator.Basic
public import Linglib.Semantics.Focus.Particles

/-!
# Operators from focus particles

Focus *only* is anti-additive in its scope only modulo its presupposition.

## References

* [von-fintel-1999]
-/

@[expose] public section

namespace PolarityItem.Operator

open Negation Presupposition

/-- A focused individual among others, over worlds. -/
structure Focus where
  /-- The individuals. -/
  ι : Type
  /-- The worlds. -/
  W : Type
  /-- The focused individual. -/
  x : ι

/-! ### The contexts as functions -/

/-- Focus *only*, as a function of its scope. -/
noncomputable abbrev Context.onlyFocus (p : Focus) : (p.ι → Set p.W) → p.W → Trivalent :=
  fun P ↦ Focus.only (· = ·) Set.univ P p.x

/-- The scope of focus *only* ([von-fintel-1999]). -/
noncomputable def onlyFocus : Operator :=
  .strawson ⟨Focus, fun p ↦ p.ι → Set p.W, fun p ↦ p.W,
    Context.onlyFocus⟩

theorem not_isStrawsonUE_onlyFocus : ¬ onlyFocus.IsStrawsonUE :=
  not_forall.2 ⟨⟨Bool, Unit, true⟩, Focus.not_isStrawsonUE_only_eq⟩

theorem isStrawsonAntiAdditive_onlyFocus : onlyFocus.IsStrawsonAntiAdditive := fun p ↦
  Focus.isStrawsonAntiAdditive_only_eq p.x

theorem isStrawsonDE_onlyFocus : onlyFocus.IsStrawsonDE :=
  isStrawsonAntiAdditive_onlyFocus.isStrawsonDE

theorem not_holds_onlyFocus : ¬ onlyFocus.Holds .monotoneDecreasing := fun h ↦
  Focus.not_antitone_posExt_only_eq
    ((h ⟨Bool, Unit, true⟩))

end PolarityItem.Operator
