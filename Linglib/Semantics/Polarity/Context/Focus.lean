/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Presupposition.Strawson
public import Linglib.Semantics.Negation.Strength.Basic
public import Linglib.Semantics.Focus.Particles

/-!
# Contexts from focus particles

Focus *only* is anti-additive in its scope only modulo its presupposition.

## References

* [von-fintel-1999]
-/

@[expose] public section

namespace PolarityItem.Context

open Negation Presupposition

/-- A focused individual among others, over worlds. -/
structure Focus where
  /-- The individuals. -/
  ι : Type
  /-- The worlds. -/
  W : Type
  /-- The focused individual. -/
  x : ι

/-- Focus *only*, as a function of its scope. -/
noncomputable abbrev onlyFocus (p : Focus) : (p.ι → Set p.W) → p.W → Trivalent :=
  fun P ↦ Focus.only (· = ·) Set.univ P p.x

theorem not_isStrawsonUE_onlyFocus : ¬ ∀ p, IsStrawsonUE (onlyFocus p) :=
  not_forall.2 ⟨⟨Bool, Unit, true⟩, Focus.not_isStrawsonUE_only_eq⟩

/-- Focus *only* is anti-additive in its scope with its presupposition granted. -/
theorem isStrawsonAntiAdditive_onlyFocus : ∀ p, IsStrawsonAntiAdditive (onlyFocus p) := fun p ↦
  Focus.isStrawsonAntiAdditive_only_eq p.x

theorem isStrawsonDE_onlyFocus : ∀ p, IsStrawsonDE (onlyFocus p) :=
  fun p ↦ (isStrawsonAntiAdditive_onlyFocus p).isStrawsonDE

/-- With its presupposition counted, focus *only* is not monotone decreasing in its scope. -/
theorem not_hasStrength_onlyFocus :
    ¬ ∀ p, HasStrength (fun x ↦ Trivalent.posExt (onlyFocus p x)) .monotoneDecreasing := fun h ↦
  Focus.not_antitone_posExt_only_eq
    ((h ⟨Bool, Unit, true⟩))

end PolarityItem.Context
