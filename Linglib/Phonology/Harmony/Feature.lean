/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Harmony.System
public import Linglib.Phonology.Segmental.Basic

/-!
# Harmony systems of a feature

The harmony systems over `Phonology.Segment` whose harmonic value is the value of a feature and
whose write sets that feature.

## Main definitions

* `Phonology.Harmony.System.ofFeature`: the system of a feature with a given tier, triggers,
  undergoers and targets.
* `Phonology.Harmony.System.mk'`: the system of a feature given by its targets, its transparent
  segments and its blockers, the roles of [rose-walker-2011].

## References

* [rose-walker-2011]
-/

@[expose] public section

namespace Phonology.Harmony

namespace System

/-- The system over `Phonology.Segment` whose harmonic value is the value of `feature`, with a
given tier, triggers, undergoers and targets. -/
def ofFeature (feature : Feature) (OnTier IsTrigger IsUndergoer IsTarget : Segment → Prop)
    [DecidablePred OnTier] [DecidablePred IsTrigger] [DecidablePred IsUndergoer]
    [DecidablePred IsTarget] (direction : Edge := .left) (default : Option Bool := none) :
    System Segment where
  pattern :=
    { value := fun s ↦ s feature
      OnTier := OnTier
      IsTrigger := IsTrigger
      IsUndergoer := IsUndergoer
      direction := direction }
  IsTarget := IsTarget
  write v s := s.setFeature feature v
  value_write _ s _ := Segment.setFeature_apply_self s feature _
  write_value _ _ _ h := Segment.setFeature_eq_self_iff.2 h
  default := default

/-- The system of a feature given by its targets, its transparent segments and its blockers. The
blockers and the segments that are not transparent are on the tier, and every segment but a
blocker is a trigger and an undergoer. -/
def mk' (feature : Feature) (IsTarget IsTransparent : Segment → Prop) [DecidablePred IsTarget]
    [DecidablePred IsTransparent] (direction : Edge := .left)
    (IsBlocker : Segment → Prop := fun _ ↦ False) [DecidablePred IsBlocker]
    (default : Option Bool := none) : System Segment :=
  ofFeature feature (fun s ↦ IsBlocker s ∨ ¬ IsTransparent s) (¬ IsBlocker ·) (¬ IsBlocker ·)
    IsTarget direction default

end System

end Phonology.Harmony
