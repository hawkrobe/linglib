/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Category.Verb.Basic

/-!
# Perfect-auxiliary selection (be/have)

Many Romance and Germanic languages form the perfect with either *be* or *have*, and the choice
tracks split intransitivity. Sorace's Auxiliary Selection Hierarchy is a chain of seven aspectual
and thematic types of intransitive verb along which the preference for *be* falls: the verbs at
the two ends choose their auxiliary categorically and in every language, the verbs between them
vary, and each language draws its cutoff between *be* and *have* at its own point. The
inflectional typology of auxiliary verb constructions is in
`Studies/Anderson2006a.lean`.

## Main definitions

* `AuxiliarySelectionHierarchy`: the verb types of the Auxiliary Selection Hierarchy, a bounded
  linear order with the type most consistent in taking *be* at the bottom.

## References

* [sorace-2000]
* [levin-hovav-1995]
-/

@[expose] public section

namespace ArgumentStructure

/-- The Auxiliary Selection Hierarchy ([sorace-2000], Table 1) orders the aspectual and thematic
types of monadic intransitive verbs from the type most consistent in taking *be* to the type most
consistent in taking *have*. The transitions and states come first, by decreasing telicity,
then the processes, by increasing control. The two ends are the core types, whose verbs choose
their auxiliary categorically. -/
inductive AuxiliarySelectionHierarchy where
  /-- A telic change of location, as *arrive*, *come* and *fall* denote. -/
  | changeOfLocation
  /-- A change of state, mostly without a specified endpoint, as *rise*, *rot*, *become* and *die*
denote. -/
  | changeOfState
  /-- The continuation of a pre-existing state, as *stay*, *remain*, *last* and *survive* denote. -/
  | continuationOfState
  /-- The existence of a state, as *be*, *exist*, *belong* and *seem* denote. -/
  | existenceOfState
  /-- A process without volition, as *tremble*, *cough*, verbs of emission and weather verbs
denote. -/
  | uncontrolledProcess
  /-- A controlled process of motion, whose agent undergoes an undirected displacement, as *run*,
      *swim* and *walk* denote. -/
  | motionalProcess
  /-- A controlled process without motion, which leaves its agent unaffected, as *work*, *play*
      and *talk* denote. -/
  | nonmotionalProcess
  deriving DecidableEq, Repr, Fintype

namespace AuxiliarySelectionHierarchy

/-- The types are ordered as they are listed. -/
instance : LinearOrder AuxiliarySelectionHierarchy :=
  LinearOrder.lift' AuxiliarySelectionHierarchy.ctorIdx (by decide)

instance : BoundedOrder AuxiliarySelectionHierarchy where
  bot := changeOfLocation
  bot_le := by decide
  top := nonmotionalProcess
  le_top := by decide

@[simp] theorem bot_eq_changeOfLocation : (⊥ : AuxiliarySelectionHierarchy) = changeOfLocation :=
  rfl

end AuxiliarySelectionHierarchy

end ArgumentStructure
