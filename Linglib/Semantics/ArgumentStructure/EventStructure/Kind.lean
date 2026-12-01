module

public import Mathlib.Order.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Kinds of lexical entailment

A verbal root may describe a state, describe an action, entail a change and entail causation,
the four kinds of meaning that the primitives of an event structure template contribute. This
file defines these kinds and the dependency among them: a root that entails a change describes
the state that comes about, and a root that entails causation entails the change that is caused.
The kinds are ordered by dependency, `state ≤ result ≤ cause` with `manner` unrelated to the other
three, so that a set of kinds respects the two dependencies exactly when it is a lower set, and
the least such set containing a given one is its lower closure.

## Main definitions

* `EventStructure.Kind`: the kinds of lexical entailment, with the dependency order.

## Implementation notes

* The dependency order is given by cases. That one kind depends on another exactly when every
  basic event structure template with the first has the second is a theorem about templates,
  stated with them.
* As far as grammar reads it, the meaning of a root is the set of kinds it carries, a
  `Finset Kind`. It need not respect the dependencies, since the kinds of a template and the
  signature a study assigns may not; a root that does is a lower set.

## References

* [beavers-koontz-garboden-2020]
-/

@[expose] public section

namespace ArgumentStructure.EventStructure

/-- The kinds of lexical entailment of a verbal root in the typology of
[beavers-koontz-garboden-2020]. -/
inductive Kind where
  /-- The root describes a state. -/
  | state
  /-- The root describes an action. -/
  | manner
  /-- The root entails a change. -/
  | result
  /-- The root entails causation. -/
  | cause
  deriving DecidableEq, Fintype, Repr

namespace Kind

/-- A change depends on a state and causation on a change: `k ≤ j` when `j` depends on `k`, that
is, `state ≤ result ≤ cause`, with `manner` unrelated to the other three. -/
protected inductive LE : Kind → Kind → Prop
  | refl (k) : Kind.LE k k
  | state_result : Kind.LE state result
  | state_cause : Kind.LE state cause
  | result_cause : Kind.LE result cause

instance : LE Kind := ⟨Kind.LE⟩

instance : DecidableLE Kind := fun j k ↦ by
  cases j <;> cases k <;> first | exact isTrue (by constructor) | exact isFalse (by rintro ⟨_⟩)

instance : PartialOrder Kind where
  le_refl := .refl
  le_trans := by decide
  le_antisymm := by decide

end Kind

end ArgumentStructure.EventStructure
