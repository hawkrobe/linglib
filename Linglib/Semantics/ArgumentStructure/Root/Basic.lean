module

public import Linglib.Core.Order.UpperLower.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Tactic.DeriveFintype

/-!
# Verbal roots and their kinds of lexical entailment

A verbal root may describe a state, describe an action, entail a change and entail causation.
This file defines these four kinds of lexical entailment and the dependency among them: a root
that entails a change describes the state that comes about, and a root that entails causation
entails the change that is caused. The kinds are ordered by dependency, `state ≤ result ≤ cause`
with `manner` unrelated to the other three, so that a set of kinds respects the two dependencies
exactly when it is a lower set, and the least such set containing a given one is its lower
closure.

As far as grammar reads it, the meaning of a root is the set of kinds it carries. What tells a
root apart from the other members of its class is idiosyncratic content, which each study
describes in its own paper's terms.

## Main definitions

* `Root.Kind`: the kinds of lexical entailment, with the dependency order.
* `Root`: a verbal root, the finset of the kinds it carries.

## Implementation notes

* The dependency order is given by cases. That one kind depends on another exactly when every
  basic event structure template with the first has the second is a theorem about templates,
  stated with them.
* A root is any finset of kinds, since the kinds of a template and the signature a study assigns
  need not respect the dependencies. A root that respects them is a lower finset,
  `IsLowerSet (↑r : Set Root.Kind)`, and the least lower set containing `r` is
  `lowerClosure (↑r : Set Root.Kind)`.

## References

* [beavers-koontz-garboden-2020]
-/

@[expose] public section

namespace ArgumentStructure

/-- The kinds of lexical entailment of a verbal root in the typology of
[beavers-koontz-garboden-2020]. -/
inductive Root.Kind where
  /-- The root describes a state. -/
  | state
  /-- The root describes an action. -/
  | manner
  /-- The root entails a change. -/
  | result
  /-- The root entails causation. -/
  | cause
  deriving DecidableEq, Fintype, Repr

/-- The meaning of a verbal root, the kinds of lexical entailment it carries, `∅` where
unannotated. -/
abbrev Root := Finset Root.Kind

namespace Root.Kind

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

end Root.Kind

end ArgumentStructure
