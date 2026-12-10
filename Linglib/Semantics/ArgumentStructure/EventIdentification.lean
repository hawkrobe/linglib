module

public import Linglib.Semantics.Modification.Basic

/-!
# Event identification

Event identification is Kratzer's rule for adding an argument-introducing head to a predicate of
events. Given a relation `f` between individuals and events and a predicate `g` of events, we
define `eventIdentification f g x e` as `f x e ∧ g e`: the two are conjoined at the event and the
individual is left open. The rule is one of a family of conjunction operations. It is the meet of
`f` with `g` lifted to a constant relation, and it is predicate modification by `g` of each
section `f x`.

We show that identifying twice conjoins the two predicates, and that the result is empty exactly
when every section of the relation is disjoint from the predicate. In particular a relation that
holds only of states and a predicate that holds only of actions identify to the empty relation
when no state is an action, so an argument-introducing head is tied to the Aktionsart of the
predicate it combines with.

## Main definitions

* `ArgumentStructure.eventIdentification`: the combination of a relation and a predicate.

## Main results

* `ArgumentStructure.eventIdentification_eq_comp`: event identification is predicate modification
  of each section of the relation.
* `ArgumentStructure.eventIdentification_eventIdentification`: two applications conjoin their
  predicates.
* `ArgumentStructure.eventIdentification_eq_bot_iff`: the result is empty exactly when each
  section of the relation is disjoint from the predicate.
* `ArgumentStructure.eventIdentification_eq_bot_of_disjoint`: a relation and a predicate
  restricted to disjoint sorts of events identify to the empty relation.

## Implementation notes

Kratzer's predicates are partial functions, defined on one sort of events, and her rule is
undefined when the two inputs are defined on disjoint sorts. Here predicates are total and such
inputs yield the empty relation. The carrier is any pair of types, as in the relation
restriction of Bumford and Charlow, so that the type-driven composition engine, whose
eventualities are a sort of their own beside the individuals, uses the same operation.

## References

* [kratzer-1996]
* [bumford-charlow-2026]
-/

@[expose] public section

namespace ArgumentStructure

variable {α β : Type*}

/-- Event Identification conjoins the relation `f` and the predicate `g` at the event, leaving
the individual argument open. -/
def eventIdentification (f : α → β → Prop) (g : β → Prop) : α → β → Prop :=
  fun x e ↦ f x e ∧ g e

variable {f f' : α → β → Prop} {g g' : β → Prop}

@[simp]
theorem eventIdentification_apply (x : α) (e : β) :
    eventIdentification f g x e ↔ f x e ∧ g e :=
  Iff.rfl

theorem eventIdentification_eq_inf : eventIdentification f g = f ⊓ Function.const α g :=
  rfl

/-- Event Identification is predicate modification of each of the relation's sections. -/
theorem eventIdentification_eq_comp :
    eventIdentification f g = Modifier.intersective g ∘ f := by
  ext
  simp [and_comm]

theorem eventIdentification_mono (hf : f ≤ f') (hg : g ≤ g') :
    eventIdentification f g ≤ eventIdentification f' g' :=
  fun x e h ↦ ⟨hf x e h.1, hg e h.2⟩

theorem eventIdentification_eventIdentification (h : β → Prop) :
    eventIdentification (eventIdentification f g) h = eventIdentification f (g ⊓ h) := by
  ext
  simp [and_assoc]

theorem eventIdentification_eq_bot_iff :
    eventIdentification f g = ⊥ ↔ ∀ x, Disjoint (f x) g := by
  simp [funext_iff, Pi.disjoint_iff]

/-- A relation that holds only of events in `s` and a predicate that holds only of events in `a`
identify to the empty relation when `s` and `a` are disjoint, as the holder relation, of states,
does with a predicate of actions. -/
theorem eventIdentification_eq_bot_of_disjoint {s a : β → Prop} (h : Disjoint s a)
    (hf : ∀ x, f x ≤ s) (hg : g ≤ a) : eventIdentification f g = ⊥ :=
  eventIdentification_eq_bot_iff.2 fun x ↦ h.mono (hf x) hg

end ArgumentStructure
