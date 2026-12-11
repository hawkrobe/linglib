module

public import Linglib.Semantics.Aspect.Viewpoint.Basic
public import Linglib.Semantics.Modality.ConversationalBackground.Necessity

/-!
# The progressive

The progressive is a modal operator. An event is in progress toward an event type when, in every
best world of a circumstantial modal base for the event under that description, ranked by an
ordering source of propositions that the event is not interrupted, some event of the type includes
it as a nonfinal part. The base holds the facts relevant to whether the event is completed as an
event of the type, so an event can be in progress toward a completion that never happens: *Mary
was drawing a circle* does not entail *Mary drew a circle*. As an interval property, the
progressive holds at the run times of the events in progress, and composes with the perfect and
the tenses like the other viewpoint operators.

Over a totally realistic modal base the actual world is the only best world: there the progressive
entails the imperfective over the actual world alone, `progressive_le_imperfective`, which
requires an actual event of the type, and the inference from progressive to perfective returns.

## Implementation notes

* Events are ordered by part-of, the mereological order of the event domain.
* The modal base depends on the event and on its description, the ordering source on the event
  alone.

## References

* [portner-1998]
* [dowty-1979]
* [kratzer-1991]
-/

@[expose] public section

namespace Aspect

open Event (runTimes runTimes_τ)
open Modality

variable {E W T : Type*} [PartialOrder E] [LinearOrder T] {τ : E → NonemptyInterval T}

/-- `e'` includes `e` as a nonfinal part: `e` is part of `e'`, and the run time of `e` is a
nonfinal subinterval of that of `e'`. -/
def NonfinalPart (τ : E → NonemptyInterval T) (e e' : E) : Prop :=
  e ≤ e' ∧ (τ e).NonfinalSubinterval (τ e')

/-- `e` is in progress toward the event type `P` at `w` when in every best world of the
circumstantial base `circ e P` under the ordering source `ni e`, the propositions that `e` is not
interrupted, some event of type `P` includes `e` as a nonfinal part. -/
def InProgress (τ : E → NonemptyInterval T) (circ : E → (W → E → Prop) → ConversationalBackground W)
    (ni : E → ConversationalBackground W) (e : E)
    (P : W → E → Prop) (w : W) : Prop :=
  ∀ v ∈ (circ e P).bestWorlds (ni e) w, ∃ e', NonfinalPart τ e e' ∧ P v e'

/-- The progressive of `P` holds at the run times of the events in progress toward `P`. -/
def progressive (τ : E → NonemptyInterval T) (circ : E → (W → E → Prop) → ConversationalBackground
    W)
    (ni : E → ConversationalBackground W)
    (P : W → E → Prop) (w : W) : NonemptyInterval T → Prop :=
  runTimes τ fun e ↦ InProgress τ circ ni e P w

variable {circ : E → (W → E → Prop) → ConversationalBackground W} {ni : E → ConversationalBackground
    W} {e e' : E}
  {P : W → E → Prop} {w : W} {t : NonemptyInterval T}

theorem inProgress_iff :
    InProgress τ circ ni e P w ↔
      ∀ v ∈ (circ e P).bestWorlds (ni e) w, ∃ e', NonfinalPart τ e e' ∧ P v e' :=
  .rfl

theorem progressive_iff :
    progressive τ circ ni P w t ↔ ∃ e, τ e = t ∧ InProgress τ circ ni e P w := .rfl

theorem NonfinalPart.lt (h : NonfinalPart τ e e') : τ e < τ e' := h.2.lt

/-- Over a totally realistic modal base, an event in progress toward `P` is part of an actual
event of type `P`. -/
theorem InProgress.exists_of_isTotallyRealistic (hf : (circ e P).IsTotallyRealistic)
    (h : InProgress τ circ ni e P w) : ∃ e', NonfinalPart τ e e' ∧ P w e' :=
  h w (hf.bestWorlds_eq_singleton (ni e) w ▸ rfl)

/-- Over totally realistic modal bases the progressive entails the imperfective over the world of
evaluation alone. -/
theorem progressive_le_imperfective (hf : ∀ e, (circ e P).IsTotallyRealistic) :
    progressive τ circ ni P w ≤ imperfective τ (fun _ ↦ SetRel.id) P w := by
  intro t ht
  obtain ⟨e, rfl, he⟩ := progressive_iff.1 ht
  obtain ⟨e', he', hP⟩ := he.exists_of_isTotallyRealistic (hf e)
  rw [imperfective_id]
  exact unbounded_iff.2 ⟨e', he'.lt.le, hP⟩

end Aspect
