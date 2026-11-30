module

public import Linglib.Semantics.ArgumentStructure.EventStructure.Model
public import Linglib.Logic.Modal.Definability

/-!
# Meaning postulates of roots

This file defines the entailments that the predicates of a root may carry in a model of the
event-structure primitives, the meaning postulates of [beavers-koontz-garboden-2020]. They are
stated for a state predicate `p` and a manner predicate `Q`.

## Main definitions

* `Model.EntailsChange`: every `p`-state arises from a change, `p ≤ ◇[become.inv] ⊤`.
* `Model.EntailsCause`: that change has a cause, `p ≤ ◇[become.inv] (◇[cause.inv] ⊤)`.
* `Model.EntailsMannerOfCause`: the change has a cause and every cause of it is a `Q`-event,
  `p ≤ ◇[become.inv] (◇[cause.inv] ⊤ ⊓ □[cause.inv] Q)`.

## Main results

* `Model.entailsMannerOfCause_iff`: where a state arises from at most one change, `Q` is the
  manner of the cause of `p` iff `p` entails a cause and every event that causes a change into a
  `p`-state is a `Q`-event.

## Implementation notes

The postulates concern caused changes and are stated of `cause`, not of `causeState`.

## References

* [beavers-koontz-garboden-2020]
-/

@[expose] public section

namespace ArgumentStructure.EventStructure.Model

open ModalLogic
open scoped SetRel

variable {State Event : Type*} (M : Model State Event) (p : State → Prop)
  (Q : Event → Prop)

/-- `p` entails change when every `p`-state arises from a change. -/
def EntailsChange : Prop := p ≤ ◇[M.become.inv] ⊤

/-- `p` entails a cause when every `p`-state arises from a change that some event causes. -/
def EntailsCause : Prop := p ≤ ◇[M.become.inv] (◇[M.cause.inv] ⊤)

/-- `Q` is the manner of the cause of `p` when every `p`-state arises from a change that has a cause
and whose causes are all `Q`-events, as with √guillotine and √drown. -/
def EntailsMannerOfCause : Prop :=
  p ≤ ◇[M.become.inv] (◇[M.cause.inv] ⊤ ⊓ □[M.cause.inv] Q)

variable {M p Q}

theorem EntailsCause.entailsChange (h : M.EntailsCause p) : M.EntailsChange p :=
  h.trans (diamond_mono _ le_top)

theorem EntailsMannerOfCause.entailsCause (h : M.EntailsMannerOfCause p Q) : M.EntailsCause p :=
  h.trans (diamond_mono _ inf_le_left)

/-- If `Q` is the manner of the cause of `p`, every `p`-state arises from a change that a `Q`-event
causes. -/
theorem EntailsMannerOfCause.le_diamond_inv_diamond_inv (h : M.EntailsMannerOfCause p Q) :
    p ≤ ◇[M.become.inv] (◇[M.cause.inv] Q) :=
  h.trans <| diamond_mono _ fun _ ⟨⟨v, hv, _⟩, hQ⟩ ↦ ⟨v, hv, hQ v hv⟩

/-- If `Q` is the manner of the cause of `p` and a state arises from at most one change, every event
that causes a change into a `p`-state is a `Q`-event. -/
theorem EntailsMannerOfCause.diamond_cause_diamond_become_le (h : M.EntailsMannerOfCause p Q)
    (hM : ∀ s ⦃e⦄, e ~[M.become] s → ∀ ⦃e'⦄, e' ~[M.become] s → e = e') :
    ◇[M.cause] (◇[M.become] p) ≤ Q :=
  (diamond_box_gc M.cause _ _).2 <| (diamond_box_gc M.become _ _).2 <| h.trans <|
    (diamond_mono _ inf_le_right).trans (diamond_le_box_iff.2 hM _)

/-- If `p` entails a cause and every event that causes a change into a `p`-state is a `Q`-event,
then `Q` is the manner of the cause of `p`. -/
theorem EntailsCause.entailsMannerOfCause (h : M.EntailsCause p)
    (hQ : ◇[M.cause] (◇[M.become] p) ≤ Q) : M.EntailsMannerOfCause p Q :=
  fun s hs ↦ let ⟨e, he, hc⟩ := h s hs; ⟨e, he, hc, fun v hv ↦ hQ v ⟨e, hv, s, he, hs⟩⟩

/-- Where a state arises from at most one change, `Q` is the manner of the cause of `p` iff `p`
entails a cause and every event that causes a change into a `p`-state is a `Q`-event. -/
theorem entailsMannerOfCause_iff
    (hM : ∀ s ⦃e⦄, e ~[M.become] s → ∀ ⦃e'⦄, e' ~[M.become] s → e = e') :
    M.EntailsMannerOfCause p Q ↔ M.EntailsCause p ∧ ◇[M.cause] (◇[M.become] p) ≤ Q :=
  ⟨fun h ↦ ⟨h.entailsCause, h.diamond_cause_diamond_become_le hM⟩,
    fun h ↦ h.1.entailsMannerOfCause h.2⟩

end ArgumentStructure.EventStructure.Model
