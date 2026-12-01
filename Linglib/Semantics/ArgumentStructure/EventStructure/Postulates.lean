module

public import Linglib.Semantics.ArgumentStructure.EventStructure.Position
public import Linglib.Logic.Modal.Definability

/-!
# Meaning postulates of roots

A root may entail more than the state it describes: that the state arises from a change, that
the change is caused, that the cause is of a given manner. This file states such an entailment
as a relation between the root and an event structure template. For a state predicate `p` and a
manner `Q`, the root *entails the template `t` at a state position `π`* when every `p`-state is
the state at `π` in some realization of `t`. Entailing the achievement `[BECOME [x ⟨STATE⟩]]` is
entailing a change, `p ≤ ◇[become.inv] ⊤`; entailing the causative of an achievement is entailing
a caused change, `p ≤ ◇[become.inv] (◇[cause.inv] ⊤)`; and entailing the accomplishment is
entailing a change that a `Q`-event causes. A root that entails a template at a position inside
a subterm entails the subterm, so a caused change is a change.

The postulate that the manner of a root is that of the cause of its change says more than that
the root entails the accomplishment, since it constrains every cause of the change. We state it
as a modal formula and relate it to the templates.

## Main definitions

* `Model.EntailsAt`: the state predicate `p` entails a template at a state position.
* `Model.EntailsMannerOfCause`: the change has a cause and every cause of it is a `Q`-event,
  `p ≤ ◇[become.inv] (◇[cause.inv] ⊤ ⊓ □[cause.inv] Q)`.

## Main results

* `Model.entailsAt_achievement_iff`, `Model.entailsAt_causedState_effector_iff`,
  `Model.entailsAt_causedState_act_iff`: what entailing each basic template says.
* `Model.EntailsAt.of_become`, `Model.EntailsAt.of_causing`, `Model.EntailsAt.of_caused`: a root
  that entails a template at a position inside a subterm entails the subterm there.
* `Model.entailsMannerOfCause_iff`: where a state arises from at most one change, `Q` is the
  manner of the cause of `p` iff `p` entails the causative of an achievement and every event
  that causes a change into a `p`-state is a `Q`-event.

## Implementation notes

* A template is realized with the trivial thematic relation on a one-element type of
  individuals, since the postulates constrain eventualities and not their participants.
* The postulates concern caused changes and are stated of `cause`, not of `causeState`.

## References

* [beavers-koontz-garboden-2020]
-/

@[expose] public section

namespace ArgumentStructure.EventStructure.Model

open ModalLogic Template
open scoped SetRel

universe u

variable {State Event : Type u} (M : Model State Event) (p : State → Prop) (Q : Event → Prop)
  {σ : Eventuality} {t : Template σ}

/-- `p` entails the template `t` at the state position `π`, with manner `Q`, when every `p`-state
is the state at `π` in some realization of `t`. -/
def EntailsAt (π : Position t .state) : Prop :=
  p ≤ denoteAt M (⊤ : Unit → Event → Prop) (fun _ ↦ p) Q π () ()

/-- `Q` is the manner of the cause of `p` when every `p`-state arises from a change that has a cause
and whose causes are all `Q`-events, as with √guillotine and √drown. -/
def EntailsMannerOfCause : Prop :=
  p ≤ ◇[M.become.inv] (◇[M.cause.inv] ⊤ ⊓ □[M.cause.inv] Q)

variable {M p Q}

/-! ### Entailing a template -/

theorem entailsAt_here : M.EntailsAt p Q (.here state) := fun _ hs ↦ denoteAt_here.2 hs

/-- A root entails the achievement iff each of its states arises from a change. -/
theorem entailsAt_achievement_iff :
    M.EntailsAt p Q (t := achievement) (.become (.here state)) ↔ p ≤ ◇[M.become.inv] ⊤ := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨e, _, he, hr, _⟩ := h s hs
    exact ⟨e, hr ▸ he, trivial⟩
  · obtain ⟨e, he, _⟩ := h s hs
    exact ⟨e, s, he, rfl, hs⟩

/-- A root entails the causative of an achievement iff each of its states arises from a change
that some event causes. -/
theorem entailsAt_causedState_effector_iff :
    M.EntailsAt p Q (.causedState effector) ↔ p ≤ ◇[M.become.inv] (◇[M.cause.inv] ⊤) := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨v, _, u, hvu, _, hus, hr, _⟩ := h s hs
    exact ⟨u, hr ▸ hus, v, hvu, trivial⟩
  · obtain ⟨u, hus, v, hvu, _⟩ := h s hs
    exact ⟨v, trivial, u, hvu, s, hus, rfl, hs⟩

/-- A root entails the accomplishment iff each of its states arises from a change that an event
of its manner causes. -/
theorem entailsAt_causedState_act_iff :
    M.EntailsAt p Q (.causedState act) ↔ p ≤ ◇[M.become.inv] (◇[M.cause.inv] Q) := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨v, ⟨_, hQ⟩, u, hvu, _, hus, hr, _⟩ := h s hs
    exact ⟨u, hr ▸ hus, v, hvu, hQ⟩
  · obtain ⟨u, hus, v, hvu, hQ⟩ := h s hs
    exact ⟨v, ⟨trivial, hQ⟩, u, hvu, s, hus, rfl, hs⟩

theorem EntailsAt.of_become {t : Template .state} {π : Position t .state}
    (h : M.EntailsAt p Q (.become π)) : M.EntailsAt p Q π :=
  h.trans (denoteAt_become_le π)

theorem EntailsAt.of_causing {c : Template .event} {e : Template σ} {π : Position c .state}
    (h : M.EntailsAt p Q (.causing (e := e) π)) : M.EntailsAt p Q π :=
  h.trans (denoteAt_causing_le π)

/-- A root that entails a causative at a position in its caused subevent entails the caused
subevent there: a caused change is a change. -/
theorem EntailsAt.of_caused {c : Template .event} {e : Template σ} {π : Position e .state}
    (h : M.EntailsAt p Q (.caused (c := c) π)) : M.EntailsAt p Q π :=
  h.trans (denoteAt_caused_le π)

/-- A root that entails the accomplishment entails the causative of an achievement. -/
theorem EntailsAt.causedState_effector (h : M.EntailsAt p Q (.causedState act)) :
    M.EntailsAt p Q (.causedState effector) :=
  entailsAt_causedState_effector_iff.2 <|
    (entailsAt_causedState_act_iff.1 h).trans (diamond_mono _ (diamond_mono _ le_top))

/-! ### The manner of the cause -/

/-- If `Q` is the manner of the cause of `p`, then `p` entails the accomplishment. -/
theorem EntailsMannerOfCause.entailsAt (h : M.EntailsMannerOfCause p Q) :
    M.EntailsAt p Q (.causedState act) :=
  entailsAt_causedState_act_iff.2 <|
    h.trans <| diamond_mono _ fun _ ⟨⟨v, hv, _⟩, hQ⟩ ↦ ⟨v, hv, hQ v hv⟩

/-- If `Q` is the manner of the cause of `p` and a state arises from at most one change, every event
that causes a change into a `p`-state is a `Q`-event. -/
theorem EntailsMannerOfCause.diamond_cause_diamond_become_le (h : M.EntailsMannerOfCause p Q)
    (hM : ∀ s ⦃e⦄, e ~[M.become] s → ∀ ⦃e'⦄, e' ~[M.become] s → e = e') :
    ◇[M.cause] (◇[M.become] p) ≤ Q :=
  (diamond_box_gc M.cause _ _).2 <| (diamond_box_gc M.become _ _).2 <| h.trans <|
    (diamond_mono _ inf_le_right).trans (diamond_le_box_iff.2 hM _)

/-- If `p` entails the causative of an achievement and every event that causes a change into a
`p`-state is a `Q`-event, then `Q` is the manner of the cause of `p`. -/
theorem EntailsAt.entailsMannerOfCause (h : M.EntailsAt p Q (.causedState effector))
    (hQ : ◇[M.cause] (◇[M.become] p) ≤ Q) : M.EntailsMannerOfCause p Q :=
  fun s hs ↦ let ⟨e, he, hc⟩ := entailsAt_causedState_effector_iff.1 h s hs
    ⟨e, he, hc, fun v hv ↦ hQ v ⟨e, hv, s, he, hs⟩⟩

/-- Where a state arises from at most one change, `Q` is the manner of the cause of `p` iff `p`
entails the causative of an achievement and every event that causes a change into a `p`-state is
a `Q`-event. -/
theorem entailsMannerOfCause_iff
    (hM : ∀ s ⦃e⦄, e ~[M.become] s → ∀ ⦃e'⦄, e' ~[M.become] s → e = e') :
    M.EntailsMannerOfCause p Q ↔
      M.EntailsAt p Q (.causedState effector) ∧ ◇[M.cause] (◇[M.become] p) ≤ Q :=
  ⟨fun h ↦ ⟨h.entailsAt.causedState_effector, h.diamond_cause_diamond_become_le hM⟩,
    fun h ↦ h.1.entailsMannerOfCause h.2⟩

end ArgumentStructure.EventStructure.Model
