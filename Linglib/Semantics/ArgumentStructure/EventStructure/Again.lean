module

public import Linglib.Semantics.ArgumentStructure.EventStructure.Postulates
public import Linglib.Semantics.Presupposition.Again

/-!
# *Again* at a position of an event structure template

A template describes several eventualities, and *again* may modify any of them. This file
defines the reading of a template with *again* attached at a position: the template is realized,
and the eventuality at the position follows an earlier one of which the subterm at the position
holds. For the causative of a change of state, *Mary flattened the rug again*, the attachment at
the state gives the restitutive reading, that the rug had been flat, the attachment at the
change the reading that it had flattened, and the attachment at the root the reading that Mary
had flattened it.

Each eventuality sort has a relation of an eventuality to the earlier ones. Where an earlier
event gives rise to an earlier state and causes an earlier eventuality, the attachment at the
root entails the attachment at every position. In the other direction the readings differ by
what the subterm leaves out: an earlier state need not have arisen from a change. A root may
entail a template, and then *again* of the root presupposes an earlier realization of that
template; where every state of the root arises from a change, the attachment at the state of a
change entails the attachment at the change.

## Main definitions

* `Template.againAt`: the reading of a template with *again* attached at a position.

## Main results

* `Template.againAt_become`, `Template.againAt_causing`, `Template.againAt_caused`: the reading
  at a position inside a subterm is the template with the reading of the subterm in its place.
* `Template.againAt_here_le`: the attachment at the root entails the attachment at each position.
* `Template.againAt_caused_here_le_causedState`: in the causative of a change of state, the
  attachment at the change entails the attachment at the state.
* `Model.EntailsAt.diamond_of_again_ne_undefined`: *again* of a root that entails a template
  presupposes an earlier realization of the template.
* `Template.againAt_become_here_le_here`: for a root whose states arise from a change, the
  attachment at the state of a change entails the attachment at the change.

## Implementation notes

* `againAt` is the proposition that the reading is true. How the presupposition of *again*
  projects through the existential closure of the eventualities below the root is left open.
* The relations of an eventuality to the earlier ones are a parameter, one for each sort, and
  the conditions that tie them to `become` and to causation are hypotheses of the theorems that
  need them.

## References

* [beavers-koontz-garboden-2020]
* [von-stechow-1996]
-/

@[expose] public section

namespace ArgumentStructure.EventStructure

open ModalLogic Presupposition
open scoped SetRel

universe u

variable {Entity : Type*} {State Event : Type u} (M : Model State Event)
  (θ : Entity → Event → Prop) (P : Entity → State → Prop) (Q : Event → Prop)
  (R : (τ : Eventuality) → SetRel (τ.Carrier State Event) (τ.Carrier State Event))

namespace Template

variable {σ τ : Eventuality} {t : Template σ} {y x : Entity}

/-- `againAt M θ P Q R p y x r` holds when `r` is the eventuality of a realization of the template
in which *again* is true of the subterm at `p` and the eventuality at `p`, along the relation
`R τ` of an eventuality to the earlier ones. -/
def againAt (p : Position t τ) (y x : Entity) (r : σ.Carrier State Event) : Prop :=
  ∃ w, Realizes M θ P Q p y x r w ∧
    again (R τ) (p.subterm.denote M θ P Q (p.actor y x) x) w = .true

variable {M θ P Q R}

theorem againAt_iff {p : Position t τ} {r : σ.Carrier State Event} :
    againAt M θ P Q R p y x r ↔ ∃ w, Realizes M θ P Q p y x r w ∧
      ◇[R τ] (p.subterm.denote M θ P Q (p.actor y x) x) w :=
  exists_congr fun _ ↦ and_congr_right fun h ↦ by
    rw [again_eq_true_iff, and_iff_left (h.denote_subterm p)]

@[simp] theorem againAt_here {r : σ.Carrier State Event} :
    againAt M θ P Q R (.here t) y x r ↔ again (R σ) (t.denote M θ P Q y x) r = .true :=
  ⟨fun ⟨_, ⟨hr, _⟩, h⟩ ↦ hr ▸ h, fun h ↦ ⟨r, ⟨rfl, (again_eq_true_iff.1 h).2⟩, h⟩⟩

theorem againAt_become {t : Template .state} {π : Position t τ} {e : Event} :
    againAt M θ P Q R (.become π) y x e ↔ ◇[M.become] (againAt M θ P Q R π y x) e :=
  ⟨fun ⟨w, ⟨s, hs, hr⟩, h⟩ ↦ ⟨s, hs, w, hr, h⟩, fun ⟨s, hs, w, hr, h⟩ ↦ ⟨w, ⟨s, hs, hr⟩, h⟩⟩

theorem againAt_causing {c : Template .event} {e : Template σ} {π : Position c τ} {v : Event} :
    againAt M θ P Q R (.causing (e := e) π) y x v ↔
      againAt M θ P Q R π y x v ∧ ◇[M.causeInto σ] (e.denote M θ P Q x x) v :=
  ⟨fun ⟨w, ⟨hr, hd⟩, h⟩ ↦ ⟨⟨w, hr, h⟩, hd⟩, fun ⟨⟨w, hr, h⟩, hd⟩ ↦ ⟨w, ⟨hr, hd⟩, h⟩⟩

theorem againAt_caused {c : Template .event} {e : Template σ} {π : Position e τ} {v : Event} :
    againAt M θ P Q R (.caused (c := c) π) y x v ↔
      c.denote M θ P Q y x v ∧ ◇[M.causeInto σ] (againAt M θ P Q R π x x) v :=
  ⟨fun ⟨w, ⟨hc, u, hu, hr⟩, h⟩ ↦ ⟨hc, u, hu, w, hr, h⟩,
    fun ⟨hc, u, hu, w, hr, h⟩ ↦ ⟨w, ⟨hc, u, hu, hr⟩, h⟩⟩

/-- A template with *again* at a position entails the template. -/
theorem againAt_le_denote (p : Position t τ) :
    againAt M θ P Q R p y x ≤ t.denote M θ P Q y x :=
  fun _ ⟨_, h, _⟩ ↦ h.denote p

/-! ### The hierarchy of the readings -/

theorem againAt_here_become_le {t : Template .state}
    (hb : ∀ ⦃e e' : Event⦄ ⦃s s' : State⦄, e ~[R .event] e' → e ~[M.become] s →
      e' ~[M.become] s' → s ~[R .state] s') :
    againAt M θ P Q R (.here (become t)) y x ≤ againAt M θ P Q R (.become (.here t)) y x := by
  intro e h
  obtain ⟨⟨e', hee', s', hs', hd'⟩, s, hs, hd⟩ := again_eq_true_iff.1 (againAt_here.1 h)
  exact againAt_become.2
    ⟨s, hs, againAt_here.2 (again_eq_true_iff.2 ⟨⟨s', hb hee' hs hs', hd'⟩, hd⟩)⟩

/-- Where the state an earlier event gives rise to is earlier, and so is the eventuality it
causes, *again* at the root of a template entails *again* at each of its positions. -/
theorem againAt_here_le
    (hb : ∀ ⦃e e' : Event⦄ ⦃s s' : State⦄, e ~[R .event] e' → e ~[M.become] s →
      e' ~[M.become] s' → s ~[R .state] s')
    (hc : ∀ (τ : Eventuality) ⦃v v' : Event⦄ ⦃u u' : τ.Carrier State Event⦄, v ~[R .event] v' →
      v ~[M.causeInto τ] u → v' ~[M.causeInto τ] u' → u ~[R τ] u')
    (p : Position t τ) :
    againAt M θ P Q R (.here t) y x ≤ againAt M θ P Q R p y x := by
  intro r h
  induction p generalizing y x with
  | here t => exact h
  | become π ih =>
    obtain ⟨s, hs, h⟩ := againAt_become.1 (againAt_here_become_le hb r h)
    exact againAt_become.2 ⟨s, hs, ih s h⟩
  | causing π ih =>
    obtain ⟨⟨v', hvv', hd', _⟩, hd, he⟩ := again_eq_true_iff.1 (againAt_here.1 h)
    exact againAt_causing.2
      ⟨ih r (againAt_here.2 (again_eq_true_iff.2 ⟨⟨v', hvv', hd'⟩, hd⟩)), he⟩
  | caused π ih =>
    obtain ⟨⟨v', hvv', _, u', hu', hd'⟩, hd, u, hu, he⟩ :=
      again_eq_true_iff.1 (againAt_here.1 h)
    exact againAt_caused.2
      ⟨hd, u, hu, ih u (againAt_here.2 (again_eq_true_iff.2 ⟨⟨u', hc _ hvv' hu hu', hd'⟩, he⟩))⟩

/-- In the causative of a change of state, *again* at the change entails *again* at the state:
if the change had happened before then the state had held before. -/
theorem againAt_caused_here_le_causedState {c : Template .event}
    (hb : ∀ ⦃e e' : Event⦄ ⦃s s' : State⦄, e ~[R .event] e' → e ~[M.become] s →
      e' ~[M.become] s' → s ~[R .state] s') :
    againAt M θ P Q R (.caused (c := c) (.here achievement)) y x ≤
      againAt M θ P Q R (.causedState c) y x :=
  fun _ h ↦ againAt_caused.2 <|
    (againAt_caused.1 h).imp_right (diamond_mono _ (againAt_here_become_le hb) _)

/-- For a root whose states arise from a change, *again* at the state of a change entails *again*
at the change, where a state that arises earlier arises from an earlier change. -/
theorem againAt_become_here_le_here (hP : P x ≤ ◇[M.become.inv] ⊤)
    (hb : ∀ ⦃e e' : Event⦄ ⦃s s' : State⦄, s ~[R .state] s' → e ~[M.become] s →
      e' ~[M.become] s' → e ~[R .event] e') :
    againAt M θ P Q R (.become (.here state)) y x ≤
      againAt M θ P Q R (.here achievement) y x := by
  intro e h
  obtain ⟨s, hs, h⟩ := againAt_become.1 h
  obtain ⟨⟨s', hss', hd'⟩, hd⟩ := again_eq_true_iff.1 (againAt_here.1 h)
  obtain ⟨e', he', -⟩ := hP s' hd'
  exact againAt_here.2 (again_eq_true_iff.2 ⟨⟨e', hb hss' hs he', s', he', hd'⟩, s, hs, hd⟩)

end Template

/-- *Again* of a root that entails a template at a position presupposes an earlier state that is
the state at that position in a realization of the template. -/
theorem Model.EntailsAt.diamond_of_again_ne_undefined {p : State → Prop} {σ : Eventuality}
    {t : Template σ}
    {π : Template.Position t .state} {S : SetRel State State} {s : State}
    (h : M.EntailsAt p Q π) (hs : again S p s ≠ .undefined) :
    ◇[S] (Template.denoteAt M (⊤ : Unit → Event → Prop) (fun _ ↦ p) Q π () ()) s :=
  diamond_mono S h s (again_ne_undefined_iff.1 hs)

end ArgumentStructure.EventStructure
