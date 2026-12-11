module

public import Linglib.Semantics.ArgumentStructure.EventStructure.Postulates
public import Linglib.Semantics.Presupposition.Again

/-!
# *Again* at a position of an event structure template

A template describes several eventualities, and *again* may modify any of them. This file
defines the reading of a template with *again* attached at a position: the template is realized,
and the eventuality at the position follows an earlier one of which the subterm at the position
holds. The reading is possibility, along the realization relation of the position, of *again* of
the subterm. For the causative of a change of state, *Mary flattened the rug again*, the attachment at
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
* `Template.againAt_eq`: the reading asserts the subterm of the eventuality at the position and
  of an earlier one.
* `Template.inv_realization_comp_comp_subset`: where `become` and causation carry an earlier
  event to an earlier eventuality, so does the realization relation of each position.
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
* The relations of an eventuality to the earlier ones are a parameter, one for each sort. That a
  relation `T` of the model carries an earlier event to an earlier eventuality is the inclusion
  `T.inv ○ R .event ○ T ⊆ R τ`, a hypothesis of the theorems that need it.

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

/-- `againAt M θ P Q R p y x` holds of the eventuality of a realization of the template in which
*again* is true of the subterm at `p` and the eventuality at `p`, along the relation `R τ` of an
eventuality to the earlier ones. It is possibility along the realization relation of `p`. -/
def againAt (p : Position t τ) (y x : Entity) : σ.Carrier State Event → Prop :=
  ◇[realization M θ P Q p y x] fun w ↦
    again (R τ) (p.subterm.denote M θ P Q (p.actor y x) x) w = .true

variable {M θ P Q R}

theorem againAt_eq (p : Position t τ) :
    againAt M θ P Q R p y x = ◇[realization M θ P Q p y x]
      (p.subterm.denote M θ P Q (p.actor y x) x ⊓
        ◇[R τ] (p.subterm.denote M θ P Q (p.actor y x) x)) :=
  funext fun _ ↦ propext <| exists_congr fun _ ↦ and_congr_right fun _ ↦
    again_eq_true_iff.trans and_comm

@[simp] theorem againAt_here {r : σ.Carrier State Event} :
    againAt M θ P Q R (.here t) y x r ↔ again (R σ) (t.denote M θ P Q y x) r = .true :=
  ⟨fun ⟨_, ⟨hr, _⟩, h⟩ ↦ hr ▸ h, fun h ↦ ⟨r, ⟨rfl, (again_eq_true_iff.1 h).2⟩, h⟩⟩

theorem againAt_become {t : Template .state} (π : Position t τ) :
    againAt M θ P Q R (.become π) y x = ◇[M.become] (againAt M θ P Q R π y x) :=
  diamond_comp _ _ _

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
  fun _ ⟨_, h, _⟩ ↦ denote_of_realization p h

/-! ### The hierarchy of the readings -/

/-- Where `become` and causation carry an earlier event to an earlier eventuality, so does the
realization relation of each position. -/
theorem inv_realization_comp_comp_subset
    (hb : M.become.inv ○ R .event ○ M.become ⊆ R .state)
    (hc : ∀ τ, (M.causeInto τ).inv ○ R .event ○ M.causeInto τ ⊆ R τ) (p : Position t τ) :
    (realization M θ P Q p y x).inv ○ R σ ○ realization M θ P Q p y x ⊆ R τ := by
  induction p generalizing y x with
  | here t =>
    rintro ⟨_, _⟩ ⟨_, ⟨_, ⟨h₁, _⟩, h⟩, h₂, _⟩
    dsimp only at h₁ h₂
    subst h₁ h₂
    exact h
  | become π ih =>
    rintro ⟨_, _⟩ ⟨e', ⟨e, ⟨s, hs, hw⟩, he⟩, s', hs', hw'⟩
    exact ih ⟨s', ⟨s, hw, hb ⟨e', ⟨e, hs, he⟩, hs'⟩⟩, hw'⟩
  | causing π ih =>
    rintro ⟨_, _⟩ ⟨v', ⟨v, ⟨hw, _⟩, hv⟩, hw', _⟩
    exact ih ⟨v', ⟨v, hw, hv⟩, hw'⟩
  | caused π ih =>
    rintro ⟨_, _⟩ ⟨v', ⟨v, ⟨_, u, hu, hw⟩, hv⟩, _, u', hu', hw'⟩
    exact ih ⟨u', ⟨u, hw, hc _ ⟨v', ⟨v, hu, hv⟩, hu'⟩⟩, hw'⟩

/-- Where the state an earlier event gives rise to is earlier, and so is the eventuality it
causes, *again* at the root of a template entails *again* at each of its positions. -/
theorem againAt_here_le
    (hb : M.become.inv ○ R .event ○ M.become ⊆ R .state)
    (hc : ∀ τ, (M.causeInto τ).inv ○ R .event ○ M.causeInto τ ⊆ R τ) (p : Position t τ) :
    againAt M θ P Q R (.here t) y x ≤ againAt M θ P Q R p y x := by
  intro r h
  rw [againAt_here, again_eq_true_iff, denote_eq_diamond_realization p] at h
  rw [againAt_eq]
  exact diamond_inf_diamond_diamond_le (inv_realization_comp_comp_subset hb hc p) _ _ r h.symm

theorem againAt_here_become_le {t : Template .state}
    (hb : M.become.inv ○ R .event ○ M.become ⊆ R .state) :
    againAt M θ P Q R (.here (become t)) y x ≤ againAt M θ P Q R (.become (.here t)) y x := by
  intro e h
  rw [againAt_become]
  obtain ⟨s, hs, hd, hd'⟩ := diamond_inf_diamond_diamond_le hb _ _ e
    (again_eq_true_iff.1 (againAt_here.1 h)).symm
  exact ⟨s, hs, againAt_here.2 (again_eq_true_iff.2 ⟨hd', hd⟩)⟩

/-- In the causative of a change of state, *again* at the change entails *again* at the state:
if the change had happened before then the state had held before. -/
theorem againAt_caused_here_le_causedState {c : Template .event}
    (hb : M.become.inv ○ R .event ○ M.become ⊆ R .state) :
    againAt M θ P Q R (.caused (c := c) (.here achievement)) y x ≤
      againAt M θ P Q R (.causedState c) y x :=
  fun _ h ↦ againAt_caused.2 <| (againAt_caused.1 h).imp_right <|
    diamond_mono _ (againAt_here_become_le hb) _

/-- For a root whose states arise from a change, *again* at the state of a change entails *again*
at the change, where a state that arises earlier arises from an earlier change. -/
theorem againAt_become_here_le_here (hP : P x ≤ ◇[M.become.inv] ⊤)
    (hb : M.become ○ R .state ○ M.become.inv ⊆ R .event) :
    againAt M θ P Q R (.become (.here state)) y x ≤
      againAt M θ P Q R (.here achievement) y x := by
  intro e h
  rw [againAt_become] at h
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨⟨s', hss', hd'⟩, hd⟩ := again_eq_true_iff.1 (againAt_here.1 h)
  obtain ⟨e', he', -⟩ := hP s' hd'
  exact againAt_here.2 (again_eq_true_iff.2
    ⟨⟨e', hb ⟨s', ⟨s, hs, hss'⟩, he'⟩, s', he', hd'⟩, s, hs, hd⟩)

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
