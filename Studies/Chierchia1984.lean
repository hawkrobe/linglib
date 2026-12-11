module

public import Linglib.Semantics.ArgumentStructure.Relation.Control
public import Linglib.Syntax.Category.Verb.Diathesis.Denotation
public import Linglib.Semantics.Modality.ConversationalBackground.Necessity
public import Linglib.Semantics.Modality.ForceFlavor
public import Linglib.Languages.English.Verbs.Inventory
public import Linglib.Data.Examples.Chierchia1984
public import Linglib.Syntax.Voice.Apply
public import Mathlib.Data.PFun

/-!
# Chierchia (1984): Topics in the syntax and semantics of infinitives and gerunds

This file formalizes the theory of control in [chierchia-1984].

In this theory an infinitive or gerund denotes a property. A verb that takes one denotes a
relation `α : (E → Set W) → X → Set W` between a property and the verb's other arguments `X`.
Control is an entailment of that relation, stated by the *Control Principle*.

The principle has three parameters.

* A *role* `θ : X →. E` is a partial function. It picks out the controller among the arguments.
* A *force* `q` is necessity or possibility.
* The *necessities* `N x w` form a filter of propositions, for each choice of arguments `x` and
  each world `w`. In the source these are the propositions that follow from a conversational
  background of [kratzer-1981], `(a x).simpleNecessity w`. For *try* the background holds what
  the subject aims at. For *force* it holds what the subject imposes on the object.

We define `ControlPrinciple α θ q N` as

`w ∈ α P x ↔ ∃ e ∈ θ x, w ∈ q.claim (N x) (P e)`.

So `α P x` holds at `w` exactly when the controller exists and has the property `P` as a
necessity, or as a possibility, at `w`. Equivalently, `α = atRole θ fun φ x ↦ q.claim (N x) φ`.

We show that a relation obeying the principle holds only of arguments that include a controller.
It is controlled at `θ`, and it is raising at a position over what `N` reads of the arguments.

Two results concern the force. Suppose `α` and `β` obey the principle with dual forces and the
same role and necessities, as *force* and *allow* do. Then `(α P x)ᶜ = β (fun e ↦ (P e)ᶜ) x`
whenever a controller exists. Suppose `α` obeys the principle with necessity over a
conversational background. Then `α P x ⊆ P e` for all `P` exactly when the background is
realistic.

Passive and detransitivization remove an argument of a relation and existentially quantify it.
We write the result as `mapArgs σ α`, where `σ` forgets the removed argument. We show that if
`mapArgs σ α` obeys the principle with a role that is nowhere defined, then `α = ⊥`. So a verb
whose subject controls has no passive, and a verb whose object controls has no intransitive use.
If only `α` obeys the principle, then `mapArgs σ α P y` holds exactly when some value of the
removed argument is a controller with the property. This is the case of *it was decided to
leave*.
The source states the principle in two versions, one required of a verb and of its passive and
other transforms, and one required of the verb only, and takes the choice between them to
separate obligatory control from the control of verbs like *decide*. The two results are the two
versions.

For a diathesis `d` of a verb with relation `R`, the hypothesis of the first result is computed.
If `d` leaves participant `i` at no slot and `d.denote R` obeys the principle with the role of
`i`, then `R = ⊥`. We define `closedPassive d` as the short passive of `d` with the participants
at unexpressed positions unlinked. For every diathesis of an English verb whose controller is not
its object, `closedPassive d` leaves the controller at no slot, so the result applies.

In the other direction, if `R` obeys the principle with a participant as controller and `d` puts
that participant at a slot, then `d.denote R` obeys it with the entity at that slot as
controller, provided the necessities are the same at related tuples. For every diathesis of an
English verb whose controller is its object, `closedPassive d` keeps the controller at a slot, so
this applies.

We also show that in the entries of the English verbs, a participant that controls in one
diathesis controls in every diathesis of that verb with a nonfinite clausal complement, except in
a raising diathesis such as that of *begin*.

The source's judgments on passives and on verbs with an argument left unexpressed are the examples
of its data. We define `closedDetransitive d` as `d` with its object left implicit and unlinked. An
example is modelled when its predicate has an English entry with a nonfinite control diathesis to
which the example's construction applies, and the source assigns the example control. On those
examples a sentence is out exactly when its construction leaves the controller at no slot and the
source assigns it obligatory control: the passives of *try* and *promise* and the intransitive use
of *persuade* are out, the intransitive use of *promise* is not. Whether the controller is left at
no slot does not determine the judgment by itself: the passives of *try* and *decide* both leave it
at no slot, and only the first is out. That is the source's division between obligatory and
semi-obligatory control.

## Implementation notes

* `ControlPrinciple` is a predicate on a bare relation, like `ArgumentStructure.IsControlledAt`.
  We do not bundle a relation with its role and necessities, because one relation can obey the
  principle while its passive does not.
* The source states the principle for simple necessity and simple possibility over one
  conversational background. We state it for any family of filters `N`. Simple necessity is the
  case `N x = (a x).simpleNecessity`.
* When `θ x` is undefined, the right side of the principle is false. In the source it is
  undefined.
* In the source a role is one partial function on all tuples of a relation and its arguments.
  Here each relation has its own role `θ : X →. E`.

## TODO

* The source requires the controller to be adjacent to the property in function-argument
  structure, and fills in the role from a hierarchy of thematic roles. Neither is formalized.
  The entries of the English control verbs record no entailment profiles to read a role from.
* The source defines a role for arguments that have no thematic role, and uses it to relate
  expletive subjects to referential opacity. This is not formalized.
* The examples with *consider*, *accuse*, *strike* ... *as*, *signal*, *recommend* and *tough*
  are not modelled: the English inventory has no entry for them. Nor are the examples with
  *teach* and an infinitive, or *paint* and a resultative adjective, whose entries record no
  such frame.
* `closedPassive` is the short passive. The long passive, with the agent in an adpositional
  phrase, is not formalized.

## References

* [chierchia-1984]
* [kratzer-1981]
-/

@[expose] public section

namespace Chierchia1984

open Modality ArgumentStructure Filter Function

variable {E W X Y : Type*}

/-! ### The Control Principle -/

/-- (60): the Control Principle. The relation `α P x` holds at `w` exactly when the controller
`θ x` exists and has the property `P` as a necessity, or as a possibility, of `N x w`. -/
def ControlPrinciple (α : (E → Set W) → X → Set W) (θ : X →. E) (q : QuantificationalForce)
    (N : X → W → Filter W) : Prop :=
  ∀ P x w, w ∈ α P x ↔ ∃ e ∈ θ x, w ∈ q.claim (N x) (P e)

variable {α β : (E → Set W) → X → Set W} {θ : X →. E} {q : QuantificationalForce}
  {N : X → W → Filter W} {P : E → Set W} {x : X} {w : W} {e : E}

theorem controlPrinciple_iff :
    ControlPrinciple α θ q N ↔ α = atRole θ fun φ x ↦ q.claim (N x) φ :=
  ⟨fun h ↦ funext₂ fun P x ↦ Set.ext fun w ↦
      (h P x w).trans (mem_atRole (S := fun φ x ↦ q.claim (N x) φ)).symm,
    fun h _ _ _ ↦ by rw [h]; exact mem_atRole⟩

namespace ControlPrinciple

theorem eq_atRole (h : ControlPrinciple α θ q N) : α = atRole θ fun φ x ↦ q.claim (N x) φ :=
  controlPrinciple_iff.1 h

-- (17e)
theorem mem_dom (h : ControlPrinciple α θ q N) (hw : w ∈ α P x) : x ∈ θ.Dom :=
  let ⟨e, he, _⟩ := (h P x w).1 hw
  Part.dom_iff_mem.2 ⟨e, he⟩

theorem eq_claim (h : ControlPrinciple α θ q N) (he : e ∈ θ x) (P : E → Set W) :
    α P x = q.claim (N x) (P e) := by
  rw [h.eq_atRole, atRole_apply_of_mem he]

theorem isControlledAt (h : ControlPrinciple α θ q N) : IsControlledAt α θ :=
  h.eq_atRole ▸ isControlledAt_atRole θ _

-- (118c)
theorem isRaisingAt {Z : Type*} {c : X → E} {π : X → Z} {N : Z → W → Filter W}
    (h : ControlPrinciple α (c : X →. E) q fun x ↦ N (π x)) : IsRaisingAt α c π :=
  h.eq_atRole ▸ isRaisingAt_atRole c (fun φ z ↦ q.claim (N z) φ) π

/-! ### Modal frames -/

theorem compl_eq_dual (h : ControlPrinciple α θ q N) (h' : ControlPrinciple β θ q.dual N)
    (hx : x ∈ θ.Dom) (P : E → Set W) : (α P x)ᶜ = β (fun e ↦ (P e)ᶜ) x := by
  obtain ⟨e, he⟩ := Part.dom_iff_mem.1 hx
  rw [h.eq_claim he, h'.eq_claim he, QuantificationalForce.compl_claim]

-- (45)
theorem disjoint_dual (h : ControlPrinciple α θ q N) (h' : ControlPrinciple β θ q.dual N)
    (P : E → Set W) (x : X) : Disjoint (α P x) (β (fun e ↦ (P e)ᶜ) x) :=
  Set.disjoint_left.2 fun _ hw hw' ↦ (h.compl_eq_dual h' (h.mem_dom hw) P).ge hw' hw

-- (34)
theorem subset_iff_pure_le (h : ControlPrinciple α θ .universal N) (he : e ∈ θ x) :
    (∀ P, α P x ⊆ P e) ↔ ∀ w, pure w ≤ N x w := by
  simp only [h.eq_claim he, pure_le_iff]
  exact ⟨fun hf w s hs ↦ hf (fun _ ↦ s) hs, fun hT P w hw ↦ hT w _ hw⟩

/-- A relation that obeys the principle with necessity over a conversational background is
factive exactly when the background is realistic. -/
theorem subset_iff_isRealistic {a : X → ConversationalBackground W}
    (h : ControlPrinciple α θ .universal fun x ↦ (a x).simpleNecessity) (he : e ∈ θ x) :
    (∀ P, α P x ⊆ P e) ↔ (a x).IsRealistic :=
  (h.subset_iff_pure_le he).trans
      ConversationalBackground.isRealistic_iff_pure_le_simpleNecessity.symm

/-! ### Transforms -/

variable {σ : X → Y} {θ' : Y →. E} {N' : Y → W → Filter W} {y : Y}

theorem mem_dom_of_mapArgs (h : ControlPrinciple (mapArgs σ α) θ' q N') (hw : w ∈ α P x) :
    σ x ∈ θ'.Dom :=
  h.mem_dom (le_mapArgs σ α P x hw)

/-- If `mapArgs σ α` obeys the principle with a role that is nowhere defined, then `α = ⊥`. So
passive cannot remove a controlling subject, and detransitivization cannot remove a controlling
object. -/
theorem eq_bot_of_mapArgs (h : ControlPrinciple (mapArgs σ α) θ' q N') (hθ : θ'.Dom = ∅) :
    α = ⊥ :=
  mapArgs_eq_bot.1 (h.eq_atRole.trans (atRole_eq_bot_of_dom_eq_empty hθ _))

/-- If `α` obeys the principle, `mapArgs σ α P y` holds exactly when some `x` with `σ x = y` has
a controller with the property. -/
theorem mem_mapArgs_iff (h : ControlPrinciple α θ q N) :
    w ∈ mapArgs σ α P y ↔ ∃ x, σ x = y ∧ ∃ e ∈ θ x, w ∈ q.claim (N x) (P e) := by
  simp only [mem_mapArgs, h P]

-- (82)
theorem mapArgs (h : ControlPrinciple α (fun x ↦ θ' (σ x)) q fun x ↦ N' (σ x))
    (hσ : Surjective σ) : ControlPrinciple (mapArgs σ α) θ' q N' :=
  controlPrinciple_iff.2 <| h.eq_atRole ▸
    mapArgs_comapArgs hσ (atRole θ' fun φ y ↦ q.claim (N' y) φ)

/-! ### Diatheses -/

section Diathesis

variable {I J : Type*} [Nonempty E] {R : (E → Set W) → (I → E) → Set W} {f : I → Option J}
  {i : I} {N : (J → E) → W → Filter W}

-- (84)
theorem eq_bot_of_mapIndex (hf : ∀ i i' j, f i = some j → f i' = some j → i = i')
    (hi : f i = none)
    (h : ControlPrinciple (mapIndex f R) (fun y ↦ ((f i).map y : Part E)) q N) : R = ⊥ :=
  (mapIndex_eq_bot f hf).1 <| h.eq_atRole.trans <|
    atRole_eq_bot_of_dom_eq_empty (Set.eq_empty_of_forall_notMem fun y hy ↦ by
      simp [PFun.Dom, hi] at hy) _

theorem mapIndex {N₀ : (I → E) → W → Filter W} {j : J} (hi : f i = some j)
    (h : ControlPrinciple R (↑(fun x : I → E ↦ x i) : (I → E) →. E) q N₀)
    (hN : ∀ x y, (∀ i, ∀ j ∈ f i, x i = y j) → N₀ x = N y) :
    ControlPrinciple (mapIndex f R) (fun y ↦ ((f i).map y : Part E)) q N :=
  controlPrinciple_iff.2 <| mapIndex_eq_of_forall_eq f fun P x y hxy ↦ by
    simp only [h.eq_atRole, atRole, PFun.coe_val, hi, Option.map_some, Part.coe_some,
      hN x y hxy, hxy i j hi]

-- (86), (87)
theorem eq_bot_of_denote {n : ℕ} {d : Diathesis n} {R : (E → Set W) → (Fin n → E) → Set W}
    {i : Fin n} {N : (ArgumentFrame.Slot → E) → W → Filter W}
    (hd : ∀ i i' s, d.links.get i = some s → d.links.get i' = some s → i = i')
    (hi : d.links.get i = none)
    (h : ControlPrinciple (d.denote R) (fun y ↦ ((d.links.get i).map y : Part E)) q N) :
    R = ⊥ :=
  eq_bot_of_mapIndex hd hi h

theorem denote {n : ℕ} {d : Diathesis n} {R : (E → Set W) → (Fin n → E) → Set W}
    {i : Fin n} {s : ArgumentFrame.Slot} {N₀ : (Fin n → E) → W → Filter W}
    {N : (ArgumentFrame.Slot → E) → W → Filter W} (hi : d.links.get i = some s)
    (h : ControlPrinciple R (↑(fun x : Fin n → E ↦ x i) : (Fin n → E) →. E) q N₀)
    (hN : ∀ x y, (∀ i, ∀ s ∈ d.links.get i, x i = y s) → N₀ x = N y) :
    ControlPrinciple (d.denote R) (fun y ↦ ((d.links.get i).map y : Part E)) q N :=
  h.mapIndex hi hN

end Diathesis

end ControlPrinciple

/-! ### A relation whose passive has no controller -/

section

variable (P : E → Set W) (y : Y) (w : W)

-- (22a)
example : ControlPrinciple (fun (P : E → Set W) (x : E × Y) ↦ P x.1) (Prod.fst : E × Y → E)
    .universal fun _ ↦ pure :=
  fun _ x _ ↦ ⟨fun hw ↦ ⟨x.1, Part.mem_some _, hw⟩, by
    rintro ⟨e, he, hw⟩
    rwa [Part.mem_some_iff.1 he] at hw⟩

-- (99)
example : w ∈ mapArgs Prod.snd (fun (P : E → Set W) (x : E × Y) ↦ P x.1) P y ↔ ∃ e, w ∈ P e := by
  simp

end

/-! ### The English verbs -/

open English.Verbs in
/-- (17c), (17e): a participant that controls in one diathesis of an English verb controls in
each of its diatheses with a nonfinite clausal complement, unless that diathesis is raising. -/
theorem controller_eq_or_isRaising : ∀ v ∈ verbs, ∀ c ∈ v.valency.diatheses, ∀ i ∈ c.controller,
    ∀ d ∈ v.valency.diatheses, d.HasClausal → ¬ d.HasFinite →
      d.controller = some i ∨ d.IsRaising := by
  decide +kernel

section Passive

open English.Verbs

variable {n : ℕ}

/-- The short passive of a diathesis, with the participants at unexpressed positions unlinked.
The implicit agent is then at no slot. -/
def closedPassive (d : Diathesis n) : Diathesis n :=
  ((Voice.passive d.toArgumentFrame).apply d).restrict fun p ↦ p.IsExpressed

/-- The diathesis with its object left implicit and the participants at unexpressed positions
unlinked: the source's detransitivization. -/
def closedDetransitive (d : Diathesis n) : Diathesis n :=
  ((Voice.leaveImplicit d.toArgumentFrame 0).apply d).restrict fun p ↦ p.IsExpressed

-- (11), (87)
theorem links_closedPassive : ∀ v ∈ verbs, ∀ d ∈ v.valency.diatheses, ∀ i ∈ d.controller,
    d.controllerRole ≠ some .P →
      (closedPassive d).links.get i = none ∧ ∀ j j', ((closedPassive d).links.get j).isSome →
        (closedPassive d).links.get j = (closedPassive d).links.get j' → j = j' := by
  decide +kernel

-- (86), (87)
theorem eq_bot_of_passive [Nonempty E] {v : English.Verbs.Verb} (hv : v ∈ verbs)
    {d : Diathesis v.valency.arity} (hd : d ∈ v.valency.diatheses) {i : Fin v.valency.arity}
    (hi : i ∈ d.controller) (hP : d.controllerRole ≠ some .P)
    {R : (E → Set W) → (Fin v.valency.arity → E) → Set W}
    {N : (ArgumentFrame.Slot → E) → W → Filter W}
    (h : ControlPrinciple ((closedPassive d).denote R)
      (fun y ↦ (((closedPassive d).links.get i).map y : Part E)) q N) : R = ⊥ :=
  let ⟨h₁, h₂⟩ := links_closedPassive v hv d hd i hi hP
  h.eq_bot_of_denote
    (fun j j' _ hj hj' ↦ h₂ j j' (Option.isSome_iff_exists.2 ⟨_, hj⟩) (hj.trans hj'.symm)) h₁

theorem isSome_links_closedPassive : ∀ v ∈ verbs, ∀ d ∈ v.valency.diatheses,
    ∀ i ∈ d.controller, d.controllerRole = some .P → ((closedPassive d).links.get i).isSome := by
  decide +kernel

theorem controlPrinciple_passive [Nonempty E] {v : English.Verbs.Verb} (hv : v ∈ verbs)
    {d : Diathesis v.valency.arity} (hd : d ∈ v.valency.diatheses) {i : Fin v.valency.arity}
    (hi : i ∈ d.controller) (hP : d.controllerRole = some .P)
    {R : (E → Set W) → (Fin v.valency.arity → E) → Set W}
    {N₀ : (Fin v.valency.arity → E) → W → Filter W}
    {N : (ArgumentFrame.Slot → E) → W → Filter W}
    (h : ControlPrinciple R (↑(fun x : Fin v.valency.arity → E ↦ x i) : _ →. E) q N₀)
    (hN : ∀ x y, (∀ j, ∀ s ∈ (closedPassive d).links.get j, x j = y s) → N₀ x = N y) :
    ControlPrinciple ((closedPassive d).denote R)
      (fun y ↦ (((closedPassive d).links.get i).map y : Part E)) q N :=
  let ⟨_, hs⟩ := Option.isSome_iff_exists.1 (isSome_links_closedPassive v hv d hd i hi hP)
  h.denote hs hN

/-! ### The judgments -/

/-- The diathesis that a construction of the data derives from `d`, when it applies. Leaving an
argument unexpressed applies to a diathesis with an object. -/
def derive : Examples.Construction → Diathesis n → Option (Diathesis n)
  | .full, d => some d
  | .passive, d => some (closedPassive d)
  | .omitted, d =>
    if d.toArgumentFrame.complements.head? = some .nominal then some (closedDetransitive d)
    else none

/-- The English entry of a predicate of the data, when the inventory has one. -/
def entry? : Examples.Predicate → Option English.Verbs.Verb
  | .tryVerb => some try_
  | .promise => some promise
  | .persuade => some persuade
  | .decide => some decide_
  | .teach => some teach
  | .paint => some paint
  | .consider | .accuse | .strike | .signal | .tough | .recommend => none

/-- An example is modelled when the source assigns it control and its predicate has an entry with
a nonfinite control diathesis to which its construction applies. -/
def Modelled (x : Examples.Example) : Prop :=
  (∃ k ∈ x.control, k ≠ .none) ∧ ∃ c ∈ x.construction, ∃ p ∈ x.predicate, ∃ v ∈ entry? p,
    ∃ d ∈ v.valency.diatheses, ∃ _i ∈ d.controller, d.HasClausal ∧ ¬ d.HasFinite ∧
      (derive c d).isSome

/-- The construction of an example leaves the controller at no slot in every nonfinite control
diathesis of its predicate. -/
def DropsController (x : Examples.Example) : Prop :=
  ∀ c ∈ x.construction, ∀ p ∈ x.predicate, ∀ v ∈ entry? p, ∀ d ∈ v.valency.diatheses,
    ∀ i ∈ d.controller, d.HasClausal → ¬ d.HasFinite → ∀ d' ∈ derive c d, d'.links.get i = none

instance : DecidablePred Modelled := fun _ ↦ by unfold Modelled; infer_instance

instance : DecidablePred DropsController := fun _ ↦ by unfold DropsController; infer_instance

/-- (10), (11), (13), (14), (22): on the modelled examples, a sentence is out exactly when its
construction leaves the controller at no slot and the source assigns it obligatory control. -/
theorem ungrammatical_iff : ∀ x : Examples.Example, Modelled x →
    (x.datum.judgment = .ungrammatical ↔ DropsController x ∧ x.control = some .obligatory) := by
  decide +kernel

-- (13b), (14b)
example : Modelled .ex_13b ∧ ¬ DropsController .ex_13b ∧ Modelled .ex_14b ∧
    DropsController .ex_14b := by
  decide +kernel

-- (10a), (22a)
theorem not_factorsThrough_dropsController :
    ¬ ∃ f : Prop → Prop, ∀ x : Examples.Example, Modelled x →
      (f (DropsController x) ↔ x.datum.judgment = .ungrammatical) := fun ⟨f, hf⟩ ↦ by
  have h₁ := hf .ex_10a (by decide +kernel)
  have h₂ := hf .ex_22a (by decide +kernel)
  rw [eq_true (show DropsController .ex_10a by decide +kernel)] at h₁
  rw [eq_true (show DropsController .ex_22a by decide +kernel)] at h₂
  exact absurd (h₂.1 (h₁.2 rfl)) (by decide)

end Passive

end Chierchia1984
