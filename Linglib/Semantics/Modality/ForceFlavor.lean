module

public import Linglib.Semantics.Polarity.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Modal force and flavor

This file defines the vocabulary of modal typology. A modal force is a quantificational
strength, necessity, weak necessity or possibility, ordered by strength. A modal flavor is a
source of modality, epistemic, deontic, bouletic or circumstantial, after Kratzer, and a
force-flavor pair is one point of the space of modal meanings.

A modal of universal force claims that its prejacent is a necessity, and one of existential force
that the negation of its prejacent is not. What is necessary at a world is a filter of
propositions, which the conversational backgrounds of a context determine. A weak necessity modal
claims necessity by a further measure, under which more is necessary.

## Main definitions

* `Modality.QuantificationalForce`, existential or universal, with its dual and the action of
  `Polarity`; `Modality.ModalForce.quantificational` reads a force's.
* `Modality.ModalForce`, with the strength order `possibility < weakNecessity < necessity`.
* `Modality.ModalFlavor` and the pair type `Modality.ForceFlavor`.
* `Modality.QuantificationalForce.claim N p q`: the set of worlds `w` at which a modal of force
  `q` holds of the proposition `p`, where `N w` is the filter of necessities at `w`.
* `Modality.ModalForce.claim N N' p f`: the same for the three forces, weak necessity being
  necessity under the further measure `N'`.
* `Modality.ForceFlavor.claim N N' p r`: the claim of a force-flavor pair, over necessities given
  for each flavor.

## Main statements

* `Modality.QuantificationalForce.antitone_claim`: over consistent necessities, the universal
  claim entails the existential one.
* `Modality.QuantificationalForce.compl_claim`: the negation of a claim is the dual claim about
  the negated prejacent.
* `Modality.ModalForce.antitone_claim`: when the further measure adds necessities and stays
  consistent, a stronger force makes a stronger claim.

## Implementation notes

The necessities are an argument of type `W → Filter W`, so that the claims do not depend on how a
context determines them. A weak necessity modal quantifies universally over a smaller domain in
the accounts of von Fintel and Iatridou and of Rubinstein, which differ in how the domain is
fixed; here that is a second filter with more members.

## References

* [kratzer-1981]
* [von-fintel-iatridou-2008]
* [rubinstein-2014]
* [agha-jeretic-2022]
* [agha-jeretic-2026]
* [imel-guo-steinert-threlkeld-2026]
* [zeijlstra-2007]
* [nauze-2008]
* [matthewson-2016]
-/

@[expose] public section

namespace Modality

/-! ### Modal force -/

/-- The quantificational force of a modal: existential or universal quantification over its
domain of worlds. -/
inductive QuantificationalForce where
  | existential
  | universal
  deriving DecidableEq, Repr, Inhabited, Fintype

namespace QuantificationalForce

/-- The strength of a quantificational force, existential the weaker. -/
def rank : QuantificationalForce → ℕ
  | existential => 0
  | universal => 1

/-- Quantificational forces are ordered by strength: over a nonempty domain a universal claim
entails the existential one. -/
instance : LinearOrder QuantificationalForce := LinearOrder.lift' rank (by decide)

instance : BoundedOrder QuantificationalForce where
  top := universal
  le_top := by decide
  bot := existential
  bot_le := by decide

/-- The dual exchanges the two forces, as negation does: what is not possible is necessarily
not. -/
def dual : QuantificationalForce → QuantificationalForce
  | existential => universal
  | universal => existential

theorem dual_involutive : Function.Involutive dual := by rintro (_ | _) <;> rfl

@[simp] theorem dual_dual (q : QuantificationalForce) : q.dual.dual = q := dual_involutive q

theorem dual_ne (q : QuantificationalForce) : q.dual ≠ q := by cases q <;> decide

/-- A polarity acts on quantificational forces, the negative polarity taking the dual. -/
instance : MulAction Polarity QuantificationalForce :=
  .ofEndHom (Polarity.lift ⟨dual, dual_involutive.comp_self⟩)

@[simp] theorem negative_smul (q : QuantificationalForce) : Polarity.negative • q = q.dual := rfl

end QuantificationalForce

/-- A modal force is a quantificational strength. Weak necessity, *ought* and *should*, lies
between necessity and possibility ([von-fintel-iatridou-2008]); whether it quantifies
universally over a narrower domain ([von-fintel-iatridou-2008]), compares alternatives
([rubinstein-2014]) or predicates of a plurality of worlds ([agha-jeretic-2022]) is open
([agha-jeretic-2026]). -/
inductive ModalForce where
  | necessity
  | weakNecessity
  | possibility
  deriving DecidableEq, Repr, Inhabited, Fintype

namespace ModalForce

/-- The strength of a force, possibility the weakest. -/
def rank : ModalForce → ℕ
  | possibility => 0
  | weakNecessity => 1
  | necessity => 2

/-- Forces are ordered by strength: a necessity claim entails the weak necessity claim, which
entails the possibility claim. -/
instance : LinearOrder ModalForce := LinearOrder.lift' rank (by decide)

instance : BoundedOrder ModalForce where
  top := necessity
  le_top := by decide
  bot := possibility
  bot_le := by decide

/-- The quantificational force of a force, weak necessity quantifying universally
([von-fintel-iatridou-2008]). -/
def quantificational : ModalForce → QuantificationalForce
  | possibility => .existential
  | weakNecessity | necessity => .universal

theorem monotone_quantificational : Monotone quantificational := by
  intro f g h
  cases f <;> cases g <;> first | exact absurd h (by decide) | decide

end ModalForce

/-! ### Modal flavor -/

/-- A modal flavor is the source of a modal claim: an epistemic or a circumstantial modal base,
or a circumstantial base ordered by what the law requires or what someone wants
([kratzer-1981]); teleological modality, ordered by goals, counts as circumstantial. -/
inductive ModalFlavor where
  | epistemic
  | deontic
  | bouletic
  | circumstantial
  deriving DecidableEq, Repr, Inhabited, Fintype

/-- A force-flavor pair is one point of the modal semantic space of
[imel-guo-steinert-threlkeld-2026], which has two forces and three flavors; weak necessity
([agha-jeretic-2026]) and bouletic flavor ([kratzer-1981]) extend the space to twelve points. -/
abbrev ForceFlavor := ModalForce × ModalFlavor

/-- The force of a force-flavor pair. -/
abbrev ForceFlavor.force : ForceFlavor → ModalForce := Prod.fst

/-- The flavor of a force-flavor pair. -/
abbrev ForceFlavor.flavor : ForceFlavor → ModalFlavor := Prod.snd

/-! ### Claims -/

section Claim

open Filter

variable {W : Type*} {w : W}

namespace QuantificationalForce

variable (N : W → Filter W) (p : Set W)

/-- The claim a modal of quantificational force `q` makes about `p` over the necessities `N`: that
`p` is a necessity, or that its negation is not. -/
def claim : QuantificationalForce → Set W
  | .universal => {w | p ∈ N w}
  | .existential => {w | ∃ᶠ v in N w, v ∈ p}

variable {N p}

@[simp] theorem mem_claim_universal : w ∈ claim N p .universal ↔ p ∈ N w := .rfl

@[simp] theorem mem_claim_existential : w ∈ claim N p .existential ↔ ∃ᶠ v in N w, v ∈ p := .rfl

/-- Over consistent necessities the universal claim entails the existential one. -/
theorem antitone_claim (hN : ∀ w, (N w).NeBot) : Antitone (claim N p) := by
  intro q r hqr w hw
  have := hN w
  cases q <;> cases r
  exacts [hw, Eventually.frequently hw, absurd hqr (by decide), hw]

variable (N p)

/-- The negation of a claim is the dual claim about the negated prejacent. -/
theorem compl_claim (q : QuantificationalForce) : (claim N p q)ᶜ = claim N pᶜ q.dual := by
  ext w
  cases q
  exacts [not_frequently, not_eventually]

end QuantificationalForce

namespace ModalForce

variable (N N' : W → Filter W) (p : Set W)

/-- The claim a modal of force `f` makes about `p`, where `N` gives the necessities and `N'` the
necessities by the further measure a weak necessity modal brings in. -/
def claim : ModalForce → Set W
  | .necessity => {w | p ∈ N w}
  | .weakNecessity => {w | p ∈ N' w}
  | .possibility => {w | ∃ᶠ v in N w, v ∈ p}

variable {N N' p}

@[simp] theorem mem_claim_necessity : w ∈ claim N N' p .necessity ↔ p ∈ N w := .rfl

@[simp] theorem mem_claim_weakNecessity : w ∈ claim N N' p .weakNecessity ↔ p ∈ N' w := .rfl

@[simp]
theorem mem_claim_possibility : w ∈ claim N N' p .possibility ↔ ∃ᶠ v in N w, v ∈ p := .rfl

variable (N p) in
/-- With no further measure, a force makes the claim of its quantificational force. -/
theorem claim_self (f : ModalForce) : claim N N p f = f.quantificational.claim N p := by
  cases f <;> rfl

/-- When the further measure adds necessities and stays consistent, a stronger force makes a
stronger claim: necessity entails weak necessity, which entails possibility. -/
theorem antitone_claim (hle : ∀ w, N' w ≤ N w) (hN' : ∀ w, (N' w).NeBot) :
    Antitone (claim N N' p) := by
  intro f g hfg w hw
  have := hN' w
  cases f <;> cases g
  exacts [hw, absurd hfg (by decide), absurd hfg (by decide), hle w hw, hw,
    absurd hfg (by decide), (Eventually.frequently (f := N' w) (hle w hw)).filter_mono (hle w),
    (Eventually.frequently (f := N' w) hw).filter_mono (hle w), hw]

end ModalForce

/-- The claim of a force-flavor pair about `p`, over the necessities `N` and the necessities by a
further measure `N'` that a context supplies for each flavor. -/
def ForceFlavor.claim (N N' : ModalFlavor → W → Filter W) (p : Set W) (r : ForceFlavor) : Set W :=
  r.force.claim (N r.flavor) (N' r.flavor) p

end Claim

end Modality
