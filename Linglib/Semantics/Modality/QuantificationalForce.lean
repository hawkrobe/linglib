module

public import Linglib.Semantics.Modality.ForceFlavor
public import Mathlib.Order.Filter.Basic

/-!
# Claims of a modal force

A modal of universal force claims that its prejacent is a necessity, and one of existential force
that the negation of its prejacent is not. What is necessary at a world is a filter of
propositions, which the conversational backgrounds of a context determine. A weak necessity modal
claims necessity by a further measure, under which more is necessary. In this file we define

* `QuantificationalForce.claim N p q`: the set of worlds `w` at which a modal of force `q` holds
  of the proposition `p`, where `N w` is the filter of necessities at `w`.
* `ModalForce.claim N N' p f`: the same for the three forces, weak necessity being necessity
  under the further measure `N'`.
* `ForceFlavor.claim N N' p r`: the claim of a force-flavor pair, over necessities given for each
  flavor.

## Main statements

* `QuantificationalForce.antitone_claim`: over consistent necessities, the universal
  claim entails the existential one.
* `QuantificationalForce.compl_claim`: the negation of a claim is the dual claim about
  the negated prejacent.
* `ModalForce.antitone_claim`: when the further measure adds necessities and stays consistent, a
  stronger force makes a stronger claim.

## Implementation notes

The necessities are an argument of type `W → Filter W`, so that the definitions do not depend on
how a context determines them. A weak necessity modal quantifies universally over a smaller domain
in both accounts cited below, which differ in how the domain is fixed; here that is a second filter
with more members.

## References

* [von-fintel-iatridou-2008]
* [rubinstein-2014]
-/

@[expose] public section

namespace Modality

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

end Modality
