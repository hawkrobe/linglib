module

public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.WithBot

/-!
# Centering theory: transitions

The transition from one utterance to the next is classified by two tests on the backward-looking
center of the second: whether it is the backward-looking center of the first, or the first has
none, and whether it is the preferred center of the second. The transition is a *continuation*
when both hold, a *retaining* when only the first does, and a *shifting* when the first fails.
Rule 2 of centering theory prefers them in that order.

## Main definitions

* `Centering.Transition`: the three transitions, in the order of Rule 2.
* `Centering.Transition.salienceIso`: the transitions are `WithBot Bool`, a shifting `⊥` and the
  others the outcome of the second test.
* `Centering.Transition.ofCenters`: the transition into an utterance from its two centers and the
  backward-looking center of the utterance before it.

## Main results

* `Centering.Transition.ofCenters_eq_retaining_iff`: a transition is a retaining exactly when the
  backward-looking center is kept and is not the preferred center.
* `Centering.Transition.ofCenters_self`: an utterance whose backward-looking center is its
  preferred center is never a retaining.

## Implementation notes

`Transition.ofCenters` takes the three centers as values and not the utterances, so that it
classifies a transition under any account of what the centers are.

Grosz, Joshi, and Weinstein state Rule 2 on sequences of transitions; the order here is its
restriction to single transitions.

The first test passes when there is no prior center: Walker, Iida, and Cote treat the center of a
segment's first utterance as a variable bound to the center of the second, so the second continues
or retains. An utterance with no backward-looking center is counted as shifting.

## References

* [grosz-joshi-weinstein-1995]
* [walker-iida-cote-1994]
-/

@[expose] public section

namespace Centering

/-- The transitions of [grosz-joshi-weinstein-1995]. -/
inductive Transition where
  | continuation
  | retaining
  | shifting
  deriving DecidableEq, Repr

namespace Transition

/-- A transition as the outcome of the second test where the center is kept, and `⊥` on a
shifting. -/
def salienceEquiv : Transition ≃ WithBot Bool where
  toFun
    | continuation => (true : Bool)
    | retaining => (false : Bool)
    | shifting => ⊥
  invFun
    | some true => continuation
    | some false => retaining
    | none => shifting
  left_inv t := by cases t <;> rfl
  right_inv b := by rcases b with _ | _ | _ <;> rfl

/-- Rule 2: a continuation is preferred to a retaining, and a retaining to a shifting. -/
instance : LinearOrder Transition := LinearOrder.lift' salienceEquiv salienceEquiv.injective

/-- The transitions in the order of Rule 2 are `WithBot Bool`. -/
def salienceIso : Transition ≃o WithBot Bool := ⟨salienceEquiv, Iff.rfl⟩

@[simp] theorem salienceIso_continuation : salienceIso continuation = (true : Bool) := rfl

@[simp] theorem salienceIso_retaining : salienceIso retaining = (false : Bool) := rfl

@[simp] theorem salienceIso_shifting : salienceIso shifting = ⊥ := rfl

variable {E : Type*} [DecidableEq E]

/-- The transition into an utterance with backward-looking center `cb` and preferred center `cp`,
after one with backward-looking center `prevCb`: the center is kept, and is the preferred center
or not, or it changes or is undefined. -/
def ofCenters (prevCb : Option E) : Option E → Option E → Transition
  | none, _ => shifting
  | some c, cp =>
    if ∀ p ∈ prevCb, p = c then if cp = some c then continuation else retaining else shifting

@[simp] theorem ofCenters_none (prevCb cp : Option E) : ofCenters prevCb none cp = shifting := rfl

theorem ofCenters_some (prevCb cp : Option E) (c : E) : ofCenters prevCb (some c) cp =
    if ∀ p ∈ prevCb, p = c then if cp = some c then continuation else retaining
    else shifting := rfl

theorem ofCenters_eq_continuation_iff {prevCb cb cp : Option E} :
    ofCenters prevCb cb cp = continuation ↔
      ∃ c, cb = some c ∧ (∀ p ∈ prevCb, p = c) ∧ cp = some c := by
  cases cb
  · simp
  · rw [ofCenters_some]; split_ifs <;> simp_all

/-- A transition is a retaining exactly when the backward-looking center is kept and is not the
preferred center. -/
theorem ofCenters_eq_retaining_iff {prevCb cb cp : Option E} :
    ofCenters prevCb cb cp = retaining ↔
      ∃ c, cb = some c ∧ (∀ p ∈ prevCb, p = c) ∧ cp ≠ some c := by
  cases cb
  · simp
  · rw [ofCenters_some]; split_ifs <;> simp_all

/-- An utterance whose backward-looking center is its preferred center continues or shifts. -/
theorem ofCenters_self (prevCb c : Option E) : ofCenters prevCb c c ≠ retaining := by
  cases c
  · simp
  · rw [ofCenters_some]; split_ifs <;> simp_all

end Transition

end Centering
