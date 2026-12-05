module

public import Linglib.Pragmatics.SignalingGame.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Perfect Bayesian equilibria in pure strategies

A pure strategy of the sender in a signaling game gives a signal `σ s` at each state `s`, and a pure
strategy of the receiver an action `ρ m` at each signal `m`. The pair is a perfect Bayesian
equilibrium when at each state the sender's signal is one of greatest utility given the receiver's
answer to it, and at each signal the receiver's action is one of greatest expected utility over
the states at which the sender gives that signal.

The sender may be confined at each state to a set of signals `C s`, as when the signals have a
meaning and she may give only those that are true.

## Main definitions

* `SignalingGame.IsPerfectBayesian`: a pair of pure strategies each of which is best against the
  other, the receiver's after every signal.

## Implementation notes

The receiver's expected utility after the signal `m` is the integral of his utility over the
states at which the sender gives `m`, `∫ s in σ ⁻¹' {m}, G.receiverUtility s m a ∂G.prior`. This
is his expectation under the posterior of the prior given `m`, multiplied by the probability of
`m`, so where that probability is positive it has the same greatest actions, and after a signal
the sender never gives every action is among them.

## References

* [benz-vanrooij-2007]
-/

@[expose] public section

open MeasureTheory

namespace SignalingGame

variable {S M A : Type*} [MeasurableSpace S] (G : SignalingGame S M A)

/-- A pair of pure strategies is a perfect Bayesian equilibrium, with the sender confined to the
signals `C s` at the state `s`, when her signal at each state is one of greatest utility given
the receiver's answer, and his action at each signal is one of greatest expected utility over the
states at which she gives it. -/
structure IsPerfectBayesian (C : S → Set M) (σ : S → M) (ρ : M → A) : Prop where
  /-- The sender's signal is best against the receiver's strategy. -/
  sender : ∀ s, IsMaxOn (fun m ↦ G.senderUtility s m (ρ m)) (C s) (σ s)
  /-- The receiver's action is best against the sender's strategy. -/
  receiver : ∀ m, IsMaxOn (fun a ↦ ∫ s in σ ⁻¹' {m}, G.receiverUtility s m a ∂G.prior)
    Set.univ (ρ m)

end SignalingGame
