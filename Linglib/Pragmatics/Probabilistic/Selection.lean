module

public import Linglib.Pragmatics.Probabilistic.Listener
public import Linglib.Pragmatics.SignalingGame.Dynamics.Replicator

/-!
# The listener's update as selection

The listener reweights her prior on states by the mass each state's speaker gives the utterance
she hears, and normalizes. The replicator step reweights a population of types by their fitness
and normalizes. They are one map: hearing an utterance is a replicator step on the prior, with
the speaker's probability of the utterance at a state as the fitness of the state. A listener who
takes what she believes after one utterance as her prior for the next therefore runs the
replicator dynamic on her beliefs, one step for each utterance.

## Main results

* `RSA.listener_apply_eq_replicator`: the listener's belief after an utterance is the replicator
  step on her prior.
* `RSA.listener_listener_apply_eq_replicator`: her belief after two utterances is two steps.

## References

* [frank-goodman-2012]
* [huttegger-skyrms-tarres-wagner-2014]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SignalingGame

namespace RSA

variable {W U : Type*} [MeasurableSpace W] [MeasurableSpace U] [Countable U]
  [MeasurableSingletonClass U] (μ : Measure W) (S : W → Measure U)

/-- The listener's belief after an utterance is the replicator step on her prior, the fitness of
a state being the speaker's probability of the utterance there. -/
theorem listener_apply_eq_replicator (u : U) :
    listener μ S u = replicator (fun w ↦ S w {u}) μ := rfl

/-- A listener who hears a second utterance with her belief after the first as her prior takes a
second replicator step. -/
theorem listener_listener_apply_eq_replicator (u u' : U) :
    listener (listener μ S u) S u' =
      replicator (fun w ↦ S w {u'}) (replicator (fun w ↦ S w {u}) μ) := rfl

end RSA
