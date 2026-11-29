module

public import Linglib.Pragmatics.Probabilistic.Latent
public import Linglib.Pragmatics.SignalingGame.Dynamics.Replicator

/-!
# The listener's update as selection

The listener reweights her prior on states by the mass each state's speaker gives the utterance
she hears, and normalizes. The replicator step reweights a population of types by their fitness
and normalizes. They are one map: hearing an utterance is a replicator step on the prior, with
the speaker's probability of the utterance at a state as the fitness of the state. A listener who
takes what she believes after one utterance as her prior for the next therefore runs the
replicator dynamic on her beliefs, one step for each utterance.

When the state has a latent coordinate the speaker knows, a lexicon for one, the listener's
prior on the latent is a population of lexica. What she believes of the lexicon after an
utterance is a replicator step on that population, the fitness of a lexicon being the
probability that its speaker says what she heard, averaged over the states. A learner who takes
that belief through a kernel, of transmission or of mutation, takes a replicator-mutator step.

## Main results

* `RSA.listener_apply_eq_replicator`: the listener's belief after an utterance is the replicator
  step on her prior.
* `RSA.listener_listener_apply_eq_replicator`: her belief after two utterances is two steps.
* `RSA.snd_listener_prod_apply_eq_replicator`: her belief about a latent is the replicator step on
  its prior.
* `RSA.comp_snd_listener_prod_apply_eq_replicatorMutator`: passed through a kernel, it is the
  replicator-mutator step.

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

section Latent

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype A] [Fintype B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] (μ : Measure A) (ν : Measure B)
  (S : A × B → Measure U) (u : U)

/-- The listener's belief about a latent after an utterance is the replicator step on the prior of
the latent: the fitness of a value of the latent is the probability that its speaker produces the
utterance, averaged over the states. -/
theorem snd_listener_prod_apply_eq_replicator :
    (listener (μ.prod ν) S u).snd = replicator (fun b ↦ (∑ a, μ {a} • S (a, b)) {u}) ν := by
  rw [Measure.snd, ← Kernel.snd_apply, listener_prod_snd, listener_apply_eq_replicator]

/-- Passed through a kernel on the latent, the listener's belief about it is the
replicator-mutator step on its prior. -/
theorem comp_snd_listener_prod_apply_eq_replicatorMutator (Q : Kernel B B) :
    Q ∘ₘ (listener (μ.prod ν) S u).snd =
      replicatorMutator Q (fun b ↦ (∑ a, μ {a} • S (a, b)) {u}) ν := by
  rw [snd_listener_prod_apply_eq_replicator, replicatorMutator]

end Latent

end RSA
