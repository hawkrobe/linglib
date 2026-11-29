module

public import Linglib.Pragmatics.RSA.Recursion
public import Linglib.Pragmatics.RSA.Tradeoff

/-!
# Zaslavsky, Hu and Levy (2021): The rational speech act recursion as alternating maximization

The recursion of the Rational Speech Act model takes a listener to the Bayesian listener of the
speaker who soft-maximizes against it. With a speaker who knows the meaning, each round of the
recursion maximizes the tradeoff `H_S(U | M) + α 𝔼_S[V_L]` twice: the speaker of the round has
the greatest tradeoff against the listener of the round before, and the listener of the round
has the greatest tradeoff against that speaker. The tradeoff of the speaker and the listener of a
round is therefore at least that of any speaker with the listener of the round before, so it
does not decrease from one round to the next.

## Implementation notes

The recursion is `RSA.recurse` with the identity observation and a point belief, the speaker who
knows the meaning. The results are stated for one round from an arbitrary listener under which
every meaning has positive mass at some utterance, and so hold at every depth at which the
listener has that property.

## TODO

* Every listener of the recursion from the literal listener gives each meaning positive mass at
  some utterance, which would state the results at every depth outright.
* The fixed points of the recursion are stationary points of the tradeoff.
* The recursion preserves the zeros of the lexicon.
* The variant of the tradeoff with the entropy of the speaker's marginal utterance distribution,
  which is a rate-distortion functional, and its recursion.

## References

* [zaslavsky-hu-levy-2021]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory RSA

namespace ZaslavskyHuLevy2021

variable {M U : Type*} [MeasurableSpace M] [MeasurableSpace U] [Fintype M] [Fintype U]
  [MeasurableSingletonClass M] [MeasurableSingletonClass U] {P : Measure M}
  [IsProbabilityMeasure P] {C : U → ℝ} {α : ℝ} {L : Kernel U M} [IsFiniteKernel L]

/-- The speaker of a round has the greatest tradeoff against the listener of the round before. -/
theorem tradeoff_le_tradeoff_speaker {S : Kernel M U} [IsMarkovKernel S] (hα : 0 < α)
    (hL : ∀ m, ∃ u, L u {m} ≠ 0) :
    tradeoff P C α S L ≤ tradeoff P C α (speaker α C L Measure.dirac) L :=
  RSA.tradeoff_le_tradeoff_speaker hα hL

/-- The listener of a round has the greatest tradeoff against the speaker of the round. -/
theorem tradeoff_le_tradeoff_recurse {L' : Kernel U M} [IsMarkovKernel L'] (hα : 0 < α)
    (hL : ∀ m, ∃ u, L u {m} ≠ 0) :
    tradeoff P C α (speaker α C L Measure.dirac) L' ≤
      tradeoff P C α (speaker α C L Measure.dirac)
        (recurse P Kernel.id Measure.dirac α C L) := by
  have := isMarkovKernel_speaker_dirac hα.le C L hL
  rw [recurse_id]
  exact tradeoff_le_tradeoff_listener hα.le

/-- The tradeoff does not decrease over a round of the recursion: the speaker and the listener of
the round have at least the tradeoff of any speaker with the listener of the round before. -/
theorem tradeoff_le_tradeoff_round {S : Kernel M U} [IsMarkovKernel S] [IsMarkovKernel L]
    (hα : 0 < α) (hL : ∀ m, ∃ u, L u {m} ≠ 0) :
    tradeoff P C α S L ≤
      tradeoff P C α (speaker α C L Measure.dirac) (recurse P Kernel.id Measure.dirac α C L) :=
  (tradeoff_le_tradeoff_speaker hα hL).trans (tradeoff_le_tradeoff_recurse hα hL)

end ZaslavskyHuLevy2021
