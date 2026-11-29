module

public import Linglib.Pragmatics.Implicature.OptimalAssertion.Prior
public import Linglib.Pragmatics.Probabilistic.Literal

/-!
# Optimal assertions and the rational speaker

The speaker of the Rational Speech Act model who addresses the literal listener, at no cost and at
a positive rationality, weighs an utterance her belief entails by the inverse of the prior mass of
its extension. Let her belief be the prior conditioned on her information state `s`. Her most
probable utterances are then the least probable of those she is certain of, and the optimal
assertions are the utterances she prefers in this way under some prior, or under every prior when
the alternatives are closed under intersection.

## Main results

* `Implicature.forall_speaker_real_singleton_le_iff`: under a prior that gives every world
  positive probability, no utterance is more probable for the speaker than `u` exactly when the
  extension of `u` is the least probable of those she is certain of.
* `Implicature.isOptimalAssertion_iff_exists_speaker`: an assertion is optimal exactly when it is
  a most probable utterance of the speaker under some such prior.
* `Implicature.isOptimalAssertion_iff_forall_speaker`: with the alternatives closed under
  intersection, exactly when it is one under every such prior.

## References

* [grice-1975]
* [spector-2007]
* [goodman-stuhlmuller-2013]
-/

@[expose] public section

namespace Implicature

open MeasureTheory ProbabilityTheory Set RSA

variable {W U : Type*} [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W] [Fintype U]
  [MeasurableSpace U] [MeasurableSingletonClass U] {sem : U → Set W} {s : Set W} {u : U} {α : ℝ}
  {μ : Measure W}

/-- Under a prior that gives every world positive probability, no utterance is more probable than
`u` for the speaker who believes the prior conditioned on `s` exactly when the extension of `u` is
at most as probable as that of every utterance she is certain of. -/
theorem forall_speaker_real_singleton_le_iff [IsFiniteMeasure μ] (hα : 0 < α)
    (hμ : ∀ w, μ {w} ≠ 0) (hne : s.Nonempty) (hs : s ⊆ sem u) :
    (∀ u', (speaker α 0 (literalListener μ sem) (fun _ : Unit ↦ μ[|s]) ()).real {u'} ≤
        (speaker α 0 (literalListener μ sem) (fun _ : Unit ↦ μ[|s]) ()).real {u}) ↔
      ∀ ψ ∈ range sem, s ⊆ ψ → μ (sem u) ≤ μ ψ := by
  obtain ⟨w, hw⟩ := hne
  have hs0 : μ s ≠ 0 := fun h ↦ hμ w (measure_mono_null (singleton_subset_iff.2 hw) h)
  have := cond_isProbabilityMeasure hs0
  have hb : μ[|s] ≪ μ := cond_absolutelyContinuous
  have hae (v : U) : (∀ᵐ w ∂μ[|s], w ∈ sem v) ↔ s ⊆ sem v :=
    (ae_cond_mem_iff .of_discrete).trans (ae_le_iff_subset hμ)
  rw [forall_mem_range]
  refine forall_congr' fun u' ↦ ?_
  by_cases hu' : s ⊆ sem u'
  · rw [imp_iff_right hu', ← not_lt, ← not_lt, speaker_zero_literalListener_real_singleton_lt_iff
      (b := fun _ : Unit ↦ μ[|s]) hα hb ((hae u).2 hs) ((hae u').2 hu')]
  · have h0 : speaker α 0 (literalListener μ sem) (fun _ : Unit ↦ μ[|s]) () {u'} = 0 :=
      (speaker_literalListener_apply_singleton_eq_zero_iff hα hb).2 (mt (hae u').1 hu')
    simp [hu', measureReal_def, h0]

/-- An assertion the speaker is certain of is optimal exactly when, under some prior that gives
every world positive probability, it is a most probable utterance of the speaker who addresses
the literal listener. -/
theorem isOptimalAssertion_iff_exists_speaker (hα : 0 < α) (hne : s.Nonempty) (hs : s ⊆ sem u) :
    IsOptimalAssertion (range sem) (sem u) s ↔
      ∃ μ : Measure W, IsFiniteMeasure μ ∧ (∀ w, μ {w} ≠ 0) ∧
        ∀ u', (speaker α 0 (literalListener μ sem) (fun _ : Unit ↦ μ[|s]) ()).real {u'} ≤
          (speaker α 0 (literalListener μ sem) (fun _ : Unit ↦ μ[|s]) ()).real {u} := by
  rw [isOptimalAssertion_iff_exists_measure hs]
  exact exists_congr fun μ ↦ and_congr_right fun _ ↦ and_congr_right fun hμ ↦
    (forall_speaker_real_singleton_le_iff hα hμ hne hs).symm

/-- With the alternatives closed under intersection, an assertion the speaker is certain of is
optimal exactly when it is a most probable utterance of the speaker under every prior that gives
every world positive probability. -/
theorem isOptimalAssertion_iff_forall_speaker (hinf : InfClosed (range sem)) (hα : 0 < α)
    (hne : s.Nonempty) (hs : s ⊆ sem u) :
    IsOptimalAssertion (range sem) (sem u) s ↔
      ∀ μ : Measure W, IsFiniteMeasure μ → (∀ w, μ {w} ≠ 0) →
        ∀ u', (speaker α 0 (literalListener μ sem) (fun _ : Unit ↦ μ[|s]) ()).real {u'} ≤
          (speaker α 0 (literalListener μ sem) (fun _ : Unit ↦ μ[|s]) ()).real {u} := by
  refine ⟨fun h μ _ hμ ↦ (forall_speaker_real_singleton_le_iff hα hμ hne hs).2
      ((isOptimalAssertion_iff_forall_measure hinf (mem_range_self u) hs).1 h μ),
    fun h ↦ (isOptimalAssertion_iff_exists_speaker hα hne hs).2
      ⟨Measure.count, inferInstance, fun w ↦ by simp, h _ inferInstance fun w ↦ by simp⟩⟩

end Implicature
