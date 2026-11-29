module

public import Linglib.Pragmatics.BidirectionalOT.Basic
public import Linglib.Pragmatics.Probabilistic.Literal

/-!
# The preferences of the rational speaker and her listener

The speaker of the Rational Speech Act model who knows the state weighs an utterance by its
listener's mass at the state to the power of her rationality, times a factor of its cost. This
weight is a harmony on the pairs of an utterance and a state, a greater weight being more
harmonic. Compared between the utterances of a state it orders them as the speaker's
probabilities do, and compared between the states of an utterance as the listener's do. The
strongly optimal pairs of the generator of the denotations are then the pairs of an utterance and
a state true of it at which the utterance is a most probable one for the speaker and the state a
most probable one for the listener.

## Main definitions

* `RSA.generator`: the pairs of an utterance and a state where it is true.
* `RSA.harmony`: the speaker's weight for an utterance at a state.

## Main results

* `RSA.speaker_ofHarmony_iff`, `RSA.hearer_ofHarmony_iff`: the two sides of the preferences of
  the harmony are the orders of the speaker's and of the listener's probabilities.
* `RSA.mem_strongOptimalSet_generator`: the strongly optimal pairs are those of mutually most
  probable utterance and state.

## References

* [frank-goodman-2012]
* [blutner-2000]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BidirectionalOT BidirectionalOT.Preferences OrderDual
open scoped ENNReal

namespace RSA

variable {W U : Type*} {sem : U → Set W} {α : ℝ} {C : U → ℝ} {u u' : U} {w w' : W}

/-- The generator of a denotation: the pairs of an utterance and a state where it is true. -/
def generator (sem : U → Set W) : Set (U × W) := {p | p.2 ∈ sem p.1}

@[simp] theorem mem_generator : (u, w) ∈ generator sem ↔ w ∈ sem u := .rfl

variable [MeasurableSpace W] [MeasurableSpace U] {L : Kernel U W}

/-- The weight of an utterance for a speaker who knows the state, as a harmony: a greater weight
is more harmonic. -/
noncomputable def harmony (α : ℝ) (C : U → ℝ) (L : U → Measure W) (p : U × W) : ℝ≥0∞ᵒᵈ :=
  toDual (L p.1 {p.2} ^ α * ENNReal.ofReal (Real.exp (-(α * C p.1))))

/-- The hearer's side of the harmony prefers the state the listener finds more probable. -/
theorem hearer_ofHarmony_iff (hα : 0 < α) :
    (ofHarmony (harmony α C L)).hearer (u, w') (u, w) ↔ L u {w} < L u {w'} := by
  refine (and_iff_right rfl).trans ?_
  change L u {w} ^ α * _ < L u {w'} ^ α * _ ↔ _
  rw [ENNReal.mul_lt_mul_iff_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top, ENNReal.rpow_lt_rpow_iff hα]

variable [Fintype W] [MeasurableSingletonClass W] [Fintype U] [MeasurableSingletonClass U]

/-- The speaker's side of the harmony prefers the utterance she finds more probable. -/
theorem speaker_ofHarmony_iff [IsFiniteKernel L] (hα : 0 ≤ α) :
    (ofHarmony (harmony α C L)).speaker (u', w) (u, w) ↔
      (speaker α C L Measure.dirac w).real {u} < (speaker α C L Measure.dirac w).real {u'} := by
  rw [speaker_dirac_real_singleton_lt_iff hα]
  exact and_iff_right rfl

/-- The strongly optimal pairs of the generator are the pairs of a state where the utterance is
true, at which no true utterance is more probable for the speaker and no state of the utterance
more probable for the listener. -/
theorem mem_strongOptimalSet_generator [IsFiniteKernel L] (hα : 0 < α) :
    (u, w) ∈ strongOptimalSet (generator sem) (ofHarmony (harmony α C L)) ↔
      w ∈ sem u ∧
        (∀ u', w ∈ sem u' → (speaker α C L Measure.dirac w).real {u'} ≤
          (speaker α C L Measure.dirac w).real {u}) ∧
        ∀ w' ∈ sem u, L u {w'} ≤ L u {w} := by
  rw [mem_strongOptimalSet]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine ⟨fun h u' hu' ↦ not_lt.1 fun hlt ↦
      h (u', w) hu' ((speaker_ofHarmony_iff hα.le).2 hlt), ?_⟩
    rintro h ⟨u', w'⟩ hq hs
    obtain rfl : w' = w := hs.1
    exact (h u' hq).not_gt ((speaker_ofHarmony_iff hα.le).1 hs)
  · refine ⟨fun h w' hw' ↦ not_lt.1 fun hlt ↦ h (u, w') hw' ((hearer_ofHarmony_iff hα).2 hlt), ?_⟩
    rintro h ⟨u', w'⟩ hq hs
    obtain rfl : u' = u := hs.1
    exact (h w' hq).not_gt ((hearer_ofHarmony_iff hα).1 hs)

end RSA
