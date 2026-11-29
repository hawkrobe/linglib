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
* `RSA.formCost`, `RSA.stateCost`: the cost of an utterance and of a state against the literal
  listener.

## Main results

* `RSA.speaker_ofHarmony_iff`, `RSA.hearer_ofHarmony_iff`: the two sides of the preferences of
  the harmony are the orders of the speaker's and of the listener's probabilities.
* `RSA.mem_strongOptimalSet_generator`: the strongly optimal pairs are those of mutually most
  probable utterance and state.
* `RSA.harmony_literalListener`: against the literal listener the weight at a pair of the
  generator is a factor of the utterance times a factor of the state.
* `RSA.strongOptimalSet_harmony_literalListener`, `RSA.superoptimalSet_harmony_literalListener`:
  strong and weak bidirection under the weight are then those under a cost of the utterances and
  a cost of the states.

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

/-! ### Against the literal listener -/

section Literal

variable [DiscreteMeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]

/-- The cost of an utterance against the literal listener: its weight on the ratio scale, a
greater weight being a lesser cost. It rises with the utterance's cost and with the prior mass of
its extension. -/
noncomputable def formCost (α : ℝ) (C : U → ℝ) (μ : Measure W) (sem : U → Set W) (u : U) :
    ℝ≥0∞ᵒᵈ :=
  toDual (ratioScale α C μ sem {u})

/-- The cost of a state: its prior mass, a greater mass being a lesser cost. -/
def stateCost (μ : Measure W) (w : W) : ℝ≥0∞ᵒᵈ := toDual (μ {w})

omit [Fintype W] [MeasurableSingletonClass W] [IsFiniteMeasure μ] in
/-- Against the literal listener the speaker's weight at a pair of the generator is a factor of
the utterance times a factor of the state. -/
theorem harmony_literalListener (hα : 0 ≤ α) (h : w ∈ sem u) :
    harmony α C (literalListener μ sem) (u, w) =
      toDual (ratioScale α C μ sem {u} * μ {w} ^ α) := by
  change toDual (literalListener μ sem u {w} ^ α * _) = _
  rw [literalListener_apply_singleton μ sem h, ENNReal.mul_rpow_of_nonneg _ _ hα,
    ratioScale_apply_singleton]
  congr 1
  ring

omit [Fintype W] [MeasurableSingletonClass W] [DiscreteMeasurableSpace W] in
private theorem rpow_singleton_ne_zero (hμ : ∀ w, μ {w} ≠ 0) (w : W) : μ {w} ^ α ≠ 0 :=
  (ENNReal.rpow_pos (pos_iff_ne_zero.2 (hμ w)) (measure_ne_top _ _)).ne'

omit [Fintype W] [MeasurableSingletonClass W] [DiscreteMeasurableSpace W] [IsFiniteMeasure μ] in
private theorem ratioScale_singleton_ne_top (hα : 0 < α) (hμ : ∀ w, μ {w} ≠ 0) (h : w ∈ sem u) :
    ratioScale α C μ sem {u} ≠ ∞ :=
  ratioScale_apply_ne_top hα.le fun v hv ↦ by
    rw [Set.mem_singleton_iff.1 hv]
    exact fun h0 ↦ hμ w (measure_mono_null (Set.singleton_subset_iff.2 h) h0)

variable (hα : 0 < α) (hμ : ∀ w, μ {w} ≠ 0) {q p : U × W}

include hα hμ

omit [Fintype W] [MeasurableSingletonClass W] in
/-- On the generator the speaker prefers the utterance of lesser cost. -/
theorem speaker_harmony_literalListener_iff (hq : q ∈ generator sem) (hp : p ∈ generator sem) :
    (ofHarmony (harmony α C (literalListener μ sem))).speaker q p ↔
      (ofCosts (formCost α C μ sem) (stateCost μ)).speaker q p := by
  obtain ⟨u', w'⟩ := q
  obtain ⟨u, w⟩ := p
  refine and_congr_right fun (h : w' = w) ↦ ?_
  subst h
  rw [harmony_literalListener hα.le (mem_generator.1 hq),
    harmony_literalListener hα.le (mem_generator.1 hp)]
  exact ENNReal.mul_lt_mul_iff_left (rpow_singleton_ne_zero hμ w')
    (ENNReal.rpow_ne_top_of_nonneg hα.le (measure_ne_top _ _))

omit [Fintype W] [MeasurableSingletonClass W] in
/-- On the generator the hearer prefers the state of greater prior mass. -/
theorem hearer_harmony_literalListener_iff (hq : q ∈ generator sem) (hp : p ∈ generator sem) :
    (ofHarmony (harmony α C (literalListener μ sem))).hearer q p ↔
      (ofCosts (formCost α C μ sem) (stateCost μ)).hearer q p := by
  obtain ⟨u', w'⟩ := q
  obtain ⟨u, w⟩ := p
  refine and_congr_right fun (h : u' = u) ↦ ?_
  subst h
  rw [harmony_literalListener hα.le (mem_generator.1 hq),
    harmony_literalListener hα.le (mem_generator.1 hp)]
  change ratioScale α C μ sem {u'} * μ {w} ^ α < ratioScale α C μ sem {u'} * μ {w'} ^ α ↔
    μ {w} < μ {w'}
  rw [ENNReal.mul_lt_mul_iff_right (by simp [hα.not_gt, Real.exp_pos])
    (ratioScale_singleton_ne_top hα hμ (mem_generator.1 hp)), ENNReal.rpow_lt_rpow_iff hα]

omit [Fintype W] [MeasurableSingletonClass W] in
/-- Against the literal listener, strong bidirection on the generator under the speaker's weight
is strong bidirection under the cost of the utterances and the cost of the states. -/
theorem strongOptimalSet_harmony_literalListener :
    strongOptimalSet (generator sem) (ofHarmony (harmony α C (literalListener μ sem))) =
      strongOptimalSet (generator sem) (ofCosts (formCost α C μ sem) (stateCost μ)) :=
  strongOptimalSet_congr fun _ hq _ hp ↦
    or_congr (speaker_harmony_literalListener_iff hα hμ hq hp)
      (hearer_harmony_literalListener_iff hα hμ hq hp)

omit [MeasurableSingletonClass W] in
/-- Against the literal listener, weak bidirection on the generator under the speaker's weight is
weak bidirection under the cost of the utterances and the cost of the states. -/
theorem superoptimalSet_harmony_literalListener :
    superoptimalSet (generator sem) (ofHarmony (harmony α C (literalListener μ sem))) =
      superoptimalSet (generator sem) (ofCosts (formCost α C μ sem) (stateCost μ)) :=
  superoptimalSet_congr (fun _ hq _ hp ↦
    or_congr (speaker_harmony_literalListener_iff hα hμ hq hp)
      (hearer_harmony_literalListener_iff hα hμ hq hp))
    (wellFoundedOn_ofHarmony (Set.toFinite _).isWF)

end Literal

end RSA
