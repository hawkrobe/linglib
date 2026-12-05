module

public import Linglib.Pragmatics.RSA.Recursion

/-!
# Odds ratios

For a family of measures `κ : X → Measure Y`, the odds ratio at two indices `x`, `x'` and two points
`y`, `y'` is `κ x {y} * κ x' {y'} / (κ x {y'} * κ x' {y})`: the odds of `y` against `y'` under
`κ x`, over the same odds under `κ x'`. It measures how strongly the family associates `x` with `y`
and `x'` with `y'`, and it is unchanged when a row or a column of the table `κ x {y}` is rescaled.

Bayes' rule rescales by the prior and a normalizer, so the odds ratio of a listener is that of her
speaker, with indices and points exchanged. The speaker who knows the state rescales by the cost
weight and a normalizer after raising each entry to the power of her rationality `α`, so her odds
ratio is that of her listener to the power `α`. One level of the recursion therefore raises every
odds ratio to the power `α`, and `n` levels to the power `α ^ n`: the recursion strengthens an
association when `α` exceeds one, keeps it when `α` is one, and weakens it otherwise.

## Main definitions

* `RSA.oddsRatio`: the odds ratio of a family of measures.

## Main results

* `RSA.oddsRatio_listener`: the odds ratio of a listener is that of her speaker.
* `RSA.oddsRatio_speaker_dirac`: the odds ratio of the speaker who knows the state is that of her
  listener to the power `α`.
* `RSA.oddsRatio_iterate_recurse_id_dirac`: `n` levels of the recursion raise an odds ratio to the
  power `α ^ n`.

## References

* [bergen-levy-goodman-2016]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace RSA

section Defs

variable {X Y : Type*} [MeasurableSpace Y] {κ : X → Measure Y} {x x' : X} {y y' : Y}

/-- The odds ratio of a family of measures: the odds of `y` against `y'` under `κ x`, over the
odds of `y` against `y'` under `κ x'`. -/
noncomputable def oddsRatio (κ : X → Measure Y) (x x' : X) (y y' : Y) : ℝ :=
  (κ x).real {y} * (κ x').real {y'} / ((κ x).real {y'} * (κ x').real {y})

theorem oddsRatio_nonneg : 0 ≤ oddsRatio κ x x' y y' := by
  unfold oddsRatio
  positivity

theorem oddsRatio_swap_left (κ : X → Measure Y) (x x' : X) (y y' : Y) :
    oddsRatio κ x' x y y' = (oddsRatio κ x x' y y')⁻¹ := by
  rw [oddsRatio, oddsRatio, inv_div, mul_comm, mul_comm ((κ x').real {y'})]

theorem oddsRatio_swap_right (κ : X → Measure Y) (x x' : X) (y y' : Y) :
    oddsRatio κ x x' y' y = (oddsRatio κ x x' y y')⁻¹ := by
  rw [oddsRatio, oddsRatio, inv_div]

/-- Two measures that are probability measures on the pair `y`, `y'` have an odds ratio above one
exactly when the first gives `y` more mass than the second. -/
theorem one_lt_oddsRatio_iff (h : (κ x).real {y} + (κ x).real {y'} = 1)
    (h' : (κ x').real {y} + (κ x').real {y'} = 1) (hy' : (κ x).real {y'} ≠ 0)
    (hy : (κ x').real {y} ≠ 0) :
    1 < oddsRatio κ x x' y y' ↔ (κ x').real {y} < (κ x).real {y} := by
  have h₁ : 0 < (κ x).real {y'} := measureReal_nonneg.lt_of_ne' hy'
  have h₂ : 0 < (κ x').real {y} := measureReal_nonneg.lt_of_ne' hy
  rw [oddsRatio, one_lt_div (mul_pos h₁ h₂), eq_sub_of_add_eq' h, eq_sub_of_add_eq' h']
  constructor <;> intro <;> nlinarith

end Defs

/-- The odds ratio of a table whose rows and columns are rescaled, with a zero entry wherever a
scaling factor is zero, is the odds ratio of the table. -/
private theorem scaled_div {a b c d e f N N' : ℝ} (he : e ≠ 0) (hf : f ≠ 0) (hN : N = 0 → a = 0)
    (hN' : N' = 0 → d = 0) :
    e * a / N * (f * d / N') / (f * c / N * (e * b / N')) = a * d / (b * c) := by
  rcases eq_or_ne N 0 with h | h
  · simp [hN h]
  rcases eq_or_ne N' 0 with h' | h'
  · simp [hN' h']
  rw [show e * a / N * (f * d / N') = a * d * (e * f) / (N * N') by ring,
    show f * c / N * (e * b / N') = b * c * (e * f) / (N * N') by ring,
    div_div_div_cancel_right₀ (mul_ne_zero h h'), mul_div_mul_right _ _ (mul_ne_zero he hf)]

variable {W U : Type*} [MeasurableSpace W] [Fintype W] [MeasurableSingletonClass W]
  [MeasurableSpace U] {u u' : U} {w w' : W}

/-- Bayes' rule keeps odds ratios: the listener associates an utterance with a state as strongly
as her speaker associates the state with the utterance. -/
theorem oddsRatio_listener [Countable U] [MeasurableSingletonClass U] (μ : Measure W)
    [IsFiniteMeasure μ] (S : W → Measure U) [∀ w, IsFiniteMeasure (S w)] (hw : μ {w} ≠ 0)
    (hw' : μ {w'} ≠ 0) :
    oddsRatio (listener μ S) u u' w w' = oddsRatio S w w' u u' := by
  have hsum {u : U} {w : W} (h : ∑ v, μ.real {v} * (S v).real {u} = 0) (hw : μ {w} ≠ 0) :
      (S w).real {u} = 0 :=
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_nonneg measureReal_nonneg
      measureReal_nonneg).1 h w (Finset.mem_univ w))).resolve_left
        (ENNReal.toReal_pos hw (measure_ne_top _ _)).ne'
  simp only [oddsRatio, listener_real_singleton]
  exact scaled_div (ENNReal.toReal_pos hw (measure_ne_top _ _)).ne'
    (ENNReal.toReal_pos hw' (measure_ne_top _ _)).ne' (hsum · hw) (hsum · hw')

variable [Fintype U] [MeasurableSingletonClass U] {α : ℝ}

/-- The speaker who knows the state associates a state with an utterance as strongly as her
listener associates the utterance with the state, to the power of her rationality; the costs
cancel. -/
theorem oddsRatio_speaker_dirac (hα : 0 ≤ α) (C : U → ℝ) (L : Kernel U W) [IsFiniteKernel L] :
    oddsRatio (speaker α C L Measure.dirac) w w' u u' = oddsRatio L u u' w w' ^ α := by
  have hsum {u : U} {w : W}
      (h : ∑ v, Real.exp (-(α * C v)) * (L v {w} ^ α).toReal = 0) : (L u {w} ^ α).toReal = 0 :=
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_nonneg (Real.exp_pos _).le
      ENNReal.toReal_nonneg).1 h u (Finset.mem_univ u))).resolve_left (Real.exp_pos _).ne'
  simp only [oddsRatio, speaker_dirac_real_singleton hα, mul_comm (ENNReal.toReal _) (Real.exp _)]
  refine (scaled_div (Real.exp_pos _).ne' (Real.exp_pos _).ne' hsum hsum).trans ?_
  simp only [← ENNReal.toReal_rpow, ← measureReal_def]
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow measureReal_nonneg
    measureReal_nonneg, Real.mul_rpow measureReal_nonneg measureReal_nonneg]

variable {μ : Measure W} [IsFiniteMeasure μ] {C : U → ℝ} {L : Kernel U W} [IsFiniteKernel L]

/-- When the speaker knows the state, one level of the recursion raises every odds ratio to the
power of her rationality. -/
theorem oddsRatio_recurse_id_dirac (hα : 0 ≤ α) (hw : μ {w} ≠ 0) (hw' : μ {w'} ≠ 0) :
    oddsRatio (recurse μ Kernel.id Measure.dirac α C L) u u' w w' = oddsRatio L u u' w w' ^ α := by
  rw [recurse_id_dirac, oddsRatio_listener μ _ hw hw', oddsRatio_speaker_dirac hα]

/-- When the speaker knows the state, `n` levels of the recursion raise every odds ratio to the
power `α ^ n`. -/
theorem oddsRatio_iterate_recurse_id_dirac (hα : 0 ≤ α) (hw : μ {w} ≠ 0) (hw' : μ {w'} ≠ 0)
    (n : ℕ) :
    oddsRatio ((recurse μ Kernel.id Measure.dirac α C)^[n] L) u u' w w' =
      oddsRatio L u u' w w' ^ α ^ n := by
  induction n with
  | zero => rw [pow_zero, Real.rpow_one, Function.iterate_zero, id]
  | succ n ih =>
    rw [Function.iterate_succ_apply', oddsRatio_recurse_id_dirac hα hw hw', ih,
      ← Real.rpow_mul oddsRatio_nonneg, pow_succ]

end RSA
