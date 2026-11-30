module

public import Studies.TesslerGoodman2019
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tessler and Goodman (2022): Warm (for Winter)

[tessler-goodman-2022] give a gradable adjective the meaning of [kennedy-2007]: *tall* holds of a
degree `x` at a threshold `θ` when `x > θ`. Their literal listener knows the comparison class,
holds its distribution of degrees as her prior and a uniform prior on the threshold, and keeps
her belief about the degree. That belief reweights the prior of the comparison class by the
distance of the degree from the lower end of the threshold's range. With the degrees in the unit
interval it is the interpretation model of [tessler-goodman-2019], whose generic has the same
meaning with prevalence as the degree.

A speaker who knows the degree and chooses between *tall* and silence prefers *tall* exactly
when the degree exceeds the mean of the comparison class. The listener's belief depends on the
lower end of the threshold's range, and as that end recedes hearing *tall* returns the prior.

## Implementation notes

* The degrees of a comparison class are finitely many, each with a real value, and the prior of
  the class is a measure on them, where a density on the reals is usual.
* The threshold prior is Lebesgue measure on the interval `[a, b]`, not normalized: the listener
  normalizes.
* *Short* holds at a threshold above the degree. One threshold serves both adjectives, since a
  listener who hears one of them consults only its own.
* [lassiter-goodman-2013] and [lassiter-goodman-2017] have the pragmatic listener infer the
  threshold. They note that a literal listener who integrates it out interprets weakly when the
  range of possible degrees is wide.

## TODO

* The pragmatic listener who infers the comparison class together with the degree, and the
  interaction of the adjective's polarity with the expectations about the category.
* The experiments.

## References

* [tessler-goodman-2022]
* [tessler-goodman-2019]
* [lassiter-goodman-2013]
* [lassiter-goodman-2017]
* [kennedy-2007]
-/

@[expose] public section

namespace TesslerGoodman2022

open MeasureTheory ProbabilityTheory RSA Filter
open scoped Topology

/-- The speaker's choices: the two adjectives, or saying nothing. -/
inductive Utterance
  | tall
  | short
  | silence
  deriving DecidableEq, Fintype

instance : MeasurableSpace Utterance := ⊤

instance : MeasurableSingletonClass Utterance := ⟨fun _ ↦ trivial⟩

variable {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
  (μ : Measure D) (val : D → ℝ) (a b : ℝ)

/-- (4): the meaning of an utterance at a threshold. *Tall* holds of the degrees above the
threshold, *short* of those below it, and silence of every degree. -/
def thresholdMeaning : Utterance → Set (D × ℝ)
  | .tall => {p | p.2 < val p.1}
  | .short => {p | val p.1 < p.2}
  | .silence => Set.univ

/-- (4), (5): the literal listener of a comparison class with prior `μ` conditions the prior and
a threshold uniform on `[a, b]` on the truth of the utterance, and keeps her belief about the
degree. -/
noncomputable def literal : Kernel Utterance D :=
  (literalListener (μ.prod (volume.restrict (Set.Icc a b))) (thresholdMeaning val)).fst

/-- The measure of the thresholds in `[a, b]` at which an utterance holds of a degree. -/
def degree : Utterance → D → ℝ
  | .tall, x => val x - a
  | .short, x => b - val x
  | .silence, _ => b - a

instance : IsFiniteKernel (literal μ val a b) :=
  inferInstanceAs (IsFiniteKernel (Kernel.fst (Kernel.ofDensity _ _)))

variable {μ val a b} {x : D}

private theorem restrict_Icc_Iio {v : ℝ} (hv : v ≤ b) :
    (volume.restrict (Set.Icc a b)) (Set.Iio v) = ENNReal.ofReal (v - a) := by
  have : Set.Iio v ∩ Set.Icc a b = Set.Ico a v := by
    ext θ
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans hv⟩⟩
  rw [Measure.restrict_apply measurableSet_Iio, this, Real.volume_Ico]

private theorem restrict_Icc_Ioi {v : ℝ} (hv : a ≤ v) :
    (volume.restrict (Set.Icc a b)) (Set.Ioi v) = ENNReal.ofReal (b - v) := by
  have : Set.Ioi v ∩ Set.Icc a b = Set.Ioc v b := by
    ext θ
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hv.trans h.1.le, h.2⟩⟩
  rw [Measure.restrict_apply measurableSet_Ioi, this, Real.volume_Ioc]

/-- The literal listener reweights the prior of the comparison class by the measure of the
thresholds at which the utterance holds. -/
theorem literal_apply (h : ∀ y, a ≤ val y ∧ val y ≤ b) (u : Utterance) :
    literal μ val a b u = gradedListener μ (degree val a b) u := by
  have hmeas : MeasurableSet (thresholdMeaning val u) := by
    cases u
    · exact measurableSet_lt measurable_snd ((measurable_of_countable val).comp measurable_fst)
    · exact measurableSet_lt ((measurable_of_countable val).comp measurable_fst) measurable_snd
    · exact MeasurableSet.univ
  rw [literal, Kernel.fst_apply]
  refine (literalListener_prod_fst_eq_gradedListener _ _ _ _ hmeas).trans ?_
  rw [gradedListener, gradedListener, Kernel.ofDensity_apply, Kernel.ofDensity_apply]
  congr 2
  funext y
  congr 1
  cases u
  · show (volume.restrict (Set.Icc a b)).real (Set.Iio (val y)) = val y - a
    rw [measureReal_def, restrict_Icc_Iio (h y).2, ENNReal.toReal_ofReal (sub_nonneg.2 (h y).1)]
  · show (volume.restrict (Set.Icc a b)).real (Set.Ioi (val y)) = b - val y
    rw [measureReal_def, restrict_Icc_Ioi (h y).1, ENNReal.toReal_ofReal (sub_nonneg.2 (h y).2)]
  · show (volume.restrict (Set.Icc a b)).real Set.univ = b - a
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.2 ((h y).1.trans (h y).2))]

/-- With the degrees in the unit interval, hearing *tall* is hearing the generic of
[tessler-goodman-2019] with the degree as the prevalence. -/
theorem literal_tall_eq_interpretation (h : ∀ y, 0 ≤ val y ∧ val y ≤ 1) :
    literal μ val 0 1 .tall = TesslerGoodman2019.interpretation μ val .generic := by
  rw [literal_apply h, TesslerGoodman2019.interpretation, gradedListener, gradedListener,
    Kernel.ofDensity_apply, Kernel.ofDensity_apply]
  congr 2
  funext y
  simp [degree, TesslerGoodman2019.degree]

omit [MeasurableSingletonClass D] in
/-- As the lower end of the threshold's range recedes, the belief of the literal listener who
hears *tall* tends to her prior. -/
theorem tendsto_literal_tall_real_singleton (x : D) :
    Tendsto (fun a ↦ (val x - a) * μ.real {x} / ((∑ y, val y * μ.real {y}) - a)) atBot
      (𝓝 (μ.real {x})) := by
  set M := ∑ y, val y * μ.real {y}
  have hden : Tendsto (fun a : ℝ ↦ M - a) atBot atTop :=
    (tendsto_atTop_add_const_left _ M tendsto_neg_atBot_atTop).congr
      fun a ↦ (sub_eq_add_neg M a).symm
  have hlim : Tendsto (fun a : ℝ ↦ (1 + (val x - M) / (M - a)) * μ.real {x}) atBot
      (𝓝 ((1 + 0) * μ.real {x})) :=
    ((tendsto_const_nhds.div_atTop hden).const_add 1).mul_const _
  rw [add_zero, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot M] with a ha
  have : M - a ≠ 0 := (sub_pos.2 ha).ne'
  field_simp
  ring

variable [IsProbabilityMeasure μ]

private theorem sum_sub_mul (c : ℝ) :
    ∑ y, (val y - c) * μ.real {y} = (∑ y, val y * μ.real {y}) - c := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_measureReal_singleton, Finset.coe_univ,
    probReal_univ, mul_one]

-- after *tall* the listener's belief depends on the lower end of the threshold's range
theorem literal_tall_real_singleton (h : ∀ y, a ≤ val y ∧ val y ≤ b) (x : D) :
    (literal μ val a b .tall).real {x} =
      (val x - a) * μ.real {x} / ((∑ y, val y * μ.real {y}) - a) := by
  rw [literal_apply h, gradedListener_real_singleton (m := degree val a b) (u := .tall)
    fun y ↦ sub_nonneg.2 (h y).1]
  simp only [degree]
  rw [sum_sub_mul]

/-- The speaker prefers *tall* to silence exactly when the degree exceeds the mean of the
comparison class. -/
theorem speaker_silence_lt_tall_iff {α : ℝ} (hα : 0 < α) (hab : a < b)
    (h : ∀ y, a ≤ val y ∧ val y ≤ b) (hx : μ {x} ≠ 0) (hax : a < val x) :
    (speaker α 0 (literal μ val a b) Measure.dirac x).real {.silence} <
        (speaker α 0 (literal μ val a b) Measure.dirac x).real {.tall} ↔
      ∑ y, val y * μ.real {y} < val x := by
  have hμ : 0 < μ.real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
  have hs : literal μ val a b .silence {x} ≠ 0 := by
    rw [literal_apply h]
    exact gradedListener_apply_singleton_ne_zero_iff.2 ⟨sub_pos.2 hab, hx⟩
  have ht : literal μ val a b .tall {x} ≠ 0 := by
    rw [literal_apply h]
    exact gradedListener_apply_singleton_ne_zero_iff.2 ⟨sub_pos.2 hax, hx⟩
  have hM : 0 < (∑ y, val y * μ.real {y}) - a := by
    rw [← sum_sub_mul]
    exact (mul_pos (sub_pos.2 hax) hμ).trans_le <| Finset.single_le_sum
      (fun y _ ↦ mul_nonneg (sub_nonneg.2 (h y).1) measureReal_nonneg) (Finset.mem_univ x)
  have hsil : (literal μ val a b .silence).real {x} = μ.real {x} := by
    rw [literal_apply h, gradedListener_real_singleton (m := degree val a b) (u := .silence)
      fun _ ↦ (sub_pos.2 hab).le]
    simp only [degree]
    rw [← Finset.mul_sum, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, mul_one,
      mul_div_cancel_left₀ _ (sub_pos.2 hab).ne']
  rw [speaker_dirac_real_singleton_lt_iff_log hα hs ht]
  simp only [Pi.zero_apply, sub_zero]
  rw [← measureReal_def, ← measureReal_def, hsil, literal_tall_real_singleton h,
    Real.log_lt_log_iff hμ (div_pos (mul_pos (sub_pos.2 hax) hμ) hM), lt_div_iff₀ hM,
    mul_comm (μ.real {x}), mul_lt_mul_iff_left₀ hμ, sub_lt_sub_iff_right]

end TesslerGoodman2022
