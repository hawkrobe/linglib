module

public import Linglib.Pragmatics.RSA.Speaker
public import Linglib.Pragmatics.RSA.Latent
public import Studies.Cohen1999
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tessler and Goodman (2019): The Language of Generalization

[tessler-goodman-2019] give a generic sentence the meaning that the prevalence `p` of the
property in the kind exceeds a threshold `θ`, with the threshold uniform and unknown, as
[lassiter-goodman-2017] do for gradable adjectives. A listener who marginalizes the threshold
weights each prevalence by the chance that it exceeds a uniform threshold, which is the
prevalence itself. The listener's prior is the prevalence prior: here a probability measure on
the kinds of a comparison class, each with its prevalence.

Hearing the generic, the listener's belief in a kind is its prior weight times its prevalence,
divided by the mean prevalence of the class; hearing nothing, it is the prior. A speaker who
knows the kind and chooses between the generic and silence, so as to bring the listener to that
kind, prefers the generic exactly when the kind's prevalence exceeds the mean prevalence of the
class, and endorses it at a rate that is a logistic function of the logarithm of their ratio.

## Implementation notes

* The states are the kinds of a comparison class and the prior is a measure on them, so that
  the prevalence prior of the paper is the distribution of `prev` under it. The paper's prior
  is a density on the unit interval.
* The interpretation model is stated on the degree `prev k`, with silence at degree one. It is
  the belief about the kind of a literal listener of the threshold meaning whose threshold is
  uniform on the unit interval and independent of the kind.
* The speaker knows the kind, has no utterance costs, and chooses between two utterances.

## TODO

* The experiments and the fixed-threshold comparison model are not formalized.
* The habitual and causal applications use the same model on other scales.

## References

* [tessler-goodman-2019]
* [lassiter-goodman-2017]
* [cohen-1999a]
-/

@[expose] public section

namespace TesslerGoodman2019

open MeasureTheory ProbabilityTheory RSA

/-- The two choices of the endorsement model: the generic sentence, or saying nothing. -/
inductive Utterance
  | generic
  | silence
  deriving DecidableEq, Fintype

instance : MeasurableSpace Utterance := ⊤

instance : MeasurableSingletonClass Utterance := ⟨fun _ ↦ trivial⟩

-- (1), (2): under a threshold uniform on the unit interval, a prevalence `p` exceeds the
-- threshold with probability `p`
theorem volume_restrict_Iio {p : ℝ} (h₁ : p ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iio p) = ENNReal.ofReal p := by
  have : Set.Iio p ∩ Set.Icc 0 1 = Set.Ico 0 p := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans h₁⟩⟩
  rw [Measure.restrict_apply measurableSet_Iio, this, Real.volume_Ico, sub_zero]

variable {K : Type*} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  (μ : Measure K) (prev : K → ℝ)

/-- The degree to which an utterance holds of a kind: the prevalence for the generic, and one
for silence. -/
def degree : Utterance → K → ℝ
  | .generic, k => prev k
  | .silence, _ => 1

/-- (1): the interpretation model reweights the prior over kinds by the degree of the
utterance. -/
noncomputable def interpretation : Kernel Utterance K := gradedListener μ (degree prev)

instance : IsFiniteKernel (interpretation μ prev) :=
  inferInstanceAs (IsFiniteKernel (gradedListener _ _))

/-- (1): the meaning of an utterance at a threshold. The generic holds of the kinds whose
prevalence exceeds the threshold, and silence of every kind. -/
def thresholdMeaning : Utterance → Set (K × ℝ)
  | .generic => {p | p.2 < prev p.1}
  | .silence => Set.univ

/-- A literal listener of the threshold meaning, with the threshold uniform on the unit interval
and independent of the kind, believes of the kinds what the interpretation model does. -/
theorem literalListener_prod_fst_eq_interpretation (h₀ : ∀ k, 0 ≤ prev k) (h₁ : ∀ k, prev k ≤ 1) (u : Utterance) :
    (literalListener (μ.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (thresholdMeaning prev) u).fst = interpretation μ prev u := by
  have hmeas : MeasurableSet (thresholdMeaning prev u) := by
    cases u
    · exact measurableSet_lt measurable_snd ((measurable_of_countable prev).comp measurable_fst)
    · exact MeasurableSet.univ
  rw [literalListener_prod_fst_eq_gradedListener _ _ _ _ hmeas, interpretation, gradedListener,
    gradedListener, Kernel.ofDensity_apply, Kernel.ofDensity_apply]
  congr 2
  funext k
  congr 1
  cases u
  · show (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iio (prev k)) = prev k
    rw [measureReal_def, volume_restrict_Iio (h₁ k), ENNReal.toReal_ofReal (h₀ k)]
  · show (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1
    simp

/-- The mean prevalence of the comparison class. -/
noncomputable def meanPrev : ℝ := ∑ k, prev k * μ.real {k}

/-- (3): the endorsement model, a speaker who knows the kind and weights each utterance by the
interpretation model's belief in it. -/
noncomputable def endorsement (α : ℝ) : K → Measure Utterance :=
  speaker α 0 (interpretation μ prev) Measure.dirac

variable {μ prev} [IsProbabilityMeasure μ] {k : K}

theorem interpretation_generic_real_singleton (h : ∀ k, 0 ≤ prev k) (k : K) :
    (interpretation μ prev .generic).real {k} = prev k * μ.real {k} / meanPrev μ prev :=
  gradedListener_real_singleton (m := degree prev) (u := Utterance.generic) h k

theorem interpretation_silence_real_singleton (k : K) :
    (interpretation μ prev .silence).real {k} = μ.real {k} := by
  rw [interpretation, gradedListener_real_singleton (m := degree prev) (u := Utterance.silence)
    (fun _ ↦ zero_le_one)]
  simp [degree, sum_measureReal_singleton]

omit [MeasurableSingletonClass K] in
theorem meanPrev_pos (h : ∀ k, 0 ≤ prev k) (hk : μ {k} ≠ 0) (hp : 0 < prev k) :
    0 < meanPrev μ prev :=
  (mul_pos hp (ENNReal.toReal_pos hk (measure_ne_top _ _))).trans_le <|
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (h j) measureReal_nonneg) (Finset.mem_univ k)

/-- The speaker prefers the generic to silence exactly when the prevalence in the kind exceeds
the mean prevalence of the comparison class. -/
theorem endorsement_silence_lt_generic_iff {α : ℝ} (hα : 0 < α) (h : ∀ k, 0 ≤ prev k)
    (hk : μ {k} ≠ 0) (hp : 0 < prev k) :
    (endorsement μ prev α k).real {.silence} < (endorsement μ prev α k).real {.generic} ↔
      meanPrev μ prev < prev k := by
  have hμ : 0 < μ.real {k} := ENNReal.toReal_pos hk (measure_ne_top _ _)
  have hm := meanPrev_pos h hk hp
  have hs : interpretation μ prev .silence {k} ≠ 0 :=
    gradedListener_apply_singleton_ne_zero_iff.2 ⟨zero_lt_one, hk⟩
  have hg : interpretation μ prev .generic {k} ≠ 0 :=
    gradedListener_apply_singleton_ne_zero_iff.2 ⟨hp, hk⟩
  rw [endorsement, speaker_dirac_real_singleton_lt_iff_log hα hs hg]
  simp only [Pi.zero_apply, sub_zero]
  rw [← measureReal_def, ← measureReal_def, interpretation_silence_real_singleton,
    interpretation_generic_real_singleton h,
    Real.log_lt_log_iff hμ (div_pos (mul_pos hp hμ) hm), lt_div_iff₀ hm,
    mul_comm (μ.real {k}), mul_lt_mul_iff_left₀ hμ]

/-- The rate at which the speaker endorses the generic is a logistic function of the logarithm
of the ratio of the kind's prevalence to the mean prevalence of the comparison class. -/
theorem endorsement_real_generic {α : ℝ} (hα : 0 < α) (h : ∀ k, 0 ≤ prev k) (hk : μ {k} ≠ 0)
    (hp : 0 < prev k) :
    (endorsement μ prev α k).real {.generic} =
      Real.sigmoid (α * Real.log (prev k / meanPrev μ prev)) := by
  have hμ : 0 < μ.real {k} := ENNReal.toReal_pos hk (measure_ne_top _ _)
  have hm := meanPrev_pos h hk hp
  have hs : interpretation μ prev .silence {k} ≠ 0 :=
    gradedListener_apply_singleton_ne_zero_iff.2 ⟨zero_lt_one, hk⟩
  have hg : interpretation μ prev .generic {k} ≠ 0 :=
    gradedListener_apply_singleton_ne_zero_iff.2 ⟨hp, hk⟩
  rw [endorsement, speaker_dirac_real_singleton_of_pair hα (by decide) hg hs
    (fun v _ ↦ by cases v <;> simp)]
  simp only [Pi.zero_apply, sub_zero]
  rw [← measureReal_def, ← measureReal_def, interpretation_silence_real_singleton,
    interpretation_generic_real_singleton h,
    ← Real.log_div (div_pos (mul_pos hp hμ) hm).ne' hμ.ne']
  congr 3
  field_simp

-- a kind whose prevalence is the mean prevalence of its comparison class is endorsed half the
-- time, as *robins are female* is among kinds half of whose members are female
theorem endorsement_real_generic_of_eq_meanPrev {α : ℝ} (hα : 0 < α) (h : ∀ k, 0 ≤ prev k)
    (hk : μ {k} ≠ 0) (hp : 0 < prev k) (he : prev k = meanPrev μ prev) :
    (endorsement μ prev α k).real {.generic} = 1 / 2 := by
  rw [endorsement_real_generic hα h hk hp, ← he, div_self hp.ne', Real.log_one, mul_zero]
  exact Real.sigmoid_zero.trans (by norm_num)

/-! ### Kinds of individuals

When the kinds partition a population of individuals, the prior on kinds is the distribution of
an individual's kind and the prevalence in a kind is the conditional probability of the
property. The mean prevalence of the comparison class is then the probability of the property
in the population. The listener who hears the generic conditions the population on the
property, and the speaker's preference for the generic is the relative reading of
[cohen-1999a]. -/

section Individuals

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (kind : Ω → K)
  (F : Set Ω)

/-- The prevalence of a property among the individuals of a kind. -/
noncomputable def prevalence (k : K) : ℝ := (P[F | kind ⁻¹' {k}]).toReal

variable {P kind F}

theorem meanPrev_map_prevalence (hkind : Measurable kind) :
    meanPrev (P.map kind) (prevalence P kind F) = P.real F := by
  have hfib (k : K) : MeasurableSet (kind ⁻¹' {k}) := hkind (measurableSet_singleton k)
  have hterm (k : K) : prevalence P kind F k * (P.map kind).real {k} =
      (P.restrict F (kind ⁻¹' {k})).toReal := by
    rw [prevalence, measureReal_def, Measure.map_apply hkind (measurableSet_singleton k),
      ← ENNReal.toReal_mul, cond_mul_eq_inter (hfib k), Measure.restrict_apply (hfib k)]
  simp_rw [meanPrev, hterm]
  rw [← ENNReal.toReal_sum fun k _ ↦ measure_ne_top _ _,
    sum_measure_preimage_singleton _ fun k _ ↦ hfib k, Finset.coe_univ, Set.preimage_univ,
    Measure.restrict_apply_univ, measureReal_def]

/-- Hearing the generic, the listener holds the distribution of an individual's kind conditioned
on the individual having the property. -/
theorem interpretation_generic_eq_map_cond (hkind : Measurable kind) (hF : MeasurableSet F) :
    interpretation (P.map kind) (prevalence P kind F) .generic = (P[|F]).map kind :=
  gradedListener_map_cond hkind hF fun _ ↦ rfl

/-- The speaker prefers the generic to silence exactly when the generic is true on the relative
reading of [cohen-1999a]: the kind raises the probability of the property. -/
theorem endorsement_silence_lt_generic_iff_genRelative {α : ℝ} (hα : 0 < α)
    (hkind : Measurable kind) (hk : P (kind ⁻¹' {k}) ≠ 0)
    (hp : P[F | kind ⁻¹' {k}] ≠ 0) :
    (endorsement (P.map kind) (prevalence P kind F) α k).real {.silence} <
        (endorsement (P.map kind) (prevalence P kind F) α k).real {.generic} ↔
      Cohen1999.genRelative P (kind ⁻¹' {k}) F := by
  have : Fact (AEMeasurable kind P) := ⟨hkind.aemeasurable⟩
  have := cond_isProbabilityMeasure hk
  rw [endorsement_silence_lt_generic_iff (μ := P.map kind) (prev := prevalence P kind F) hα
    (fun _ ↦ ENNReal.toReal_nonneg)
    (by rwa [Measure.map_apply hkind (measurableSet_singleton k)])
    (ENNReal.toReal_pos hp (measure_ne_top _ _)), meanPrev_map_prevalence hkind,
    Cohen1999.genRelative, Quantifier.raises, prevalence, measureReal_def,
    ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)]

end Individuals

end TesslerGoodman2019
