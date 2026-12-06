module

public import Linglib.Pragmatics.RSA.Listener
public import Linglib.Pragmatics.RSA.Speaker

/-!
# The speaker against the literal listener

Against the literal listener the speaker [sees her belief only through the utterances it
entails](##RSA.speaker_literalListener_apply_eq_iff), and when she knows the state she [produces
exactly the utterances true there](##RSA.speaker_literalListener_dirac_apply_singleton_ne_zero_iff).
The pragmatic listener is the listener of this speaker.

She chooses among the utterances her belief entails in proportion to one measure on utterances,
the ratio scale of [luce-1959]: her distribution is the ratio scale conditioned on the utterances
her belief entails. The speaker at a state is therefore the speaker at any state that makes at
least the same utterances true, conditioned on the utterances true at the first.

A belief that entails strictly fewer utterances puts strictly more mass on each of them, so a
state that makes strictly fewer utterances true is a better state for each of them, whatever the
costs and under every prior that charges it. Pulling the denotations back along a map of states
gives the speaker of the original denotations at the image state, against the prior carried
forward along the map. With independent parts of the state, product denotations and additive
costs, she chooses the parts of her utterance independently.
Negating every denotation gives a speaker who puts on an utterance at most what the original
speaker leaves, with equality only when each is certain.

## References

* [M. C. Frank and N. D. Goodman, *Predicting Pragmatic Reasoning in Language Games*
  (2012)][frank-goodman-2012]
* [J. Degen, *The Rational Speech Act Framework* (2023)][degen-2023]
* [goodman-stuhlmuller-2013]
* [luce-1959]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RSA

section Pipeline

variable {W U O : Type*} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace O]

/-! #### The speaker against a graded meaning

The listener of a graded meaning reweights the prior by the meaning of the utterance. The prior,
which no utterance changes, cancels from the speaker's choice, and she weighs an utterance by the
geometric mean of its meaning over her belief against the meaning's prior mass. -/

section Graded

variable [Fintype W] [MeasurableSingletonClass W] [Fintype U] [MeasurableSingletonClass U]
  [Countable O] [MeasurableSingletonClass O] {α : ℝ} {C : U → ℝ} {b : O → Measure W} {o : O}
  {μ : Measure W} {m : U → W → ℝ≥0∞}

private theorem geomMean_ofDensity (β : Measure W) [IsProbabilityMeasure β] (u : U) :
    β.geomMean (fun w ↦ Kernel.ofDensity μ m u {w}) =
      β.geomMean (fun w ↦ μ {w}) * (β.geomMean (m u) * (∑ w, m u w * μ {w})⁻¹) := by
  simp only [Kernel.ofDensity_apply_singleton, div_eq_mul_inv, Measure.geomMean_mul,
    Measure.geomMean_const]
  ring

variable [IsFiniteMeasure μ]

/-- Against the listener of a graded meaning the speaker weighs an utterance by the geometric mean
of its meaning over her belief and by the inverse of the meaning's prior mass. -/
theorem speaker_ofDensity_apply_singleton (hα : 0 ≤ α) [IsProbabilityMeasure (b o)]
    (hb : b o ≪ μ) (u : U) :
    speaker α C (Kernel.ofDensity μ m) b o {u} =
      (b o).geomMean (m u) ^ α * ((∑ w, m u w * μ {w})⁻¹ ^ α *
          ENNReal.ofReal (Real.exp (-(α * C u)))) /
        ∑ u', (b o).geomMean (m u') ^ α * ((∑ w, m u' w * μ {w})⁻¹ ^ α *
          ENNReal.ofReal (Real.exp (-(α * C u')))) := by
  have h0 : (b o).geomMean (fun w ↦ μ {w}) ^ α ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg
      (pos_iff_ne_zero.2 (Measure.geomMean_ne_zero fun _ hw hμ ↦ hw (hb hμ))) hα).ne'
  have htop : (b o).geomMean (fun w ↦ μ {w}) ^ α ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hα
    (Measure.geomMean_ne_top fun _ _ ↦ measure_ne_top _ _)
  simp only [speaker_apply_singleton, geomMean_ofDensity,
    ENNReal.mul_rpow_of_nonneg _ _ hα, mul_assoc]
  rw [← Finset.mul_sum, ENNReal.mul_div_mul_left _ _ h0 htop]

theorem speaker_ofDensity_apply_congr (hα : 0 ≤ α) {o₁ o₂ : O}
    [IsProbabilityMeasure (b o₁)] [IsProbabilityMeasure (b o₂)] (h₁ : b o₁ ≪ μ) (h₂ : b o₂ ≪ μ)
    (h : ∀ u, (b o₂).geomMean (m u) = (b o₁).geomMean (m u)) :
    speaker α C (Kernel.ofDensity μ m) b o₂ = speaker α C (Kernel.ofDensity μ m) b o₁ :=
  Measure.ext_of_singleton fun u ↦ by
    simp only [speaker_ofDensity_apply_singleton hα h₂,
      speaker_ofDensity_apply_singleton hα h₁, h]

end Graded

/-! #### The ratio scale

The speaker against the literal listener chooses among the utterances her belief entails in
proportion to one measure on utterances, which gives an utterance the inverse of its extension's
prior mass to the power `α` times its cost weight. Following [luce-1959] we call it the ratio
scale. It commutes with pulling the denotations back along a map of states and with products. -/

section RatioScale

/-- The ratio scale of the utterances against the literal listener of the prior `μ`: an utterance
weighs the inverse of its extension's prior mass to the power `α`, times its cost weight. -/
noncomputable def ratioScale (α : ℝ) (C : U → ℝ) (μ : Measure W) (sem : U → Set W) : Measure U :=
  Measure.count.withDensity fun u ↦ (μ (sem u))⁻¹ ^ α * ENNReal.ofReal (Real.exp (-(α * C u)))

variable (α : ℝ) (C : U → ℝ) (μ : Measure W) (sem : U → Set W)

@[simp]
theorem ratioScale_apply_singleton [MeasurableSingletonClass U] (u : U) :
    ratioScale α C μ sem {u} =
      (μ (sem u))⁻¹ ^ α * ENNReal.ofReal (Real.exp (-(α * C u))) := by
  simp [ratioScale, withDensity_apply _ (measurableSet_singleton u)]

theorem ratioScale_apply [Fintype U] [MeasurableSingletonClass U] (s : Set U) :
    ratioScale α C μ sem s = ∑ v, s.indicator
      (fun v ↦ (μ (sem v))⁻¹ ^ α * ENNReal.ofReal (Real.exp (-(α * C v)))) v := by
  rw [ratioScale, withDensity_apply _ .of_discrete, ← lintegral_indicator .of_discrete,
    lintegral_fintype]
  simp

variable {α C μ sem} in
/-- The ratio scale is finite on a set of utterances whose extensions have positive prior mass. -/
theorem ratioScale_apply_ne_top [Fintype U] [MeasurableSingletonClass U] (hα : 0 ≤ α)
    {s : Set U} (h : ∀ u ∈ s, μ (sem u) ≠ 0) : ratioScale α C μ sem s ≠ ∞ := by
  rw [ratioScale_apply]
  exact ENNReal.sum_ne_top.2 fun v _ ↦ by
    by_cases hv : v ∈ s <;> simp [hv, h v, ENNReal.mul_eq_top, hα.not_gt]

/-- Pulling the denotations back along a map of states gives the ratio scale of the original
denotations against the prior carried forward along the map. -/
theorem ratioScale_preimage {W' : Type*} [MeasurableSpace W'] {g : W → W'}
    (hg : AEMeasurable g μ) {sem : U → Set W'} (hsem : ∀ u, MeasurableSet (sem u)) :
    ratioScale α C μ (fun u ↦ g ⁻¹' sem u) = ratioScale α C (μ.map g) sem := by
  simp only [ratioScale, Measure.map_apply_of_aemeasurable hg (hsem _)]

/-- The ratio scale of pairs of utterances with product denotations and additive costs, against a
product prior, is the product of the ratio scales of the parts. -/
theorem ratioScale_prod {W₁ W₂ U₁ U₂ : Type*} [MeasurableSpace W₁] [MeasurableSpace W₂]
    [MeasurableSpace U₁] [MeasurableSingletonClass U₁] [Countable U₁]
    [MeasurableSpace U₂] [MeasurableSingletonClass U₂] [Countable U₂]
    (α : ℝ) (C₁ : U₁ → ℝ) (C₂ : U₂ → ℝ) (μ₁ : Measure W₁) (μ₂ : Measure W₂)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (sem₁ : U₁ → Set W₁) (sem₂ : U₂ → Set W₂) :
    ratioScale α (fun u : U₁ × U₂ ↦ C₁ u.1 + C₂ u.2) (μ₁.prod μ₂)
        (fun u ↦ sem₁ u.1 ×ˢ sem₂ u.2) =
      (ratioScale α C₁ μ₁ sem₁).prod (ratioScale α C₂ μ₂ sem₂) := by
  refine Measure.ext_of_singleton fun ⟨u₁, u₂⟩ ↦ ?_
  rw [ratioScale_apply_singleton, Measure.prod_apply_singleton,
    Measure.prod_prod, ratioScale_apply_singleton, ratioScale_apply_singleton,
    ENNReal.mul_inv (.inr (measure_ne_top _ _)) (.inl (measure_ne_top _ _)),
    ENNReal.mul_rpow_of_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
      (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)), mul_add, neg_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_mul_mul_comm]

end RatioScale

/-! #### The speaker against the literal listener

The literal listener gives a state at which an utterance is true the prior's mass there over the
prior mass of the utterance's extension. A speaker who addresses her therefore produces exactly the
utterances her belief entails, weighs each by the inverse of its extension's prior mass to the power
`α` and by its cost, and sees her belief only through the utterances it entails. -/

section Literal

variable [Fintype W] [MeasurableSingletonClass W] [Fintype U] [MeasurableSingletonClass U]
  [Countable O] [MeasurableSingletonClass O] {α : ℝ} {C : U → ℝ} {b : O → Measure W} {o : O}
  {μ : Measure W} {sem : U → Set W} {u u' : U}

private theorem geomMean_literalListener (β : Measure W) [IsProbabilityMeasure β] (u : U) :
    β.geomMean (fun w ↦ literalListener μ sem u {w}) =
      β.geomMean (fun w ↦ μ {w}) * (β.geomMean ((sem u).indicator 1) * (μ (sem u))⁻¹) := by
  rw [literalListener_eq_ofDensity, geomMean_ofDensity]
  congr 3
  rw [← lintegral_fintype, lintegral_indicator_one .of_discrete]

variable [IsFiniteMeasure μ]

theorem speaker_literalListener_apply_singleton_eq_zero_iff (hα : 0 < α) [IsFiniteMeasure (b o)]
    (hb : b o ≪ μ) :
    speaker α C (literalListener μ sem) b o {u} = 0 ↔ ¬ ∀ᵐ w ∂b o, w ∈ sem u := by
  rw [speaker_apply_singleton_eq_zero_iff hα, ae_iff_of_countable, not_forall]
  refine exists_congr fun w ↦ ?_
  rw [Classical.not_imp]
  refine and_congr_right fun hw ↦ ?_
  rw [← not_iff_not, not_not, ← ne_eq, literalListener_apply_singleton_ne_zero_iff]
  exact and_iff_left fun h ↦ hw (hb h)

/-- Against the literal listener the speaker's mass on an utterance her belief entails is its
weight, the inverse of its extension's prior mass to the power `α` times the cost weight, over the
sum of the weights of the utterances her belief entails. -/
theorem speaker_literalListener_apply_singleton (hα : 0 < α) [IsProbabilityMeasure (b o)]
    (hb : b o ≪ μ) (u : U) :
    speaker α C (literalListener μ sem) b o {u} =
      {v | ∀ᵐ w ∂b o, w ∈ sem v}.indicator
          (fun v ↦ (μ (sem v))⁻¹ ^ α * ENNReal.ofReal (Real.exp (-(α * C v)))) u /
        ∑ v, {v | ∀ᵐ w ∂b o, w ∈ sem v}.indicator
          (fun v ↦ (μ (sem v))⁻¹ ^ α * ENNReal.ofReal (Real.exp (-(α * C v)))) v := by
  classical
  have key (v : U) : (b o).geomMean (fun w ↦ literalListener μ sem v {w}) ^ α *
        ENNReal.ofReal (Real.exp (-(α * C v))) =
      (b o).geomMean (fun w ↦ μ {w}) ^ α * {v | ∀ᵐ w ∂b o, w ∈ sem v}.indicator
        (fun v ↦ (μ (sem v))⁻¹ ^ α * ENNReal.ofReal (Real.exp (-(α * C v)))) v := by
    rw [geomMean_literalListener, Measure.geomMean_indicator_one]
    by_cases hv : ∀ᵐ w ∂b o, w ∈ sem v
    · rw [ite_eq_left hv, Set.indicator_of_mem (show v ∈ {v | ∀ᵐ w ∂b o, w ∈ sem v} from hv),
        one_mul, ENNReal.mul_rpow_of_nonneg _ _ hα.le, mul_assoc]
    · rw [ite_eq_right hv, Set.indicator_of_notMem (show v ∉ {v | ∀ᵐ w ∂b o, w ∈ sem v} from hv),
        zero_mul, mul_zero, ENNReal.zero_rpow_of_pos hα, zero_mul, mul_zero]
  rw [speaker_apply_singleton, key, Finset.sum_congr rfl fun v _ ↦ key v, ← Finset.mul_sum,
    ENNReal.mul_div_mul_left _ _
      (ENNReal.rpow_pos_of_nonneg
        (pos_iff_ne_zero.2 (Measure.geomMean_ne_zero fun _ hw hμ ↦ hw (hb hμ))) hα.le).ne'
      (ENNReal.rpow_ne_top_of_nonneg hα.le (Measure.geomMean_ne_top fun _ _ ↦ measure_ne_top _ _))]

/-- Against the literal listener the speaker is the ratio scale of the utterances conditioned on
the utterances her belief entails. -/
theorem speaker_literalListener_apply_eq_cond (hα : 0 < α) [IsProbabilityMeasure (b o)]
    (hb : b o ≪ μ) :
    speaker α C (literalListener μ sem) b o =
      (ratioScale α C μ sem)[|{v | ∀ᵐ w ∂b o, w ∈ sem v}] := by
  refine Measure.ext_of_singleton fun u ↦ ?_
  rw [speaker_literalListener_apply_singleton hα hb, cond_apply .of_discrete, ← ratioScale_apply,
    ENNReal.div_eq_inv_mul]
  by_cases hu : u ∈ {v | ∀ᵐ w ∂b o, w ∈ sem v}
  · rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.2 hu),
      Set.indicator_of_mem hu, ratioScale_apply_singleton]
  · rw [Set.inter_singleton_eq_empty.2 hu, Set.indicator_of_notMem hu, measure_empty]

variable {O' : Type*} [MeasurableSpace O'] [Countable O'] [MeasurableSingletonClass O']
  {b' : O' → Measure W} {o' : O'}

/-- Against the literal listener two beliefs yield the same speaker exactly when they entail the
same utterances. -/
theorem speaker_literalListener_apply_eq_iff (hα : 0 < α) [IsProbabilityMeasure (b o)]
    [IsProbabilityMeasure (b' o')] (hb : b o ≪ μ) (hb' : b' o' ≪ μ) :
    speaker α C (literalListener μ sem) b' o' = speaker α C (literalListener μ sem) b o ↔
      ∀ u, (∀ᵐ w ∂b' o', w ∈ sem u) ↔ ∀ᵐ w ∂b o, w ∈ sem u := by
  refine ⟨fun h u ↦ ?_, fun h ↦ Measure.ext_of_singleton fun u ↦ ?_⟩
  · rw [← not_iff_not, ← speaker_literalListener_apply_singleton_eq_zero_iff hα hb' (C := C),
      ← speaker_literalListener_apply_singleton_eq_zero_iff hα hb (C := C), h]
  · simp only [speaker_literalListener_apply_singleton hα hb,
      speaker_literalListener_apply_singleton hα hb', h]

/-- An utterance a belief entails loses mass to a belief that entails at least as much, whose
speaker has more to choose from. -/
theorem speaker_literalListener_apply_singleton_le (hα : 0 < α) [IsProbabilityMeasure (b o)]
    [IsProbabilityMeasure (b' o')] (hb : b o ≪ μ) (hb' : b' o' ≪ μ)
    (h : ∀ v, (∀ᵐ w ∂b o, w ∈ sem v) → ∀ᵐ w ∂b' o', w ∈ sem v) (hu : ∀ᵐ w ∂b o, w ∈ sem u) :
    speaker α C (literalListener μ sem) b' o' {u} ≤
      speaker α C (literalListener μ sem) b o {u} := by
  rw [speaker_literalListener_apply_eq_cond hα hb, speaker_literalListener_apply_eq_cond hα hb',
    cond_apply_of_subset .of_discrete (Set.singleton_subset_iff.2 ?_),
    cond_apply_of_subset .of_discrete (Set.singleton_subset_iff.2 ?_)]
  exacts [ENNReal.div_le_div_left (measure_mono fun v hv ↦ h v hv) _, hu, h u hu]

/-- An utterance a belief entails strictly loses mass to a belief that entails strictly more. -/
theorem speaker_literalListener_apply_singleton_lt (hα : 0 < α) [IsProbabilityMeasure (b o)]
    [IsProbabilityMeasure (b' o')] (hb : b o ≪ μ) (hb' : b' o' ≪ μ)
    (h : ∀ v, (∀ᵐ w ∂b o, w ∈ sem v) → ∀ᵐ w ∂b' o', w ∈ sem v) (hu : ∀ᵐ w ∂b o, w ∈ sem u)
    (hu' : ∀ᵐ w ∂b' o', w ∈ sem u') (hnu' : ¬ ∀ᵐ w ∂b o, w ∈ sem u') :
    speaker α C (literalListener μ sem) b' o' {u} <
      speaker α C (literalListener μ sem) b o {u} := by
  have h0 (v : U) : ratioScale α C μ sem {v} ≠ 0 := by simp [hα.not_gt, Real.exp_pos]
  have hfin : ratioScale α C μ sem {v | ∀ᵐ w ∂b o, w ∈ sem v} ≠ ∞ :=
    ratioScale_apply_ne_top hα.le fun v hv hv0 ↦
      one_ne_zero (((prob_compl_eq_zero_iff .of_discrete).1 (ae_iff.1 hv)).symm.trans (hb hv0))
  rw [speaker_literalListener_apply_eq_cond hα hb, speaker_literalListener_apply_eq_cond hα hb',
    cond_apply_of_subset .of_discrete (Set.singleton_subset_iff.2 ?_),
    cond_apply_of_subset .of_discrete (Set.singleton_subset_iff.2 ?_)]
  · refine ENNReal.div_lt_div_left (h0 u) (ne_top_of_le_ne_top hfin (measure_mono
      (Set.singleton_subset_iff.2 hu))) ((ENNReal.lt_add_right hfin (h0 u')).trans_le ?_)
    rw [← measure_union (Set.disjoint_singleton_right.2 ?_) .of_discrete]
    · exact measure_mono (Set.union_subset (fun v hv ↦ h v hv) (Set.singleton_subset_iff.2 hu'))
    exact hnu'
  exacts [hu, h u hu]

/-- Among the utterances her belief entails, the speaker at no cost prefers the one of smaller
prior mass. -/
theorem speaker_zero_literalListener_real_singleton_lt_iff (hα : 0 < α)
    [IsProbabilityMeasure (b o)] (hb : b o ≪ μ) (hu : ∀ᵐ w ∂b o, w ∈ sem u)
    (hu' : ∀ᵐ w ∂b o, w ∈ sem u') :
    (speaker α 0 (literalListener μ sem) b o).real {u} <
        (speaker α 0 (literalListener μ sem) b o).real {u'} ↔
      μ (sem u') < μ (sem u) := by
  classical
  have h1 (v : U) (hv : ∀ᵐ w ∂b o, w ∈ sem v) : (b o).geomMean ((sem v).indicator 1) = 1 := by
    rw [Measure.geomMean_indicator_one, ite_eq_left hv]
  rw [speaker_real_singleton_lt_iff hα.le]
  simp only [Pi.zero_apply, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  rw [ENNReal.rpow_lt_rpow_iff hα, geomMean_literalListener, geomMean_literalListener, h1 u hu,
    h1 u' hu', one_mul, one_mul,
    ENNReal.mul_lt_mul_iff_right (Measure.geomMean_ne_zero fun _ hw hμ ↦ hw (hb hμ))
      (Measure.geomMean_ne_top fun _ _ ↦ measure_ne_top _ _), ENNReal.inv_lt_inv]

end Literal

section Dirac

variable [MeasurableSingletonClass W]

private theorem ae_dirac_mem_iff {w : W} {t : Set W} : (∀ᵐ x ∂Measure.dirac w, x ∈ t) ↔ w ∈ t := by
  rw [ae_dirac_eq, Filter.eventually_pure]

variable [Fintype W] [Fintype U] {α : ℝ} {C : U → ℝ} {L : Kernel U W} {w : W} {u : U}

variable [MeasurableSingletonClass U]

theorem speaker_literalListener_dirac_eq_one (hα : 0 < α)
    (C : U → ℝ) (μ : Measure W) [IsFiniteMeasure μ] (sem : U → Set W) (hμ : μ {w} ≠ 0)
    (hmem : w ∈ sem u) (hother : ∀ u' ≠ u, w ∉ sem u') :
    speaker α C (literalListener μ sem) Measure.dirac w {u} = 1 :=
  speaker_dirac_apply_singleton_eq_one hα
    (by
      rw [literalListener_apply_singleton μ sem hmem]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hμ)
    fun u' hu' ↦ literalListener_apply_singleton_of_notMem μ sem (hother u' hu')

theorem speaker_literalListener_dirac_apply_singleton_ne_zero_iff (hα : 0 < α)
    (C : U → ℝ) (μ : Measure W) [IsFiniteMeasure μ]
    (sem : U → Set W) (u : U) (w : W) :
    speaker α C (literalListener μ sem) Measure.dirac w {u} ≠ 0
      ↔ w ∈ sem u ∧ μ {w} ≠ 0 := by
  rw [speaker_dirac_apply_singleton_ne_zero_iff hα,
    literalListener_apply_singleton_ne_zero_iff μ sem u w]

theorem speaker_literalListener_dirac_apply_singleton_eq_zero (hα : 0 < α)
    (C : U → ℝ) (μ : Measure W) (sem : U → Set W) (h : w ∉ sem u) :
    speaker α C (literalListener μ sem) Measure.dirac w {u} = 0 :=
  speaker_dirac_apply_singleton_eq_zero hα (literalListener_apply_singleton_of_notMem μ sem h)

/-- A speaker who knows the state says only what is true there. -/
theorem ae_speaker_literalListener_dirac_mem (hα : 0 < α) (C : U → ℝ) (μ : Measure W)
    (sem : U → Set W) (w : W) :
    ∀ᵐ u ∂speaker α C (literalListener μ sem) Measure.dirac w, w ∈ sem u :=
  ae_iff_of_countable.2 fun _ hu ↦
    by_contra fun h ↦ hu (speaker_literalListener_dirac_apply_singleton_eq_zero hα C μ sem h)

theorem speaker_literalListener_dirac_real_singleton_eq_zero (hα : 0 < α)
    (C : U → ℝ) (μ : Measure W) (sem : U → Set W) (h : w ∉ sem u) :
    (speaker α C (literalListener μ sem) Measure.dirac w).real {u} = 0 := by
  rw [measureReal_def, speaker_literalListener_dirac_apply_singleton_eq_zero hα C μ sem h,
    ENNReal.toReal_zero]

/-- A speaker who knows the state weighs an utterance true there by the literal listener's
probability of the state to the power of her rationality, discounted by its cost. -/
theorem speaker_literalListener_dirac_real_singleton (hα : 0 < α) (C : U → ℝ) (μ : Measure W)
    [IsFiniteMeasure μ] (sem : U → Set W) (w : W) (u : U) :
    (speaker α C (literalListener μ sem) Measure.dirac w).real {u} =
      (sem u).indicator (fun _ ↦ (μ.real {w} / μ.real (sem u)) ^ α) w * Real.exp (-(α * C u)) /
        ∑ u', (sem u').indicator (fun _ ↦ (μ.real {w} / μ.real (sem u')) ^ α) w *
          Real.exp (-(α * C u')) := by
  have h (u : U) : (literalListener μ sem u {w} ^ α).toReal =
      (sem u).indicator (fun _ ↦ (μ.real {w} / μ.real (sem u)) ^ α) w := by
    by_cases h : w ∈ sem u
    · rw [literalListener_apply_singleton μ _ h, Set.indicator_of_mem h, ← ENNReal.toReal_rpow,
        ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul, measureReal_def, measureReal_def]
    · rw [literalListener_apply_singleton_of_notMem μ _ h, ENNReal.zero_rpow_of_pos hα,
        Set.indicator_of_notMem h, ENNReal.toReal_zero]
  rw [speaker_dirac_real_singleton hα.le]
  simp only [h]

section SingletonUniv

variable (hα : 0 < α) (C : U → ℝ) (μ : Measure W) [IsProbabilityMeasure μ] (sem : U → Set W)
  (hμ : μ {w} ≠ 0) {u' : U} (huu' : u ≠ u') (hu : sem u = {w}) (hu' : sem u' = Set.univ)
  (hsupp : ∀ v, w ∈ sem v → v = u ∨ v = u')
include hα hμ huu' hu hu' hsupp

/-- A speaker who knows the state and can say only what is true there alone or what is true
everywhere says the first with the logistic probability of the cost it adds, less the log prior
of the state, discounted. -/
theorem speaker_literalListener_dirac_real_singleton_of_eq_singleton :
    (speaker α C (literalListener μ sem) Measure.dirac w).real {u} =
      Real.sigmoid (α * (C u' - C u - Real.log (μ.real {w}))) := by
  have h1 := literalListener_apply_singleton_of_eq_singleton μ sem hu hμ
  have h2 := literalListener_apply_singleton_of_eq_univ μ sem hu' w
  rw [speaker_dirac_real_singleton_of_pair hα huu' (h1 ▸ one_ne_zero) (h2 ▸ hμ) fun v hv ↦
      hsupp v ((literalListener_apply_singleton_ne_zero_iff μ sem v w).1 hv).1,
    h1, h2, ENNReal.toReal_one, Real.log_one, ← measureReal_def]
  congr 1; ring

theorem speaker_literalListener_dirac_real_singleton_of_eq_univ :
    (speaker α C (literalListener μ sem) Measure.dirac w).real {u'} =
      Real.sigmoid (α * (C u - C u' + Real.log (μ.real {w}))) := by
  have h1 := literalListener_apply_singleton_of_eq_singleton μ sem hu hμ
  have h2 := literalListener_apply_singleton_of_eq_univ μ sem hu' w
  rw [speaker_dirac_real_singleton_of_pair hα huu'.symm (h2 ▸ hμ) (h1 ▸ one_ne_zero) fun v hv ↦
      (hsupp v ((literalListener_apply_singleton_ne_zero_iff μ sem v w).1 hv).1).symm,
    h1, h2, ENNReal.toReal_one, Real.log_one, ← measureReal_def]
  congr 1; ring

end SingletonUniv

/-- The speaker who knows the state is the ratio scale of the utterances conditioned on the
utterances true there. -/
theorem speaker_literalListener_dirac_eq_cond (hα : 0 < α) (C : U → ℝ) (μ : Measure W)
    [IsFiniteMeasure μ] (sem : U → Set W) (hw : μ {w} ≠ 0) :
    speaker α C (literalListener μ sem) Measure.dirac w =
      (ratioScale α C μ sem)[|{u | w ∈ sem u}] := by
  simpa only [ae_dirac_mem_iff] using
    speaker_literalListener_apply_eq_cond hα (Measure.dirac_absolutelyContinuous hw)

/-- The speaker at a state is the speaker at any state that makes at least the same utterances
true, conditioned on the utterances true at the first. -/
theorem speaker_literalListener_dirac_eq_cond_of_subset (hα : 0 < α) (C : U → ℝ) (μ : Measure W)
    [IsFiniteMeasure μ] (sem : U → Set W) {w' : W} (hw : μ {w} ≠ 0) (hw' : μ {w'} ≠ 0)
    (h : {u | w ∈ sem u} ⊆ {u | w' ∈ sem u}) :
    speaker α C (literalListener μ sem) Measure.dirac w =
      (speaker α C (literalListener μ sem) Measure.dirac w')[|{u | w ∈ sem u}] := by
  rw [speaker_literalListener_dirac_eq_cond hα C μ sem hw,
    speaker_literalListener_dirac_eq_cond hα C μ sem hw',
    cond_cond_eq_cond_inter' .of_discrete .of_discrete (ratioScale_apply_ne_top hα.le
      fun u hu h0 ↦ hw' (measure_mono_null (Set.singleton_subset_iff.2 hu) h0)),
    Set.inter_eq_right.2 h]

theorem speaker_literalListener_dirac_congr (hα : 0 < α)
    (C : U → ℝ) (μ : Measure W) [IsFiniteMeasure μ] (sem : U → Set W)
    {w w' : W} (hw : μ {w} ≠ 0) (hw' : μ {w'} ≠ 0) (h : ∀ u, w ∈ sem u ↔ w' ∈ sem u) :
    speaker α C (literalListener μ sem) Measure.dirac w'
      = speaker α C (literalListener μ sem) Measure.dirac w :=
  (speaker_literalListener_apply_eq_iff hα (Measure.dirac_absolutelyContinuous hw)
    (Measure.dirac_absolutelyContinuous hw')).2 fun u ↦ by
      rw [ae_dirac_mem_iff, ae_dirac_mem_iff, h u]

theorem speaker_literalListener_dirac_le_of_subset (hα : 0 < α)
    (C : U → ℝ) (μ : Measure W) [IsFiniteMeasure μ] (sem : U → Set W) {w w' : W}
    (hw : μ {w} ≠ 0) (hsub : ∀ u, w ∈ sem u → w' ∈ sem u) {u : U} (hu : w ∈ sem u) :
    speaker α C (literalListener μ sem) Measure.dirac w' {u}
      ≤ speaker α C (literalListener μ sem) Measure.dirac w {u} := by
  rcases eq_or_ne (μ {w'}) 0 with hw' | hw'
  · rw [speaker_dirac_apply_singleton_eq_zero hα (not_not.mp fun h ↦
      ((literalListener_apply_singleton_ne_zero_iff μ sem u w').mp h).2 hw')]
    exact zero_le
  · exact speaker_literalListener_apply_singleton_le hα (Measure.dirac_absolutelyContinuous hw)
      (Measure.dirac_absolutelyContinuous hw')
      (fun v hv ↦ ae_dirac_mem_iff.2 (hsub v (ae_dirac_mem_iff.1 hv)))
      (ae_dirac_mem_iff.2 hu)

/-- A state that makes strictly fewer utterances true is a strictly better state for each of
them: the speaker who knows it has less to choose from. -/
theorem speaker_literalListener_dirac_lt_of_ssubset (hα : 0 < α)
    (C : U → ℝ) (μ : Measure W) [IsFiniteMeasure μ] (sem : U → Set W) {w w' : W}
    (hw : μ {w} ≠ 0) (hsub : {u | w ∈ sem u} ⊂ {u | w' ∈ sem u}) {u : U} (hu : w ∈ sem u) :
    speaker α C (literalListener μ sem) Measure.dirac w' {u}
      < speaker α C (literalListener μ sem) Measure.dirac w {u} := by
  have hpos := pos_iff_ne_zero.2
    ((speaker_literalListener_dirac_apply_singleton_ne_zero_iff hα C μ sem u w).2 ⟨hu, hw⟩)
  by_cases hw' : μ {w'} = 0
  · rwa [not_ne_iff.1 fun h ↦
      ((speaker_literalListener_dirac_apply_singleton_ne_zero_iff hα C μ sem u w').1 h).2 hw']
  obtain ⟨u', hu', hnu'⟩ := Set.exists_of_ssubset hsub
  exact speaker_literalListener_apply_singleton_lt hα (Measure.dirac_absolutelyContinuous hw)
    (Measure.dirac_absolutelyContinuous hw')
    (fun v hv ↦ ae_dirac_mem_iff.2
      (hsub.1 (show w ∈ sem v from ae_dirac_mem_iff.1 hv)))
    (ae_dirac_mem_iff.2 hu) (ae_dirac_mem_iff.2 hu')
    fun h ↦ hnu' (show w ∈ sem u' from ae_dirac_mem_iff.1 h)

/-- Pulling the denotations back along a map of states gives the speaker of the original
denotations at the image state, against the prior carried forward. -/
theorem speaker_literalListener_dirac_preimage {W' : Type*} [MeasurableSpace W']
    [MeasurableSingletonClass W'] [Fintype W'] (hα : 0 < α) (C : U → ℝ) (μ : Measure W)
    [IsFiniteMeasure μ] (g : W → W') (sem : U → Set W') (hw : μ {w} ≠ 0) :
    speaker α C (literalListener μ fun u ↦ g ⁻¹' sem u) Measure.dirac w =
      speaker α C (literalListener (μ.map g) sem) Measure.dirac (g w) := by
  have hg : Measurable g := .of_discrete
  have hw' : μ.map g {g w} ≠ 0 := by
    rw [Measure.map_apply hg (measurableSet_singleton _)]
    exact fun h ↦ hw (measure_mono_null
      (show {w} ⊆ g ⁻¹' {g w} from Set.singleton_subset_iff.2 rfl) h)
  rw [speaker_literalListener_dirac_eq_cond hα C μ _ hw,
    speaker_literalListener_dirac_eq_cond hα C _ sem hw',
    ratioScale_preimage α C μ hg.aemeasurable fun _ ↦ .of_discrete]
  rfl

/-- Almost everywhere in the prior, the speaker of the denotations pulled back along a map of
states is the speaker of the original denotations after the map. -/
theorem speaker_literalListener_dirac_preimage_ae_eq {W' : Type*} [MeasurableSpace W']
    [MeasurableSingletonClass W'] [Fintype W'] (hα : 0 < α) (C : U → ℝ) (μ : Measure W)
    [IsFiniteMeasure μ] (g : W → W') (sem : U → Set W') :
    ⇑(speaker α C (literalListener μ fun u ↦ g ⁻¹' sem u) Measure.dirac) =ᵐ[μ]
      (speaker α C (literalListener (μ.map g) sem) Measure.dirac).comap g .of_discrete :=
  ae_iff_of_countable.2 fun _ hw ↦
    (speaker_literalListener_dirac_preimage hα C μ g sem hw).trans (Kernel.comap_apply ..).symm

/-- With independent parts of the state, product denotations and additive costs, the speaker who
knows the state chooses the two parts of her utterance independently. -/
theorem speaker_literalListener_dirac_prod {W₁ W₂ U₁ U₂ : Type*}
    [MeasurableSpace W₁] [MeasurableSingletonClass W₁] [Fintype W₁]
    [MeasurableSpace W₂] [MeasurableSingletonClass W₂] [Fintype W₂]
    [MeasurableSpace U₁] [MeasurableSingletonClass U₁] [Fintype U₁]
    [MeasurableSpace U₂] [MeasurableSingletonClass U₂] [Fintype U₂]
    (hα : 0 < α) (C₁ : U₁ → ℝ) (C₂ : U₂ → ℝ) (μ₁ : Measure W₁) (μ₂ : Measure W₂)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (sem₁ : U₁ → Set W₁) (sem₂ : U₂ → Set W₂)
    {w₁ : W₁} {w₂ : W₂} (hw₁ : μ₁ {w₁} ≠ 0) (hw₂ : μ₂ {w₂} ≠ 0) :
    speaker α (fun u : U₁ × U₂ ↦ C₁ u.1 + C₂ u.2)
        (literalListener (μ₁.prod μ₂) fun u ↦ sem₁ u.1 ×ˢ sem₂ u.2) Measure.dirac (w₁, w₂) =
      (speaker α C₁ (literalListener μ₁ sem₁) Measure.dirac w₁).prod
        (speaker α C₂ (literalListener μ₂ sem₂) Measure.dirac w₂) := by
  have hw : (μ₁.prod μ₂) {(w₁, w₂)} ≠ 0 := by
    rw [Measure.prod_apply_singleton]
    exact mul_ne_zero hw₁ hw₂
  rw [speaker_literalListener_dirac_eq_cond hα _ _ _ hw,
    speaker_literalListener_dirac_eq_cond hα C₁ μ₁ sem₁ hw₁,
    speaker_literalListener_dirac_eq_cond hα C₂ μ₂ sem₂ hw₂, ratioScale_prod, ← cond_prod]
  rfl

/-- The speaker of the negated denotations puts on an utterance at most what the speaker of the
denotations leaves. -/
theorem speaker_literalListener_dirac_compl_apply_singleton_le (hα : 0 < α) (C : U → ℝ)
    (μ : Measure W) (sem : U → Set W) (w : W) (u : U) :
    speaker α C (literalListener μ fun v ↦ (sem v)ᶜ) Measure.dirac w {u} ≤
      1 - speaker α C (literalListener μ sem) Measure.dirac w {u} := by
  by_cases h : w ∈ sem u
  · rw [speaker_literalListener_dirac_apply_singleton_eq_zero hα C μ _ (Set.notMem_compl_iff.2 h)]
    exact zero_le
  · rw [speaker_literalListener_dirac_apply_singleton_eq_zero hα C μ sem h, tsub_zero]
    exact (measure_mono (Set.subset_univ _)).trans (speaker_apply_univ_le_one ..)

/-- The speaker of the negated denotations is the complement of the speaker of the denotations on
an utterance only when the utterance is certain wherever it is true and its negation is certain
wherever it is false. -/
theorem speaker_literalListener_dirac_compl_apply_singleton_eq_iff (hα : 0 < α) (C : U → ℝ)
    (μ : Measure W) (sem : U → Set W) (u : U) :
    (∀ w, speaker α C (literalListener μ fun v ↦ (sem v)ᶜ) Measure.dirac w {u} =
        1 - speaker α C (literalListener μ sem) Measure.dirac w {u}) ↔
      (∀ w ∈ sem u, speaker α C (literalListener μ sem) Measure.dirac w {u} = 1) ∧
        ∀ w ∉ sem u, speaker α C (literalListener μ fun v ↦ (sem v)ᶜ) Measure.dirac w {u} = 1 := by
  refine ⟨fun h ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩, fun ⟨h₁, h₂⟩ w ↦ ?_⟩
  · have hw' := h w
    rw [speaker_literalListener_dirac_apply_singleton_eq_zero hα C μ _
      (Set.notMem_compl_iff.2 hw)] at hw'
    exact ((measure_mono (Set.subset_univ _)).trans (speaker_apply_univ_le_one ..)).antisymm
      (tsub_eq_zero_iff_le.1 hw'.symm)
  · have hw' := h w
    rwa [speaker_literalListener_dirac_apply_singleton_eq_zero hα C μ sem hw, tsub_zero] at hw'
  · by_cases hw : w ∈ sem u
    · rw [speaker_literalListener_dirac_apply_singleton_eq_zero hα C μ _
        (Set.notMem_compl_iff.2 hw), h₁ w hw, tsub_self]
    · rw [h₂ w hw, speaker_literalListener_dirac_apply_singleton_eq_zero hα C μ sem hw, tsub_zero]

theorem speaker_literalListener_dirac_zero_real_singleton_of_pair (hα : 0 < α)
    (μ : Measure W) [IsFiniteMeasure μ] (sem : U → Set W) (hμ : μ {w} ≠ 0)
    {u u' : U} (huu' : u ≠ u') (hu : w ∈ sem u) (hu' : w ∈ sem u')
    (hsupp : ∀ v, w ∈ sem v → v = u ∨ v = u') :
    (speaker α 0 (literalListener μ sem) Measure.dirac w).real {u} =
      μ.real (sem u') ^ α / (μ.real (sem u) ^ α + μ.real (sem u') ^ α) := by
  have hx : 0 < μ.real {w} := ENNReal.toReal_pos hμ (measure_ne_top _ _)
  have hpos {v : U} (hv : w ∈ sem v) : 0 < μ.real (sem v) :=
    hx.trans_le (measureReal_mono (Set.singleton_subset_iff.2 hv))
  have hterm {v : U} (hv : w ∈ sem v) : (literalListener μ sem v {w} ^ α).toReal =
      μ.real {w} ^ α / μ.real (sem v) ^ α := by
    rw [← ENNReal.toReal_rpow, ← measureReal_def, literalListener_real_singleton μ sem hv,
      Real.div_rpow hx.le (hpos hv).le]
  rw [speaker_dirac_zero_real_singleton hα.le, Finset.sum_eq_add u u' huu' (fun v _ hv ↦ ?_)
      (by simp) (by simp), hterm hu, hterm hu']
  · have := hpos hu
    have := hpos hu'
    field_simp
    ring
  · rw [literalListener_apply_singleton_of_notMem μ sem fun h ↦ (hsupp v h).elim hv.1 hv.2,
      ENNReal.zero_rpow_of_pos hα, ENNReal.toReal_zero]

end Dirac

/-! #### Pragmatic listeners

The pragmatic listener (eq. 3) is the listener of a speaker. -/

section Listener

variable [Fintype W] [DiscreteMeasurableSpace W] [Fintype U] [MeasurableSingletonClass U]

theorem listener_speaker_literalListener_apply_singleton_of_notMem {α : ℝ} (hα : 0 < α)
    (C : U → ℝ) (μ : Measure W) (sem : U → Set W) {u : U} {w : W} (hw : w ∉ sem u) :
    listener μ (speaker α C (literalListener μ sem) Measure.dirac) u {w} = 0 :=
  listener_apply_singleton_eq_zero (speaker_dirac_apply_singleton_eq_zero hα
    (literalListener_apply_singleton_of_notMem μ sem hw))

end Listener

end Pipeline

end RSA
