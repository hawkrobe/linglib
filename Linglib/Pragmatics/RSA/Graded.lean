module

public import Linglib.Pragmatics.RSA.Latent
public import Linglib.Pragmatics.RSA.Speaker

/-!
# Graded meanings

An utterance may hold of a state to a degree. The literal listener of a graded meaning reweights
the prior by the degree and normalizes, and at degrees zero and one she is the literal listener
of the extension.

A graded meaning arises from a meaning with a latent parameter: the belief about the state of a
literal listener with an independent prior on the latent is the graded listener of the
probability that the utterance is true. And a graded listener whose degrees are the
probabilities of an event given the values of a variable holds the law of the variable
conditioned on the event. A speaker who knows the state prefers an utterance to one that holds
to the same degree of every state exactly when its degree at the state exceeds its mean degree
under the prior.

## Main definitions

* `RSA.gradedListener`: the literal listener of a graded meaning.

## Main results

* `RSA.gradedListener_indicator`: at degrees zero and one she is the literal listener.
* `RSA.literalListener_prod_fst_eq_gradedListener`: a latent the literal listener does not learn
  gives a graded meaning.
* `RSA.gradedListener_map_cond`: degrees that are conditional probabilities give conditioning.
* `RSA.speaker_gradedListener_real_singleton_lt_iff`: the speaker's preference over an
  uninformative utterance.

## References

* [degen-2023]
* [lassiter-goodman-2017]
* [tessler-goodman-2019]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RSA

variable {W U : Type*} [MeasurableSpace W] [MeasurableSpace U] [Countable U]
  [MeasurableSingletonClass U]


/-- The literal listener of a graded meaning reweights the prior by the degree to which the
utterance holds of each state, a negative degree counting as zero, and normalizes. -/
noncomputable def gradedListener (μ : Measure W) (m : U → W → ℝ) : Kernel U W :=
  Kernel.ofDensity μ fun u w ↦ ENNReal.ofReal (m u w)

theorem gradedListener_eq_ofDensity (μ : Measure W) (m : U → W → ℝ) :
    gradedListener μ m = Kernel.ofDensity μ fun u w ↦ ENNReal.ofReal (m u w) :=
  rfl

instance (μ : Measure W) (m : U → W → ℝ) : IsFiniteKernel (gradedListener μ m) :=
  inferInstanceAs (IsFiniteKernel (Kernel.ofDensity _ _))

/-- At a meaning with degrees zero and one the graded listener is the literal listener of its
extension. -/
theorem gradedListener_indicator (μ : Measure W) (sem : U → Set W) :
    gradedListener μ (fun u ↦ (sem u).indicator 1) = literalListener μ sem := by
  rw [literalListener_eq_ofDensity, gradedListener_eq_ofDensity]
  congr 1
  funext u w
  by_cases h : w ∈ sem u <;> simp [h]

/-- The graded listener at an utterance depends on the degrees of that utterance alone. -/
theorem gradedListener_congr {μ : Measure W} {m m' : U → W → ℝ} {u : U} (h : m u = m' u) :
    gradedListener μ m u = gradedListener μ m' u := by
  rw [gradedListener, gradedListener, Kernel.ofDensity_apply, Kernel.ofDensity_apply, h]

variable [Fintype W] [MeasurableSingletonClass W] {μ : Measure W} {m : U → W → ℝ} {u : U}
  {w w' : W}

theorem gradedListener_apply_singleton_ne_zero_iff [IsFiniteMeasure μ] :
    gradedListener μ m u {w} ≠ 0 ↔ 0 < m u w ∧ μ {w} ≠ 0 := by
  rw [gradedListener,
    Kernel.ofDensity_apply_singleton_ne_zero_iff μ (fun _ ↦ ENNReal.ofReal_ne_top), ne_eq,
    ENNReal.ofReal_eq_zero, not_le]

theorem gradedListener_real_singleton [IsFiniteMeasure μ] (hm : ∀ w', 0 ≤ m u w') (w : W) :
    (gradedListener μ m u).real {w} = m u w * μ.real {w} / ∑ w', m u w' * μ.real {w'} := by
  rw [gradedListener, Kernel.ofDensity_real_singleton _ _ _ fun _ ↦ ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal (hm _)]

/-- The first marginal of a literal listener against a product prior is the graded listener of
the probability that the utterance is true at each state. -/
theorem literalListener_prod_fst_eq_gradedListener {B : Type*} [MeasurableSpace B]
    (μ : Measure W) (ν : Measure B) [IsFiniteMeasure ν]
    (sem : U → Set (W × B)) (u : U) (hs : MeasurableSet (sem u)) :
    (literalListener (μ.prod ν) sem u).fst =
      gradedListener μ (fun u a ↦ ν.real (Prod.mk a ⁻¹' sem u)) u := by
  rw [literalListener_prod_fst μ ν sem u hs, gradedListener, Kernel.ofDensity_apply,
    Kernel.ofDensity_apply]
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- A graded listener whose prior is the law of a variable and whose degrees are the
probabilities of an event given each value holds the law of the variable conditioned on the
event. -/
theorem gradedListener_map_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → W} (hX : Measurable X) {F : Set Ω} (hF : MeasurableSet F)
    (hm : ∀ w, m u w = (P[F | X ⁻¹' {w}]).toReal) :
    gradedListener (P.map X) m u = (P[|F]).map X := by
  have hfib (w : W) : MeasurableSet (X ⁻¹' {w}) := hX (measurableSet_singleton w)
  have hterm (w : W) : m u w * (P.map X).real {w} = (P (X ⁻¹' {w} ∩ F)).toReal := by
    rw [hm, measureReal_def, Measure.map_apply hX (measurableSet_singleton w),
      ← ENNReal.toReal_mul, cond_mul_eq_inter (hfib w)]
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, gradedListener_real_singleton (fun w ↦ hm w ▸ ENNReal.toReal_nonneg)]
  simp_rw [hterm]
  rw [← ENNReal.toReal_sum fun w _ ↦ measure_ne_top _ _,
    sum_measure_preimage_singleton_inter hfib, Measure.map_apply hX (measurableSet_singleton w),
    cond_apply hF, ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm, div_eq_inv_mul]

/-- A speaker who knows the state prefers an utterance to one that holds to the same positive
degree of every state exactly when its degree at the state exceeds its mean degree under the
prior. -/
theorem speaker_gradedListener_real_singleton_lt_iff [Fintype U] [IsProbabilityMeasure μ]
    {α c : ℝ} (hα : 0 < α) {n : U} (hc : 0 < c) (hn : ∀ w', m n w' = c)
    (hm : ∀ w', 0 ≤ m u w') (hw : μ {w} ≠ 0) (hu : 0 < m u w) :
    (speaker α 0 (gradedListener μ m) Measure.dirac w).real {n} <
        (speaker α 0 (gradedListener μ m) Measure.dirac w).real {u} ↔
      ∑ w', m u w' * μ.real {w'} < m u w := by
  have hμ : 0 < μ.real {w} := ENNReal.toReal_pos hw (measure_ne_top _ _)
  have hmean : 0 < ∑ w', m u w' * μ.real {w'} :=
    (mul_pos hu hμ).trans_le <| Finset.single_le_sum
      (fun w' _ ↦ mul_nonneg (hm w') measureReal_nonneg) (Finset.mem_univ w)
  have hL : gradedListener μ m n {w} ≠ 0 :=
    gradedListener_apply_singleton_ne_zero_iff.2 ⟨hn w ▸ hc, hw⟩
  have hL' : gradedListener μ m u {w} ≠ 0 :=
    gradedListener_apply_singleton_ne_zero_iff.2 ⟨hu, hw⟩
  have hnull : (gradedListener μ m n).real {w} = μ.real {w} := by
    rw [gradedListener_real_singleton fun w' ↦ hn w' ▸ hc.le]
    simp_rw [hn]
    rw [← Finset.mul_sum, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, mul_one,
      mul_div_cancel_left₀ _ hc.ne']
  rw [speaker_dirac_real_singleton_lt_iff_log hα hL hL']
  simp only [Pi.zero_apply, sub_zero]
  rw [← measureReal_def, ← measureReal_def, hnull, gradedListener_real_singleton hm,
    Real.log_lt_log_iff hμ (div_pos (mul_pos hu hμ) hmean), lt_div_iff₀ hmean,
    mul_comm (μ.real {w}), mul_lt_mul_iff_left₀ hμ]

variable [Nonempty W] (hm : ∀ w', 0 ≤ m u w') (hpos : 0 < ∑ w', m u w')
include hm hpos

/-- Against the uniform prior the graded listener gives a state its share of the degrees. -/
theorem gradedListener_uniformOn_apply_singleton (w : W) :
    gradedListener (uniformOn Set.univ) m u {w} = ENNReal.ofReal (m u w / ∑ w', m u w') :=
  Kernel.ofDensity_uniformOn_ofReal_apply_singleton _ u w hm hpos

theorem gradedListener_uniformOn_real_singleton (w : W) :
    (gradedListener (uniformOn Set.univ) m u).real {w} = m u w / ∑ w', m u w' := by
  rw [measureReal_def, gradedListener_uniformOn_apply_singleton hm hpos,
    ENNReal.toReal_ofReal (div_nonneg (hm w) hpos.le)]

/-- Against the uniform prior the graded listener ranks the states as the meaning does. -/
theorem gradedListener_uniformOn_apply_singleton_lt_iff :
    gradedListener (uniformOn Set.univ) m u {w} < gradedListener (uniformOn Set.univ) m u {w'} ↔
      m u w < m u w' := by
  rw [gradedListener_uniformOn_apply_singleton hm hpos,
    gradedListener_uniformOn_apply_singleton hm hpos,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg (hm w) hpos.le),
    div_lt_div_iff_of_pos_right hpos]

end RSA
