module

public import Studies.KehlerRohde2013
public import Linglib.Data.Statistics.KehlerRohde2019
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Kehler and Rohde (2019): Prominence and coherence in a Bayesian theory of pronoun interpretation

For a next-mention prior `μ` over referents and a production kernel `σ` from referents to forms of
reference, the Bayesian Model interprets a form `u` by the posterior `(σ†μ) u`,
$$P(r \mid u) = \frac{P(u \mid r)\,P(r)}{\sum_{r'} P(u \mid r')\,P(r')}.$$
The Mirror Model interprets it by the production rates `σ r {u}` normalized over the referents,
and the Expectancy Model by the prior `μ`.

The Mirror Model is the Bayesian Model at the uniform prior, and the Bayesian Model returns the
prior exactly when the referents the prior allows produce the form at one rate. The Bayesian odds
of two referents are their Mirror odds times their prior odds. With two referents and one
production kernel, a pronoun is taken to refer to the object more often under the prior that
favours the object more, and less often than the object is mentioned next when objects are
pronominalized less often than subjects. Some prior and production kernel print as the Mirror,
Expectancy and Bayesian columns of Table 4 together, whose observed rates show both effects and
lie closest to the Bayesian column.

## Implementation notes

* The referents are the subject and the object of an object-biased implicit-causality context,
  as positions, and the forms a pronoun and any other expression.
* The Expectancy Model has no definition of its own: the next-mention prior is a probability
  measure, which is its own normalization.
* The PDF read is the accepted manuscript, whose pagination differs from the journal's; tables
  are cited by number.

## References

* [kehler-rohde-2019]
* [kehler-rohde-2013]
-/

@[expose] public section

namespace KehlerRohde2019

open MeasureTheory ProbabilityTheory KehlerRohde2013
open scoped ENNReal

/-! ### The three models -/

section Models

variable {R F : Type*} [MeasurableSpace R] [MeasurableSpace F] [Fintype R]
  [MeasurableSingletonClass R] [Countable F] [MeasurableSingletonClass F]
  (μ : Measure R) (σ : Kernel R F)

/-- (10): The Mirror Model interprets a form by the rates at which the referents produce it,
normalized over the referents. -/
noncomputable def mirror : Kernel F R := Kernel.ofWeights fun u r ↦ σ r {u}

variable [StandardBorelSpace R] [Nonempty R] [IsFiniteKernel σ] {u : F}

-- the Mirror Model is the Bayesian Model at the uniform prior
theorem mirror_apply_eq_posterior (hu : (σ ∘ₘ uniformOn Set.univ) {u} ≠ 0) :
    mirror σ u = (σ†(uniformOn Set.univ)) u := by
  rw [mirror, ← Kernel.ofDensity_uniformOn_univ, Kernel.ofDensity_apply_eq_posterior σ _ hu]

-- (11): the Bayesian Model returns the prior exactly when the form is produced at one rate
theorem posterior_apply_eq_prior_iff [IsProbabilityMeasure μ] (hu : (σ ∘ₘ μ) {u} ≠ 0) :
    (σ†μ) u = μ ↔ ∃ c, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ᵐ r ∂μ, σ r {u} = c := by
  have h := cond_withDensity_eq_cond_iff μ (f := fun r ↦ σ r {u}) .univ
    (σ.measurable_coe (.singleton u)).aemeasurable (by simp) (by simp)
  rwa [cond_univ (μ := μ), Measure.restrict_univ,
    ← Kernel.ofDensity_apply μ (fun u r ↦ σ r {u}), Kernel.ofDensity_apply_eq_posterior σ μ hu] at h

/-- The Bayesian odds of two referents are their Mirror odds times their prior odds. -/
theorem posterior_real_singleton_div [IsFiniteMeasure μ] (hu : (σ ∘ₘ μ) {u} ≠ 0) (a b : R) :
    ((σ†μ) u).real {a} / ((σ†μ) u).real {b} =
      (mirror σ u).real {a} / (mirror σ u).real {b} * (μ.real {a} / μ.real {b}) := by
  have hZ : (σ ∘ₘ μ).real {u} ≠ 0 := (ENNReal.toReal_pos hu (measure_ne_top _ _)).ne'
  rw [posterior_real_singleton σ μ hu, posterior_real_singleton σ μ hu,
    div_div_div_cancel_right₀ hZ, mirror,
    Kernel.ofWeights_real_singleton (fun u r ↦ σ r {u}) u fun _ ↦ measure_ne_top _ _,
    Kernel.ofWeights_real_singleton (fun u r ↦ σ r {u}) u fun _ ↦ measure_ne_top _ _]
  simp only [measureReal_def]
  rcases eq_or_ne (∑ r, (σ r {u}).toReal) 0 with h | h
  · simp [(Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).1 h]
  · rw [div_div_div_cancel_right₀ h]
    ring

end Models

/-! ### The interpretation of a pronoun -/

section Predictions

instance : Nonempty Position := ⟨.subject⟩

variable (μ ν : Measure Position) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (σ : Kernel Position Form) [IsFiniteKernel σ]

private theorem eq_or_eq (r : Position) : r = .nonSubject ∨ r = .subject := by cases r <;> simp

/-- A pronoun is taken to refer to the object more often under the prior that favours the object
more, when both can be pronominalized. -/
theorem posterior_object_lt_of_prior_lt (hs : σ .subject {.pronoun} ≠ 0)
    (ho : σ .nonSubject {.pronoun} ≠ 0) (h : μ.real {.nonSubject} < ν.real {.nonSubject}) :
    ((σ†μ) .pronoun).real {.nonSubject} < ((σ†ν) .pronoun).real {.nonSubject} :=
  posterior_real_singleton_lt_posterior_of_pair σ μ (by decide) (fun r _ ↦ eq_or_eq r)
    (fun r _ ↦ eq_or_eq r) ho hs h

/-- A pronoun is taken to refer to the object less often than the object is mentioned next exactly
when objects are pronominalized less often than subjects. -/
theorem posterior_object_lt_prior_iff (hs : μ {.subject} ≠ 0) (ho : μ {.nonSubject} ≠ 0)
    (hu : (σ ∘ₘ μ) {.pronoun} ≠ 0) :
    ((σ†μ) .pronoun).real {.nonSubject} < μ.real {.nonSubject} ↔
      (σ .nonSubject).real {.pronoun} < (σ .subject).real {.pronoun} :=
  posterior_real_singleton_lt_iff_of_pair σ μ (by decide) (fun r _ ↦ eq_or_eq r) hu ho hs

end Predictions

/-! ### Table 4 -/

section Witness

open unitInterval

variable (e m : I)

/-- A production kernel that pronominalizes the object at rate `m` and the subject at `1 - m`. -/
private noncomputable def production : Kernel Position Form :=
  Kernel.ofFunOfCountable fun
    | .nonSubject => Ber(.pronoun, .other, m)
    | .subject => Ber(.pronoun, .other, σ m)

private instance : IsMarkovKernel (production m) :=
  ⟨fun r ↦ by cases r <;> exact inferInstanceAs (IsProbabilityMeasure Ber(_, _, _))⟩

private theorem production_real (r : Position) :
    (production m r).real {.pronoun} = match r with | .nonSubject => m | .subject => 1 - m := by
  cases r <;>
    simp [production, Kernel.ofFunOfCountable,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (.singleton Form.pronoun)]

private theorem exists_roundsTo (h : 0 < (e : ℝ) * m + (1 - e) * (1 - m))
    {dm de db : Data.Statistics.Decimal} (hm : RoundsTo m dm) (he : RoundsTo e de)
    (hb : RoundsTo (e * m / (e * m + (1 - e) * (1 - m))) db) :
    ∃ (μ : Measure Position) (_ : IsProbabilityMeasure μ) (κ : Kernel Position Form)
      (_ : IsMarkovKernel κ), RoundsTo ((mirror κ .pronoun).real {.nonSubject}) dm ∧
        RoundsTo (μ.real {.nonSubject}) de ∧
        RoundsTo (((κ†μ) .pronoun).real {.nonSubject}) db := by
  refine ⟨Ber(.nonSubject, .subject, e), inferInstance, production m, inferInstance, ?_⟩
  have hne : Position.nonSubject ≠ .subject := by decide
  have hsupp (r : Position) (_ : Ber(Position.nonSubject, .subject, e) {r} ≠ 0) :
      r = .nonSubject ∨ r = .subject := eq_or_eq r
  have he₁ : Ber(Position.nonSubject, .subject, e).real {.nonSubject} = e :=
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (.singleton _) rfl (by simp)
  have he' : Ber(Position.nonSubject, .subject, e).real {.subject} = 1 - e := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (.singleton _) (by simp) rfl]
  have hZ := Measure.comp_real_singleton_of_pair (production m) _ hne hsupp Form.pronoun
  rw [he₁, he', production_real, production_real] at hZ
  have hu : (production m ∘ₘ Ber(Position.nonSubject, .subject, e)) {.pronoun} ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0] at hZ
    exact h.ne hZ
  rw [he₁, posterior_real_singleton _ _ hu, hZ, he₁, production_real, mirror,
    Kernel.ofWeights_real_singleton (fun u r ↦ production m r {u}) _ fun _ ↦ measure_ne_top _ _,
    show (Finset.univ : Finset Position) = {.nonSubject, .subject} by decide,
    Finset.sum_pair hne, ← measureReal_def, ← measureReal_def, production_real, production_real]
  exact ⟨by simpa using hm, he, hb⟩

end Witness

/-- Some next-mention prior and production kernel print as the Mirror, Expectancy and Bayesian
columns of Table 4 together. -/
theorem exists_roundsTo_objectReference (c : RC) :
    ∃ (μ : Measure Position) (_ : IsProbabilityMeasure μ) (σ : Kernel Position Form)
      (_ : IsMarkovKernel σ),
      RoundsTo ((mirror σ .pronoun).real {.nonSubject}) (objectReference c).mirror ∧
        RoundsTo (μ.real {.nonSubject}) (objectReference c).expectancy ∧
        RoundsTo (((σ†μ) .pronoun).real {.nonSubject}) (objectReference c).bayesian := by
  cases c
  · refine exists_roundsTo ⟨3854 / 10000, by norm_num, by norm_num⟩
      ⟨3214 / 10000, by norm_num, by norm_num⟩ (by norm_num) ?_ ?_ ?_ <;>
    norm_num [RoundsTo, objectReference, Data.Statistics.Decimal.toRat, abs_le]
  · refine exists_roundsTo ⟨5424 / 10000, by norm_num, by norm_num⟩
      ⟨3344 / 10000, by norm_num, by norm_num⟩ (by norm_num) ?_ ?_ ?_ <;>
    norm_num [RoundsTo, objectReference, Data.Statistics.Decimal.toRat, abs_le]

theorem objectReference_effects :
    (∀ c, (objectReference c).mirror.toRat < 1 / 2) ∧
      (objectReference .explanation).expectancy.toRat <
        (objectReference .noExplanation).expectancy.toRat ∧
      (objectReference .explanation).actual.toRat <
        (objectReference .noExplanation).actual.toRat ∧
      ∀ c, (objectReference c).actual.toRat < (objectReference c).expectancy.toRat := by
  refine ⟨fun c ↦ ?_, ?_, ?_, fun c ↦ ?_⟩ <;> try cases c
  all_goals norm_num [objectReference, Data.Statistics.Decimal.toRat]

/-- The Bayesian prediction is the closest of the three to the observed rate of reference to the
object in both conditions, and it fits best over participants and over items. -/
theorem bayesian_closest :
    (∀ c, |(objectReference c).actual.toRat - (objectReference c).bayesian.toRat| <
        |(objectReference c).actual.toRat - (objectReference c).mirror.toRat| ∧
      |(objectReference c).actual.toRat - (objectReference c).bayesian.toRat| <
        |(objectReference c).actual.toRat - (objectReference c).expectancy.toRat|) ∧
    ∀ m, m ≠ .bayesian → (fit m).participants.toRat < (fit .bayesian).participants.toRat ∧
      (fit m).items.toRat < (fit .bayesian).items.toRat := by
  refine ⟨fun c ↦ ?_, fun m hm ↦ ?_⟩
  · cases c <;> norm_num [objectReference, Data.Statistics.Decimal.toRat, abs_of_nonneg,
      abs_of_nonpos]
  · cases m <;> first
      | exact absurd rfl hm
      | norm_num [fit, Data.Statistics.Decimal.toRat]

end KehlerRohde2019

