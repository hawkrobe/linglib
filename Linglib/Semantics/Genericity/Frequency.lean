module

public import Linglib.Semantics.Genericity.Normality
public import Linglib.Core.Probability.ConditionalProbability

/-!
# Frequency determiners

A measure `μ` on a type `X` of cases gives each restrictor `R` and matrix `S` a prevalence, the
conditional probability `μ[S | R]` of the matrix given the restrictor. A frequency determiner
puts a requirement `c` on the prevalence, `freq μ c R S ↔ c (μ[S | R])`. The requirements
`· = 0`, `0 < ·` and `· = 1` give *never*, *sometimes* and *always*, and `θ < ·` gives the
generic operator with a threshold `θ` on prevalence.

A frequency determiner and the GEN of a normality are determiners on the same cases. When every
case has positive measure, the GEN of a normality is the frequency determiner *never* applied to
the normal cases of the restrictor and the complement of the matrix: no normal case is an
exception. A threshold on prevalence tolerates exceptions among all the cases of the restrictor
instead. Over disjoint restrictors a threshold determiner holds of the union when it holds of
both, and holds of one of the two when it holds of the union, as the GEN of a rational normality
does over any two restrictors.

## Main definitions

* `Genericity.freq`: the determiner that puts a requirement on the prevalence.

## Main results

* `Genericity.Normality.gen_iff_freq`: the GEN of a normality is *never an exception* among the
  normal cases.
* `Genericity.freq_lt_union`, `Genericity.freq_lt_or_of_union`: a threshold on prevalence over
  the union of two disjoint restrictors.
* `Genericity.freq_lt_singleton_iff`: a threshold below one on a single case of positive measure
  says that the matrix holds of it.

## Implementation notes

The conditional probability on a null restrictor is `0`, so a threshold determiner is false
there, where the GEN of a normality is true of a restrictor with no normal case.

## References

* [cohen-1999a]
* [krifka-etal-1995]
-/

@[expose] public section

namespace Genericity

open Quantifier MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The frequency determiner of a requirement `c` holds of a restrictor and a matrix when the
conditional probability of the matrix given the restrictor meets `c`. -/
def freq (c : ℝ≥0∞ → Prop) : Det X := fun R S ↦ c (μ[S | R])

variable {μ} {R R' S : Set X} {c : ℝ≥0∞ → Prop} {θ : ℝ≥0∞}

theorem scopeMonotone_freq (hc : Monotone c) : (freq μ c).ScopeMonotone :=
  fun _ _ _ h ↦ hc (measure_mono h)

theorem freq_inter_left (hR : MeasurableSet R) : freq μ c R (R ∩ S) ↔ freq μ c R S := by
  rw [freq, freq, cond_inter_self hR]

/-- A frequency determiner is conservative. -/
theorem conservative_freq [DiscreteMeasurableSpace X] (c : ℝ≥0∞ → Prop) :
    (freq μ c).Conservative :=
  fun _ _ ↦ (freq_inter_left .of_discrete).symm

section IsFiniteMeasure

variable [IsFiniteMeasure μ]

theorem freq_eq_zero_iff (hR : MeasurableSet R) : freq μ (· = 0) R S ↔ R ≤ᵐ[μ] Sᶜ :=
  cond_apply_eq_zero_iff hR

theorem freq_pos_iff (hR : MeasurableSet R) : freq μ (0 < ·) R S ↔ ¬ R ≤ᵐ[μ] Sᶜ :=
  pos_iff_ne_zero.trans (cond_apply_eq_zero_iff hR).not

theorem freq_eq_one_iff (hR : MeasurableSet R) (hS : MeasurableSet S) (h : μ R ≠ 0) :
    freq μ (· = 1) R S ↔ R ≤ᵐ[μ] S :=
  cond_apply_eq_one_iff hR hS h

variable [DiscreteMeasurableSpace X]

/-- When every case has positive measure, the GEN of a normality says that the exceptions to the
matrix have prevalence zero among the normal cases of the restrictor. -/
theorem Normality.gen_iff_freq (N : Normality X) (hμ : ∀ x, μ {x} ≠ 0) :
    N.gen R S ↔ freq μ (· = 0) (N.normal R) Sᶜ := by
  rw [freq_eq_zero_iff .of_discrete, compl_compl, ae_subset]
  refine ⟨fun h ↦ by rw [sdiff_eq_empty.2 h, measure_empty], fun h x hx ↦ by_contra fun hxS ↦ ?_⟩
  have hx' : {x} ⊆ N.normal R \ S := singleton_subset_iff.2 ⟨hx, hxS⟩
  exact hμ x (measure_mono_null hx' h)

private theorem freq_lt_union_iff (h : Disjoint R R') :
    freq μ (θ < ·) (R ∪ R') S ↔ θ * μ R + θ * μ R' < μ (R ∩ S) + μ (R' ∩ S) := by
  rw [freq, lt_cond_iff_mul_lt .of_discrete, measure_union h .of_discrete, mul_add,
    union_inter_distrib_right,
    measure_union (h.mono inter_subset_left inter_subset_left) .of_discrete]

/-- A threshold on prevalence that holds of two disjoint restrictors holds of their union. -/
theorem freq_lt_union (h : Disjoint R R') (h₁ : freq μ (θ < ·) R S) (h₂ : freq μ (θ < ·) R' S) :
    freq μ (θ < ·) (R ∪ R') S := by
  rw [freq, lt_cond_iff_mul_lt .of_discrete] at h₁ h₂
  exact (freq_lt_union_iff h).2 (ENNReal.add_lt_add h₁ h₂)

/-- A threshold on prevalence that holds of the union of two disjoint restrictors holds of one
of them. -/
theorem freq_lt_or_of_union (h : Disjoint R R') (hS : freq μ (θ < ·) (R ∪ R') S) :
    freq μ (θ < ·) R S ∨ freq μ (θ < ·) R' S := by
  simp only [freq, lt_cond_iff_mul_lt (μ := μ) (MeasurableSet.of_discrete (s := R)),
    lt_cond_iff_mul_lt (μ := μ) (MeasurableSet.of_discrete (s := R'))]
  by_contra hne
  rw [not_or, not_lt, not_lt] at hne
  exact absurd ((freq_lt_union_iff h).1 hS) (not_lt.2 (add_le_add hne.1 hne.2))

/-- A threshold below one on a single case of positive measure says that the matrix holds of
it. -/
theorem freq_lt_singleton_iff {a : X} (h : μ {a} ≠ 0) (hθ : θ < 1) :
    freq μ (θ < ·) {a} S ↔ a ∈ S := by
  rw [freq, cond_singleton μ h (measure_ne_top _ _), Measure.dirac_apply' _ .of_discrete]
  by_cases ha : a ∈ S <;> simp [ha, hθ]

end IsFiniteMeasure

end Genericity
