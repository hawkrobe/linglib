module

public import Linglib.Logic.Nonmonotonic.Threshold
public import Linglib.Logic.Nonmonotonic.Plausibility
public import Linglib.Logic.Nonmonotonic.Rational
public import Linglib.Logic.Nonmonotonic.Entailment
public import Mathlib.Probability.ConditionalProbability

/-!
# Probabilistic consequence

A measure `μ` and a threshold `t` define a consequence relation: `ψ` follows from `φ` when `φ`
has measure zero or the probability of `ψ` conditional on `φ` is at least `t`. Equivalently
`t * μ φ ≤ μ (φ ∩ ψ)`. For a threshold at most one the relation satisfies the family O. The
default consequence of the order `μ` induces on sets is the strict form at threshold one half:
`ψ` follows from `φ` when `φ` has measure zero or `μ (φ ∩ ψᶜ) < μ (φ ∩ ψ)`. At threshold one `ψ`
follows from `φ` when `φ` lies in `ψ` up to a null set, a relation that is rational because it
is monotone in the premise.

Adams reads conditional assertions as demands for high conditional probability. A set of them
probabilistically entails an assertion when for every `ε` there is a `δ` such that every
probability function proper for them that gives each premise at least `1 - δ` gives the
conclusion at least `1 - ε`.

## Main definitions

* `Nonmonotonic.thresholdConsequence`: the consequence relation of a measure at a threshold.
* `Nonmonotonic.ProbabilisticallyEntails`: probabilistic entailment of a conditional assertion
  by a set of them.

## Main results

* `Nonmonotonic.isSystemO_thresholdConsequence`: the relation satisfies the family O.
* `Nonmonotonic.thresholdConsequence_one_iff`, `Nonmonotonic.isRational_thresholdConsequence_one`:
  at threshold one a consequence follows when the premise lies in it up to a null set, and the
  relation is rational and preserved under strengthening the premise.
* `Nonmonotonic.isPreferential_probabilisticallyEntails`,
  `Nonmonotonic.preferentialClosure_le_probabilisticallyEntails`: the assertions a set
  probabilistically entails form a preferential relation, so they include its preferential
  closure.
* `Nonmonotonic.exists_probabilisticallyEntails_not_inter`: probabilistic entailment is not
  monotone in the premise of the assertion entailed.
* `Nonmonotonic.default_preimage_ge_iff_probably_cond`: the default consequence of the order a
  measure induces is what is probable under the conditioned measure.

## Implementation notes

The measure is finite and every set is measurable, and the threshold is an extended nonnegative
real at most one.

## TODO

* For each threshold strictly between zero and one, a probability function whose relation fails
  And.
* The converse of `Nonmonotonic.preferentialClosure_le_probabilisticallyEntails` for a finite,
  probabilistically consistent set of assertions, which rests on the representation of rational
  relations by finite ranked models.

## References

* [adams-1975]
* [hawthorne-makinson-2007]
* [lehmann-magidor-1992]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Nonmonotonic

variable {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (μ : Measure Ω)
  [IsFiniteMeasure μ] (t : ℝ≥0∞) {φ ψ : Set Ω}

/-- The consequence relation of a measure at a threshold: `ψ` follows from `φ` when `φ` has
measure zero or the probability of `ψ` conditional on `φ` is at least the threshold. -/
def thresholdConsequence : Set Ω → Set Ω → Prop :=
  fun φ ψ ↦ μ φ = 0 ∨ t ≤ μ[ψ | φ]

variable {μ t}

theorem thresholdConsequence_iff_mul_le :
    thresholdConsequence μ t φ ψ ↔ t * μ φ ≤ μ (φ ∩ ψ) := by
  rcases eq_or_ne (μ φ) 0 with h0 | h0
  · simp [thresholdConsequence, h0]
  · rw [thresholdConsequence, cond_apply .of_discrete, or_iff_right h0, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (measure_ne_top μ φ))]

omit [IsFiniteMeasure μ] in
private theorem measure_inter_add_inter_compl (s u : Set Ω) : μ (s ∩ u) + μ (s ∩ uᶜ) = μ s :=
  measure_inter_add_sdiff s .of_discrete

/-- The consequence relation of a measure at a threshold at most one satisfies the family O. -/
theorem isSystemO_thresholdConsequence (ht : t ≤ 1) : IsSystemO (thresholdConsequence μ t) where
  refl φ := thresholdConsequence_iff_mul_le.2 <| by
    rw [Set.inter_self]
    exact mul_le_of_le_one_left' ht
  rightWeakening h hψχ := thresholdConsequence_iff_mul_le.2 <|
    (thresholdConsequence_iff_mul_le.1 h).trans (measure_mono (Set.inter_subset_inter_right _ hψχ))
  veryCautiousMonotonicity {φ ψ χ} h := thresholdConsequence_iff_mul_le.2 <|
    calc t * μ (φ ∩ ψ) ≤ t * μ φ := by gcongr; exact Set.inter_subset_left
      _ ≤ μ (φ ∩ (ψ ∩ χ)) := thresholdConsequence_iff_mul_le.1 h
      _ = μ (φ ∩ ψ ∩ χ) := by rw [Set.inter_assoc]
  weakOr {φ ψ χ} h₁ h₂ := thresholdConsequence_iff_mul_le.2 <|
    calc t * μ φ = t * μ (φ ∩ ψ) + t * μ (φ ∩ ψᶜ) := by
          rw [← mul_add, measure_inter_add_inter_compl]
      _ ≤ μ (φ ∩ ψ ∩ χ) + μ (φ ∩ ψᶜ ∩ χ) := add_le_add
          (thresholdConsequence_iff_mul_le.1 h₁) (thresholdConsequence_iff_mul_le.1 h₂)
      _ = μ (φ ∩ χ ∩ ψ) + μ (φ ∩ χ ∩ ψᶜ) := by
          rw [Set.inter_right_comm φ ψ χ, Set.inter_right_comm φ ψᶜ χ]
      _ = μ (φ ∩ χ) := measure_inter_add_inter_compl _ _
  weakAnd {φ ψ χ} h₁ h₂ := thresholdConsequence_iff_mul_le.2 <| by
    have hz : t * μ (φ ∩ χᶜ) = 0 := by
      simpa [Set.inter_assoc] using thresholdConsequence_iff_mul_le.1 h₂
    rcases mul_eq_zero.1 hz with rfl | h0
    · simp
    · calc t * μ φ ≤ μ (φ ∩ ψ) := thresholdConsequence_iff_mul_le.1 h₁
        _ = μ (φ ∩ ψ ∩ χ) + μ (φ ∩ ψ ∩ χᶜ) := (measure_inter_add_inter_compl _ _).symm
        _ = μ (φ ∩ ψ ∩ χ) := by
            have hsub : φ ∩ ψ ∩ χᶜ ⊆ φ ∩ χᶜ := fun x hx ↦ ⟨hx.1.1, hx.2⟩
            rw [measure_mono_null hsub h0, add_zero]
        _ = μ (φ ∩ (ψ ∩ χ)) := by rw [Set.inter_assoc]

/-! ### Threshold one -/

theorem thresholdConsequence_one_iff_measure_sdiff :
    thresholdConsequence μ 1 φ ψ ↔ μ (φ \ ψ) = 0 := by
  rw [thresholdConsequence_iff_mul_le, one_mul, Set.sdiff_eq,
    ← measure_inter_add_inter_compl φ ψ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_zero]⟩
  exact nonpos_iff_eq_zero.1 <|
    (ENNReal.add_le_add_iff_left (measure_ne_top μ (φ ∩ ψ))).1 (by simpa using h)

/-- At threshold one a consequence follows when the premise lies in it up to a null set. -/
theorem thresholdConsequence_one_iff : thresholdConsequence μ 1 φ ψ ↔ φ ≤ᵐ[μ] ψ :=
  thresholdConsequence_one_iff_measure_sdiff.trans ae_subset.symm

/-- At threshold one a consequence of a premise is a consequence of every stronger premise. -/
theorem thresholdConsequence_one_anti {φ' : Set Ω} (hφ : φ' ⊆ φ)
    (h : thresholdConsequence μ 1 φ ψ) : thresholdConsequence μ 1 φ' ψ :=
  thresholdConsequence_one_iff_measure_sdiff.2 <| measure_mono_null
    (Set.sdiff_subset_sdiff_left hφ) (thresholdConsequence_one_iff_measure_sdiff.1 h)

/-- At threshold one the consequence relation of a measure is rational. -/
theorem isRational_thresholdConsequence_one : IsRational (thresholdConsequence μ 1) where
  refl _ := thresholdConsequence_one_iff_measure_sdiff.2 (by simp)
  rightWeakening h hψχ := thresholdConsequence_one_iff_measure_sdiff.2 <| measure_mono_null
    (Set.sdiff_subset_sdiff_right hψχ) (thresholdConsequence_one_iff_measure_sdiff.1 h)
  and h h' := thresholdConsequence_one_iff_measure_sdiff.2 <| by
    rw [Set.sdiff_inter]
    exact measure_union_null (thresholdConsequence_one_iff_measure_sdiff.1 h)
      (thresholdConsequence_one_iff_measure_sdiff.1 h')
  or h h' := thresholdConsequence_one_iff_measure_sdiff.2 <| by
    rw [Set.union_sdiff_distrib]
    exact measure_union_null (thresholdConsequence_one_iff_measure_sdiff.1 h)
      (thresholdConsequence_one_iff_measure_sdiff.1 h')
  cautiousMonotonicity _ h := thresholdConsequence_one_anti Set.inter_subset_left h
  rationalMonotonicity h _ := thresholdConsequence_one_anti Set.inter_subset_left h

/-! ### Default consequence -/

open ComparativeProbability

omit [DiscreteMeasurableSpace Ω] [IsFiniteMeasure μ] in
theorem default_preimage_ge_iff :
    Default (μ ⁻¹'o (· ≥ ·)) φ ψ ↔ μ φ = 0 ∨ μ (φ ∩ ψᶜ) < μ (φ ∩ ψ) := by
  simp only [Default, AsymmRel, Order.Preimage, ge_iff_le, measure_empty, nonpos_iff_eq_zero,
    not_le]
  exact or_congr_right ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩

/-- The default consequences of a premise of positive measure are the sets that are probable
once the measure is conditioned on the premise. -/
theorem default_preimage_ge_iff_probably_cond (hφ : μ φ ≠ 0) :
    Default (μ ⁻¹'o (· ≥ ·)) φ ψ ↔ Probably (μ[|φ] ⁻¹'o (· ≥ ·)) ψ := by
  have h : μ[ψᶜ | φ] < μ[ψ | φ] ↔ μ (φ ∩ ψᶜ) < μ (φ ∩ ψ) := by
    rw [cond_apply .of_discrete, cond_apply .of_discrete]
    exact ENNReal.mul_lt_mul_iff_right (ENNReal.inv_ne_zero.2 (measure_ne_top μ φ))
      (ENNReal.inv_ne_top.2 hφ)
  rw [default_preimage_ge_iff, or_iff_right hφ, ← h]
  simp only [Probably, AsymmRel, Order.Preimage, ge_iff_le, not_le]
  exact ⟨fun h ↦ ⟨h.le, h⟩, And.right⟩

/-! ### Probabilistic entailment -/

section Entailment

variable {K : Set Ω → Set Ω → Prop} {χ : Set Ω}

/-- A set `K` of conditional assertions *probabilistically entails* the assertion that `ψ`
follows from `φ` when for every `ε` there is a `δ` such that every probability measure that
gives the premise of each of these assertions positive measure, and each assertion of `K`
conditional probability at least `1 - δ`, gives this one conditional probability at least
`1 - ε`. -/
def ProbabilisticallyEntails (K : Set Ω → Set Ω → Prop) (φ ψ : Set Ω) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (p : Measure Ω) [IsProbabilityMeasure p],
    (∀ α β, K α β → p α ≠ 0) → p φ ≠ 0 → (∀ α β, K α β → 1 - δ ≤ p[β | α]) → 1 - ε ≤ p[ψ | φ]

omit [IsFiniteMeasure μ] in
theorem one_sub_le_cond_iff {p : Measure Ω} [IsFiniteMeasure p] {ε : ℝ≥0∞} (hφ : p φ ≠ 0) :
    1 - ε ≤ p[ψ | φ] ↔ p (φ ∩ ψᶜ) ≤ ε * p φ := by
  have := cond_isProbabilityMeasure hφ
  rw [tsub_le_iff_tsub_le, ← prob_compl_eq_one_sub .of_discrete, cond_apply .of_discrete,
    ENNReal.inv_mul_le_iff hφ (measure_ne_top p φ), mul_comm]

theorem probabilisticallyEntails_iff :
    ProbabilisticallyEntails K φ ψ ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ (p : Measure Ω) [IsProbabilityMeasure p], (∀ α β, K α β → p α ≠ 0) → p φ ≠ 0 →
        (∀ α β, K α β → p (α ∩ βᶜ) ≤ δ * p α) → p (φ ∩ ψᶜ) ≤ ε * p φ := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h'⟩ := h ε hε
    exact ⟨δ, hδ, fun p _ hK hφ hp ↦ (one_sub_le_cond_iff hφ).1 <|
      h' p hK hφ fun α β hαβ ↦ (one_sub_le_cond_iff (hK α β hαβ)).2 (hp α β hαβ)⟩
  · intro h ε hε
    obtain ⟨δ, hδ, h'⟩ := h ε hε
    exact ⟨δ, hδ, fun p _ hK hφ hp ↦ (one_sub_le_cond_iff hφ).2 <|
      h' p hK hφ fun α β hαβ ↦ (one_sub_le_cond_iff (hK α β hαβ)).1 (hp α β hαβ)⟩

/-- A set of conditional assertions probabilistically entails each of its members. -/
theorem le_probabilisticallyEntails : K ≤ ProbabilisticallyEntails K := fun φ ψ h ↦
  probabilisticallyEntails_iff.2 fun ε hε ↦ ⟨ε, hε, fun _ _ _ _ hp ↦ hp φ ψ h⟩

private theorem le_two_mul_of_le_add_half {x a : ℝ≥0∞} (hx : x ≠ ∞) (h : x ≤ a + 2⁻¹ * x) :
    x ≤ 2 * a := by
  have h2 : 2⁻¹ * x + 2⁻¹ * x = x := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h3 : 2⁻¹ * x ≤ a :=
    (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by simp) hx)).1 (h2.le.trans h)
  calc x = 2 * (2⁻¹ * x) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * a := by gcongr

/-- The assertions a set of conditional assertions probabilistically entails form a preferential
relation. -/
theorem isPreferential_probabilisticallyEntails (K : Set Ω → Set Ω → Prop) :
    IsPreferential (ProbabilisticallyEntails K) where
  refl φ := probabilisticallyEntails_iff.2 fun ε _ ↦ ⟨1, one_pos, fun p _ _ _ _ ↦ by simp⟩
  rightWeakening h hψχ := probabilisticallyEntails_iff.2 fun ε hε ↦ by
    obtain ⟨δ, hδ, h'⟩ := probabilisticallyEntails_iff.1 h ε hε
    exact ⟨δ, hδ, fun p _ hK hφ hp ↦ (measure_mono
      (Set.inter_subset_inter_right _ (Set.compl_subset_compl.2 hψχ))).trans (h' p hK hφ hp)⟩
  and {φ ψ χ} h₁ h₂ := probabilisticallyEntails_iff.2 fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁, h₁'⟩ := probabilisticallyEntails_iff.1 h₁ _ (ENNReal.half_pos hε.ne')
    obtain ⟨δ₂, hδ₂, h₂'⟩ := probabilisticallyEntails_iff.1 h₂ _ (ENNReal.half_pos hε.ne')
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p _ hK hφ hp ↦ ?_⟩
    have a := h₁' p hK hφ fun α β hαβ ↦
      (hp α β hαβ).trans (mul_le_mul_left (min_le_left _ _) _)
    have b := h₂' p hK hφ fun α β hαβ ↦
      (hp α β hαβ).trans (mul_le_mul_left (min_le_right _ _) _)
    calc p (φ ∩ (ψ ∩ χ)ᶜ) = p (φ ∩ ψᶜ ∪ φ ∩ χᶜ) := by
          rw [Set.compl_inter, Set.inter_union_distrib_left]
      _ ≤ p (φ ∩ ψᶜ) + p (φ ∩ χᶜ) := measure_union_le _ _
      _ ≤ ε / 2 * p φ + ε / 2 * p φ := add_le_add a b
      _ = ε * p φ := by rw [← add_mul, ENNReal.add_halves]
  or {φ ψ χ} h₁ h₂ := probabilisticallyEntails_iff.2 fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁, h₁'⟩ := probabilisticallyEntails_iff.1 h₁ _ (ENNReal.half_pos hε.ne')
    obtain ⟨δ₂, hδ₂, h₂'⟩ := probabilisticallyEntails_iff.1 h₂ _ (ENNReal.half_pos hε.ne')
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p _ hK _ hp ↦ ?_⟩
    have a : p (φ ∩ χᶜ) ≤ ε / 2 * p φ := by
      by_cases h0 : p φ = 0
      · exact (measure_mono_null Set.inter_subset_left h0).le.trans zero_le
      · exact h₁' p hK h0 fun α β hαβ ↦
          (hp α β hαβ).trans (mul_le_mul_left (min_le_left _ _) _)
    have b : p (ψ ∩ χᶜ) ≤ ε / 2 * p ψ := by
      by_cases h0 : p ψ = 0
      · exact (measure_mono_null Set.inter_subset_left h0).le.trans zero_le
      · exact h₂' p hK h0 fun α β hαβ ↦
          (hp α β hαβ).trans (mul_le_mul_left (min_le_right _ _) _)
    calc p ((φ ∪ ψ) ∩ χᶜ) = p (φ ∩ χᶜ ∪ ψ ∩ χᶜ) := by rw [Set.union_inter_distrib_right]
      _ ≤ p (φ ∩ χᶜ) + p (ψ ∩ χᶜ) := measure_union_le _ _
      _ ≤ ε / 2 * p φ + ε / 2 * p ψ := add_le_add a b
      _ ≤ ε / 2 * p (φ ∪ ψ) + ε / 2 * p (φ ∪ ψ) := by
          gcongr
          exacts [Set.subset_union_left, Set.subset_union_right]
      _ = ε * p (φ ∪ ψ) := by rw [← add_mul, ENNReal.add_halves]
  cautiousMonotonicity {φ ψ χ} h₁ h₂ := probabilisticallyEntails_iff.2 fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁, h₁'⟩ := probabilisticallyEntails_iff.1 h₁ 2⁻¹ (by simp)
    obtain ⟨δ₂, hδ₂, h₂'⟩ := probabilisticallyEntails_iff.1 h₂ _ (ENNReal.half_pos hε.ne')
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p _ hK hφψ hp ↦ ?_⟩
    have hφ : p φ ≠ 0 := fun h ↦ hφψ (measure_mono_null Set.inter_subset_left h)
    have a := h₁' p hK hφ fun α β hαβ ↦
      (hp α β hαβ).trans (mul_le_mul_left (min_le_left _ _) _)
    have b := h₂' p hK hφ fun α β hαβ ↦
      (hp α β hαβ).trans (mul_le_mul_left (min_le_right _ _) _)
    have key : p φ ≤ 2 * p (φ ∩ ψ) := le_two_mul_of_le_add_half (measure_ne_top p φ) <| by
      calc p φ = p (φ ∩ ψ) + p (φ ∩ ψᶜ) := (measure_inter_add_inter_compl φ ψ).symm
        _ ≤ p (φ ∩ ψ) + 2⁻¹ * p φ := by gcongr
    calc p (φ ∩ ψ ∩ χᶜ) ≤ p (φ ∩ χᶜ) :=
          measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)
      _ ≤ ε / 2 * p φ := b
      _ ≤ ε / 2 * (2 * p (φ ∩ ψ)) := by gcongr
      _ = ε * p (φ ∩ ψ) := by
          rw [← mul_assoc, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Every assertion in the preferential closure of a set of conditional assertions is
probabilistically entailed by it. -/
theorem preferentialClosure_le_probabilisticallyEntails (K : Set Ω → Set Ω → Prop) :
    preferentialClosure K ≤ ProbabilisticallyEntails K :=
  (isPreferential_probabilisticallyEntails K).preferentialClosure_le le_probabilisticallyEntails

end Entailment

/-- Probabilistic entailment is not monotone in the premise of the assertion entailed: a set
can entail that `ψ` follows from `φ` and not that it follows from `φ ∩ χ`. -/
theorem exists_probabilisticallyEntails_not_inter :
    ∃ (K : Set Bool → Set Bool → Prop) (φ ψ χ : Set Bool),
      ProbabilisticallyEntails K φ ψ ∧ ¬ ProbabilisticallyEntails K (φ ∩ χ) ψ := by
  refine ⟨fun α β ↦ α = Set.univ ∧ β = {true}, Set.univ, {true}, {false},
    le_probabilisticallyEntails _ _ ⟨rfl, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨δ, hδ, h'⟩ := probabilisticallyEntails_iff.1 h 2⁻¹ (by simp)
  have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  set t : ℝ≥0∞ := min δ 2⁻¹ with ht
  have ht0 : t ≠ 0 := (lt_min hδ (by simp)).ne'
  have ht2 : t ≤ 2⁻¹ := min_le_right _ _
  have ht1 : t ≤ 1 := ht2.trans (by simp)
  let p : Measure Bool := (1 - t) • Measure.dirac true + t • Measure.dirac false
  have : IsProbabilityMeasure p := ⟨by simp [p, tsub_add_cancel_of_le ht1]⟩
  have hf : p {false} = t := by simp [p]
  have hK : ∀ α β : Set Bool, α = Set.univ ∧ β = {true} → p α ≠ 0 := by
    rintro _ _ ⟨rfl, rfl⟩
    rw [measure_univ]
    exact one_ne_zero
  have hp : ∀ α β : Set Bool, α = Set.univ ∧ β = {true} → p (α ∩ βᶜ) ≤ δ * p α := by
    rintro _ _ ⟨rfl, rfl⟩
    rw [Set.univ_inter, hc, hf, measure_univ, mul_one]
    exact min_le_left _ _
  have key := h' p hK (by rw [Set.univ_inter, hf]; exact ht0) hp
  rw [Set.univ_inter, hc, Set.inter_self, hf, mul_comm, ← div_eq_mul_inv] at key
  exact absurd key (not_le.2 (ENNReal.half_lt_self ht0 (ne_top_of_le_ne_top (by simp) ht2)))


end Nonmonotonic
