module

public import Linglib.Logic.Nonmonotonic.Entailment
public import Mathlib.Probability.ConditionalProbability

/-!
# Probabilistic entailment

Adams reads conditional assertions as demands for high conditional probability. A set of them
*probabilistically entails* an assertion when for every `ε` there is a `δ` such that every
probability measure proper for them that gives each premise conditional probability at least
`1 - δ` gives the conclusion at least `1 - ε`. The assertions a set probabilistically entails
form a preferential relation, so they include its preferential closure.

## Main definitions

* `Nonmonotonic.ProbabilisticallyEntails`: probabilistic entailment of a conditional assertion
  by a set of them.

## Main results

* `Nonmonotonic.isPreferential_probabilisticallyEntails`,
  `Nonmonotonic.preferentialClosure_le_probabilisticallyEntails`: the assertions a set
  probabilistically entails form a preferential relation, so they include its preferential
  closure.
* `Nonmonotonic.exists_probabilisticallyEntails_not_inter`: probabilistic entailment is not
  monotone in the premise of the assertion entailed.

## Implementation notes

Every set is measurable. Thresholds are extended nonnegative reals, and conditional probability
at least `1 - ε` is restated as `p (φ ∩ ψᶜ) ≤ ε * p φ`.

## TODO

* The converse of `Nonmonotonic.preferentialClosure_le_probabilisticallyEntails` for a finite,
  probabilistically consistent set of assertions, which rests on the representation of rational
  relations by finite ranked models.

## References

* [adams-1975]
* [lehmann-magidor-1992]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Nonmonotonic

variable {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  {K : Set Ω → Set Ω → Prop} {φ ψ χ : Set Ω}

/-- A set `K` of conditional assertions *probabilistically entails* the assertion that `ψ`
follows from `φ` when for every `ε` there is a `δ` such that every probability measure that
gives the premise of each of these assertions positive measure, and each assertion of `K`
conditional probability at least `1 - δ`, gives this one conditional probability at least
`1 - ε`. -/
def ProbabilisticallyEntails (K : Set Ω → Set Ω → Prop) (φ ψ : Set Ω) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (p : Measure Ω) [IsProbabilityMeasure p],
    (∀ α β, K α β → p α ≠ 0) → p φ ≠ 0 → (∀ α β, K α β → 1 - δ ≤ p[β | α]) → 1 - ε ≤ p[ψ | φ]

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
      calc p φ = p (φ ∩ ψ) + p (φ ∩ ψᶜ) := (measure_inter_add_sdiff φ .of_discrete).symm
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
