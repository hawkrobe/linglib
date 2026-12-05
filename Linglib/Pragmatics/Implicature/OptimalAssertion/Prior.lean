module

public import Linglib.Core.InformationTheory.KullbackLeibler.Cond
public import Linglib.Core.MeasureTheory.Measure.Dirac
public import Linglib.Pragmatics.Implicature.OptimalAssertion
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Optimal assertions and priors

A prior on the worlds is a measure `μ`, and of two propositions the more informative is the less
probable one, the one of greater surprisal. For a speaker in the state `s`, an assertion `φ` she
is certain of is a least probable alternative when `μ φ ≤ μ ψ` for every alternative `ψ` she is
certain of. Under a prior that gives every world positive probability, such an assertion is
optimal; an optimal assertion is one that is least probable under some such prior, over finitely
many worlds, and under every prior when the alternatives are closed under intersection.

The divergence of the speaker's beliefs `μ[|s]` from the literal reading `μ[|ψ]` of a proposition
is finite exactly when she is certain of it, and among the propositions she is certain of it
grows with their probability. So Quality is finiteness of the divergence and Quantity its size:
the alternatives of least divergence are the least probable ones the speaker is certain of.

## Main results

* `Implicature.IsOptimalAssertion.of_forall_measure_le`: under a prior that gives every world
  positive probability, a least probable alternative the speaker is certain of is optimal.
* `Implicature.isOptimalAssertion_iff_exists_measure`: over finitely many worlds, an assertion is
  optimal exactly when it is least probable under some such prior.
* `Implicature.isOptimalAssertion_iff_forall_measure`: with the alternatives closed under
  intersection, an alternative is optimal exactly when it is least probable under every prior.
* `Implicature.klDiv_cond_cond_ne_top_iff`, `Implicature.klDiv_cond_cond_le_iff`: the divergence
  from a literal reading is finite exactly for the propositions the speaker is certain of, and
  among them is ordered as their probabilities are.
* `Implicature.isOptimalAssertion_iff_forall_klDiv`: with the alternatives closed under
  intersection, an alternative is optimal exactly when it minimizes the divergence under every
  prior that gives every world positive probability.

## Implementation notes

A prior is a measure, with no normalization: the comparisons do not depend on the total mass. The
priors of the statements about divergence are finite and positive at every world, over finitely
many worlds.

## References

* [grice-1975]
* [spector-2007]
* [benz-vanrooij-2007]
-/

@[expose] public section

namespace Implicature

open MeasureTheory Set

variable {W : Type*} [MeasurableSpace W] {alts : Set (Set W)} {φ s : Set W}

/-- Under a finite prior that gives every world positive probability, an assertion the speaker is
certain of is optimal when it is at most as probable as every alternative she is certain of, as
are the admissible answers of highest expected utility of [benz-vanrooij-2007] when the utility
of an answer is its surprisal. -/
theorem IsOptimalAssertion.of_forall_measure_le [MeasurableSingletonClass W] {μ : Measure W}
    [IsFiniteMeasure μ] (hμ : ∀ w, μ {w} ≠ 0) (hs : s ⊆ φ)
    (h : ∀ ψ ∈ alts, s ⊆ ψ → μ φ ≤ μ ψ) : IsOptimalAssertion alts φ s :=
  ⟨hs, fun ψ hψ hsψ hlt ↦
    (measure_lt_measure_of_ssubset hμ (measure_ne_top μ ψ) hlt).not_ge (h ψ hψ hsψ)⟩

/-- Over finitely many worlds, asserting what the speaker is certain of is optimal exactly when it
is at most as probable as every alternative she is certain of under some prior that gives every
world positive probability. -/
theorem isOptimalAssertion_iff_exists_measure [Fintype W] [DiscreteMeasurableSpace W] (hs : s ⊆ φ) :
    IsOptimalAssertion alts φ s ↔ ∃ μ : Measure W, IsFiniteMeasure μ ∧ (∀ w, μ {w} ≠ 0) ∧
      ∀ ψ ∈ alts, s ⊆ ψ → μ φ ≤ μ ψ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hμ, h⟩ ↦ .of_forall_measure_le hμ hs h⟩
  refine ⟨(Measure.count + (Fintype.card W : NNReal) • Measure.count.restrict φᶜ : Measure W),
    inferInstance, fun w ↦ by simp, fun ψ hψ hsψ ↦ ?_⟩
  by_cases hφψ : φ ⊆ ψ
  · exact measure_mono hφψ
  · obtain ⟨w, hwψ, hwφ⟩ := not_subset.1 fun hψφ ↦ h.not_ssubset ψ hψ hsψ ⟨hψφ, hφψ⟩
    have hK : Measure.count φ ≤ (Fintype.card W : ENNReal) :=
      (measure_mono (subset_univ φ)).trans (by simp)
    have h1 : (1 : ENNReal) ≤ Measure.count (ψ ∩ φᶜ) :=
      (by simp : (1 : ENNReal) = Measure.count ({w} : Set W)).trans_le
        (measure_mono (singleton_subset_iff.2 ⟨hwψ, hwφ⟩))
    simp only [add_apply, smul_apply,
      Measure.restrict_apply MeasurableSet.of_discrete, inter_compl_self, measure_empty,
      ENNReal.smul_def, smul_eq_mul, ENNReal.coe_natCast, mul_zero, add_zero]
    calc Measure.count φ ≤ (Fintype.card W : ENNReal) * 1 := by simpa using hK
      _ ≤ (Fintype.card W : ENNReal) * Measure.count (ψ ∩ φᶜ) := by gcongr
      _ ≤ _ := le_add_self

/-- With the alternatives closed under intersection, asserting an alternative is optimal exactly
when it is at most as probable as every alternative the speaker is certain of, whatever the
prior. -/
theorem isOptimalAssertion_iff_forall_measure [MeasurableSingletonClass W] (hinf : InfClosed alts)
    (hφ : φ ∈ alts) (hs : s ⊆ φ) :
    IsOptimalAssertion alts φ s ↔ ∀ μ : Measure W, ∀ ψ ∈ alts, s ⊆ ψ → μ φ ≤ μ ψ :=
  (isOptimalAssertion_iff_isLeast hinf hφ).trans
    ⟨fun h _ _ hψ hsψ ↦ measure_mono (h.2 ⟨hψ, hsψ⟩), fun h ↦ ⟨⟨hφ, hs⟩, fun ψ hψ ↦
      subset_iff_forall_measure_le.2 fun μ ↦ h μ ψ hψ.1 hψ.2⟩⟩

/-! ### Divergence from the literal reading -/

section KullbackLeibler

open InformationTheory ProbabilityTheory

variable {μ : Measure W} {t t' : Set W}

private theorem ae_le_iff_subset (hμ : ∀ w, μ {w} ≠ 0) : s ≤ᵐ[μ] t ↔ s ⊆ t := by
  change (∀ᶠ w in ae μ, w ∈ s → w ∈ t) ↔ _
  rw [ae_eq_top.2 hμ, Filter.eventually_top]
  rfl

variable [DiscreteMeasurableSpace W] [IsFiniteMeasure μ]

/-- Under a prior that gives every world positive probability, the speaker's beliefs are at a
finite divergence from the literal reading of a proposition exactly when she is certain of it. -/
theorem klDiv_cond_cond_ne_top_iff (hμ : ∀ w, μ {w} ≠ 0) : klDiv μ[|s] μ[|t] ≠ ⊤ ↔ s ⊆ t := by
  rw [Ne, klDiv_cond_cond_eq_top_iff .of_discrete .of_discrete, not_not, ae_le_iff_subset hμ]

/-- Of two propositions a consistent speaker is certain of, her beliefs are closer to the literal
reading of the less probable one. -/
theorem klDiv_cond_cond_le_iff (hμ : ∀ w, μ {w} ≠ 0) (hne : s.Nonempty) (hst : s ⊆ t)
    (hst' : s ⊆ t') : klDiv μ[|s] μ[|t] ≤ klDiv μ[|s] μ[|t'] ↔ μ t ≤ μ t' := by
  obtain ⟨w, hw⟩ := hne
  have hs0 : μ s ≠ 0 := (measure_pos_of_superset (singleton_subset_iff.2 hw) (hμ w)).ne'
  have hspos : 0 < μ.real s := ENNReal.toReal_pos hs0 (measure_ne_top μ s)
  have hpos : ∀ {r : Set W}, s ⊆ r → 0 < μ.real r := fun h ↦ hspos.trans_le (measureReal_mono h)
  rw [klDiv_cond_cond .of_discrete .of_discrete hs0 ((ae_le_iff_subset hμ).2 hst),
    klDiv_cond_cond .of_discrete .of_discrete hs0 ((ae_le_iff_subset hμ).2 hst'),
    ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg ((one_le_div hspos).2 (measureReal_mono hst'))),
    Real.log_le_log_iff (div_pos (hpos hst) hspos) (div_pos (hpos hst') hspos),
    div_le_div_iff_of_pos_right hspos, measureReal_def, measureReal_def,
    ENNReal.toReal_le_toReal (measure_ne_top μ t) (measure_ne_top μ t')]

/-- For a consistent speaker certain of an assertion, its literal reading is at no greater a
divergence from her beliefs than that of any alternative exactly when it is at most as probable
as every alternative she is certain of. -/
theorem forall_klDiv_cond_cond_le_iff (hμ : ∀ w, μ {w} ≠ 0) (hne : s.Nonempty) (hs : s ⊆ φ) :
    (∀ ψ ∈ alts, klDiv μ[|s] μ[|φ] ≤ klDiv μ[|s] μ[|ψ]) ↔ ∀ ψ ∈ alts, s ⊆ ψ → μ φ ≤ μ ψ := by
  refine forall₂_congr fun ψ _ ↦ ?_
  by_cases hsψ : s ⊆ ψ
  · rw [klDiv_cond_cond_le_iff hμ hne hs hsψ, imp_iff_right hsψ]
  · simp [not_not.1 (mt (klDiv_cond_cond_ne_top_iff hμ).1 hsψ), hsψ]

omit [IsFiniteMeasure μ] in
/-- With the alternatives closed under intersection, asserting an alternative is optimal for a
consistent speaker exactly when, under every prior that gives every world positive probability,
her beliefs are at a finite divergence from its literal reading, and at no greater a divergence
than from the literal reading of any alternative. -/
theorem isOptimalAssertion_iff_forall_klDiv [Fintype W] (hinf : InfClosed alts) (hφ : φ ∈ alts)
    (hne : s.Nonempty) :
    IsOptimalAssertion alts φ s ↔ ∀ μ : Measure W, IsFiniteMeasure μ → (∀ w, μ {w} ≠ 0) →
      klDiv μ[|s] μ[|φ] ≠ ⊤ ∧ ∀ ψ ∈ alts, klDiv μ[|s] μ[|φ] ≤ klDiv μ[|s] μ[|ψ] := by
  refine ⟨fun h μ _ hμ ↦ ⟨(klDiv_cond_cond_ne_top_iff hμ).2 h.admissible,
    (forall_klDiv_cond_cond_le_iff hμ hne h.admissible).2
      ((isOptimalAssertion_iff_forall_measure hinf hφ h.admissible).1 h μ)⟩, fun h ↦ ?_⟩
  have hc : ∀ w : W, (Measure.count : Measure W) {w} ≠ 0 := fun w ↦ by simp
  obtain ⟨hfin, hle⟩ := h Measure.count inferInstance hc
  have hs := (klDiv_cond_cond_ne_top_iff hc).1 hfin
  exact .of_forall_measure_le hc hs ((forall_klDiv_cond_cond_le_iff hc hne hs).1 hle)

end KullbackLeibler

end Implicature
