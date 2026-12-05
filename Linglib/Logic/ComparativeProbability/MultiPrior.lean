module

public import Linglib.Logic.ComparativeProbability.Scott

/-!
# Representation by a set of probability measures

A relation `≿` on the subsets of a finite set is the unanimity order of a nonempty set `P` of
probability measures, `A ≿ B ↔ ∀ μ ∈ P, μ B ≤ μ A`, iff it satisfies generalized finite
cancellation, every set is at least as likely as `∅`, and `∅` is not at least as likely as the
whole set. Totality is not assumed. Without the last two conditions generalized cancellation
characterizes the unanimity orders of sets of weightings of the atoms, whose weights may be
negative. The set of measures can be taken finite, one measure for each comparison that fails.

## Main results

* `ComparativeProbability.GeneralizedCancellation.exists_weights_lt`: a comparison that fails is
  refuted by a weighting of the atoms that respects every comparison that holds.
* `ComparativeProbability.generalizedCancellation_iff_exists_weights`: generalized cancellation
  characterizes the unanimity orders of sets of weightings.
* `ComparativeProbability.GeneralizedCancellation.exists_finite_set_measure`: the representation
  by a finite set of probability measures.
* `ComparativeProbability.exists_set_measure_iff`: the relations with such a representation.

## Implementation notes

The separation step is Motzkin's transposition theorem for the integer matrix with a row
`1_X - 1_Y` for each comparison `X ≿ Y` that holds and one strict row `1_B - 1_A` for the comparison
`A ≿ B` that fails. A rational solution is the weighting. The alternative is a list of valid
comparisons, with repetitions, that is balanced against some number of copies of `(B, A)`, from
which generalized cancellation concludes `A ≿ B`.

Generalized cancellation is stated for families of any length, including none, so it contains
reflexivity, which [alon-lehrer-2014] assume as a separate axiom; [rios-insua-1992] requires at
least one premise and obtains reflexivity from `∅ ≿ ∅`.

## References

* [rios-insua-1992]
* [alon-lehrer-2014]
* [harrison-trainor-holliday-icard-2016]
-/

@[expose] public section

open MeasureTheory

namespace ComparativeProbability

variable {W : Type*} {r : Set W → Set W → Prop}

section Fintype

open scoped Classical Matrix

variable [Fintype W]

/-- The comparison a row stands for: `(B, A)` for the strict row, a valid comparison otherwise. -/
private def side (A B : Set W) (o : Option {p : Set W × Set W // r p.1 p.2}) : Set W × Set W :=
  o.elim (B, A) (↑)

/-- `coeffs A B` has a row `1_X - 1_Y` for each comparison `X ≿ Y` and a row `1_B - 1_A`. -/
private noncomputable def coeffs (A B : Set W) :
    Matrix (Option {p : Set W × Set W // r p.1 p.2}) W ℤ :=
  Matrix.of fun o j ↦ (side A B o).1.indicator 1 j - (side A B o).2.indicator 1 j

omit [Fintype W] in
private theorem cast_indicator_one (X : Set W) (j : W) :
    ((X.indicator (1 : W → ℕ) j : ℕ) : ℤ) = X.indicator (1 : W → ℤ) j := by
  by_cases h : j ∈ X <;> simp [h]

/-- Under generalized cancellation a comparison that fails is refuted by a weighting of the atoms
that respects every comparison that holds. -/
theorem GeneralizedCancellation.exists_weights_lt (h : GeneralizedCancellation r) {A B : Set W}
    (hAB : ¬r A B) :
    ∃ x : W → ℚ, (∀ X Y, r X Y → ∑ j, Y.indicator x j ≤ ∑ j, X.indicator x j) ∧
      ∑ j, A.indicator x j < ∑ j, B.indicator x j := by
  rcases Matrix.motzkin_int (coeffs (r := r) A B) {none} with ⟨x, hx, hxS⟩ | ⟨m, hm, o, rfl, hmo⟩
  · have hrow (o) : ((coeffs (r := r) A B).map (↑) *ᵥ x) o =
        ∑ j, (side A B o).1.indicator x j - ∑ j, (side A B o).2.indicator x j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, coeffs, Matrix.of_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : j ∈ (side A B o).1 <;> by_cases h2 : j ∈ (side A B o).2 <;> simp [h1, h2]
    refine ⟨x, fun X Y hXY ↦ ?_, ?_⟩
    · have := hx (some ⟨(X, Y), hXY⟩)
      rw [hrow] at this
      simpa [side] using this
    · have := hxS none rfl
      rw [hrow] at this
      simpa [side] using this
  · refine absurd (h.of_fintype (ι := Σ p : {p : Set W × Set W // r p.1 p.2}, Fin (m (some p)))
      (m none - 1) (fun i ↦ i.1.1.1) (fun i ↦ i.1.1.2) B A (funext fun j ↦ ?_) fun i ↦ i.1.2) hAB
    have hj := congrFun hm j
    simp only [Matrix.vecMul, dotProduct, coeffs, Matrix.of_apply, Fintype.sum_option, side,
      Option.elim_none, Option.elim_some, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib] at hj
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Fintype.sum_sigma,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel hmo, smul_eq_mul]
    apply Nat.cast_injective (R := ℤ)
    push_cast [cast_indicator_one]
    linarith

/-- Generalized cancellation characterizes the unanimity orders of sets of weightings of the
atoms. -/
theorem generalizedCancellation_iff_exists_weights : GeneralizedCancellation r ↔
    ∃ P : Set (W → ℚ), ∀ A B, r A B ↔ ∀ x ∈ P, ∑ j, B.indicator x j ≤ ∑ j, A.indicator x j := by
  refine ⟨fun h ↦ ⟨{x | ∀ X Y, r X Y → ∑ j, Y.indicator x j ≤ ∑ j, X.indicator x j},
    fun A B ↦ ⟨fun hAB x hx ↦ hx A B hAB, fun hP ↦ ?_⟩⟩, fun ⟨P, hP⟩ n k a b X Y hbal hprem ↦ ?_⟩
  · by_contra hAB
    obtain ⟨x, hx, hlt⟩ := h.exists_weights_lt hAB
    exact (hP x hx).not_gt hlt
  · refine (hP Y X).2 fun x hx ↦ ?_
    have : Std.Total fun A B : Set W ↦ ∑ j, B.indicator x j ≤ ∑ j, A.indicator x j :=
      ⟨fun _ _ ↦ le_total _ _⟩
    exact (cancellation_sum_indicator x).generalizedCancellation n k a b X Y hbal
      fun i ↦ (hP _ _).1 (hprem i) x hx

variable [MeasurableSpace W] [DiscreteMeasurableSpace W]

/-- Under generalized cancellation and positivity a comparison that fails is refuted by a
probability measure that respects every comparison that holds. -/
theorem GeneralizedCancellation.exists_measure_lt (h : GeneralizedCancellation r)
    (hpos : ∀ A, r A ∅) {A B : Set W} (hAB : ¬r A B) :
    ∃ μ : Measure W, IsProbabilityMeasure μ ∧ (∀ X Y, r X Y → μ Y ≤ μ X) ∧ μ A < μ B := by
  obtain ⟨x, hx, hlt⟩ := h.exists_weights_lt hAB
  have hnn (j : W) : 0 ≤ x j := by simpa using hx {j} ∅ (hpos _)
  have hσ : 0 < ∑ j, x j :=
    ((Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun j _ ↦ hnn j) j).trans_lt hlt).trans_le
      (Finset.sum_le_sum fun j _ ↦ Set.indicator_le_self' (fun j _ ↦ hnn j) j)
  obtain ⟨μ, hμ, hm⟩ := exists_measure_real_eq_sum_indicator_div hnn hσ
  have hσR : (0 : ℝ) < ((∑ j, x j : ℚ) : ℝ) := by exact_mod_cast hσ
  refine ⟨μ, hμ, fun X Y hXY ↦ ?_, ?_⟩
  · change (μ ⁻¹'o (· ≥ ·)) X Y
    rw [μ.preimage_ge_iff_real, hm, hm, div_le_div_iff_of_pos_right hσR, Rat.cast_le]
    exact hx X Y hXY
  · refine lt_of_not_ge fun hle ↦ ?_
    change (μ ⁻¹'o (· ≥ ·)) A B at hle
    rw [μ.preimage_ge_iff_real, hm, hm, div_le_div_iff_of_pos_right hσR, Rat.cast_le] at hle
    exact hle.not_gt hlt

/-- Under generalized cancellation, positivity and non-triviality a relation on the subsets of a
finite set is the unanimity order of a nonempty finite set of probability measures, one refuting
each comparison that fails. This is Proposition 4 of [rios-insua-1992] (p. 89). -/
theorem GeneralizedCancellation.exists_finite_set_measure (h : GeneralizedCancellation r)
    (hpos : ∀ A, r A ∅) (hnt : ¬r ∅ Set.univ) :
    ∃ P : Set (Measure W), P.Finite ∧ P.Nonempty ∧ (∀ μ ∈ P, IsProbabilityMeasure μ) ∧
      ∀ A B, r A B ↔ ∀ μ ∈ P, μ B ≤ μ A := by
  choose f hf using fun p : {p : Set W × Set W // ¬r p.1 p.2} ↦ h.exists_measure_lt hpos p.2
  refine ⟨Set.range f, Set.finite_range f, ⟨_, Set.mem_range_self ⟨(∅, Set.univ), hnt⟩⟩, ?_,
    fun A B ↦ ⟨?_, fun hP ↦ ?_⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact (hf p).1
  · rintro hAB _ ⟨p, rfl⟩
    exact (hf p).2.1 A B hAB
  · by_contra hAB
    exact (hP _ (Set.mem_range_self ⟨(A, B), hAB⟩)).not_gt (hf ⟨(A, B), hAB⟩).2.2

/-- A relation on the subsets of a finite set is the unanimity order of a nonempty set of
probability measures iff it satisfies generalized cancellation, every set is at least as likely
as `∅`, and `∅` is not at least as likely as the whole set. This is Theorem 1 of
[alon-lehrer-2014] (p. 481). -/
theorem exists_set_measure_iff :
    (∃ P : Set (Measure W), P.Nonempty ∧ (∀ μ ∈ P, IsProbabilityMeasure μ) ∧
        ∀ A B, r A B ↔ ∀ μ ∈ P, μ B ≤ μ A) ↔
      GeneralizedCancellation r ∧ (∀ A, r A ∅) ∧ ¬r ∅ Set.univ := by
  constructor
  · rintro ⟨P, ⟨ν, hν⟩, hprob, hP⟩
    refine ⟨fun n k a b X Y hbal hprem ↦ (hP Y X).2 fun μ hμ ↦ ?_,
      fun A ↦ (hP A ∅).2 fun μ _ ↦ by simp, fun h0 ↦ ?_⟩
    · have := hprob μ hμ
      have : Std.Total (μ ⁻¹'o (· ≥ ·)) := ⟨fun A B ↦ le_total (μ B) (μ A)⟩
      exact μ.cancellation.generalizedCancellation n k a b X Y hbal
        fun i ↦ (hP _ _).1 (hprem i) μ hμ
    · have := hprob ν hν
      simpa using (hP ∅ Set.univ).1 h0 ν hν
  · rintro ⟨h, hpos, hnt⟩
    obtain ⟨P, -, hP⟩ := h.exists_finite_set_measure hpos hnt
    exact ⟨P, hP⟩

end Fintype

end ComparativeProbability
