module

public import Linglib.Core.Basic.Sign
public import Linglib.Core.LinearAlgebra.Matrix.Motzkin
public import Linglib.Core.MeasureTheory.Measure.Dirac
public import Linglib.Logic.ComparativeProbability.Cancellation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Sign.Basic

/-!
# Scott's theorem

This file proves Scott's theorem: a relation on the subsets of a finite `W` is induced by a
probability measure iff `W` is strictly more likely than `∅`, every set is at least as likely as
`∅`, any two sets compare, and cancellation holds. Without the first two conditions, totality and
cancellation characterize the orders of weightings of the atoms whose weights may be negative.

The proof restricts cancellation to comparisons of disjoint sets, written as sign vectors: a
comparison `A ≿ B` is a vector `v : W → SignType` with positive support `A` and negative support
`B`, and the sign-vector form of cancellation says that when valid comparisons sum to zero as
integer vectors, each holds reversed.

## Main declarations

* `comparisonSum`: the sum of a multiset of comparisons as integer vectors; a comparison's two
  sides are the supports `posSupport` and `negSupport` of `Core/Basic/Sign.lean`.
* `SignCancellation`: cancellation in sign-vector form, the form the proofs use.
* `Cancellation.signCancellation`: cancellation gives its sign-vector form.
* `SignCancellation.exists_weights`: the transposition direction, a weighting of the atoms.
* `SignCancellation.representable`: the weighting normalized to a probability measure.
* `exists_weights_iff`: totality and cancellation characterize the orders of weightings.
* `representable_iff`: Scott's theorem.
* `representable_iff_cancellation`: Scott's theorem for a qualitative probability.

## Implementation notes

The hard direction is Motzkin's transposition theorem for an integer matrix
(`Matrix.motzkin_int`). The matrix has a row for each valid comparison, strict where the
comparison does not hold reversed. A rational solution weights the atoms, and its normalization
weights the Dirac measures of a representing measure. The alternative is a list of valid
comparisons, with repetitions, that sums to zero and contains a strict one, which is a multiset
violating `SignCancellation`.

## References

* [scott-1964]
* [kraft-pratt-seidenberg-1959]
-/

@[expose] public section

namespace ComparativeProbability

variable {W : Type*}

/-! ### Sign vectors as comparisons -/

private theorem signCast_eq_ite (s : SignType) :
    (s : ℤ) = (if s = 1 then 1 else 0) - (if s = -1 then 1 else 0) := by
  cases s <;> rfl

/-- `comparisonSum M` sums a multiset of sign vectors as an integer vector. -/
def comparisonSum (M : Multiset (W → SignType)) (i : W) : ℤ := (M.map fun v ↦ (v i : ℤ)).sum

@[simp] theorem comparisonSum_zero (i : W) : comparisonSum (0 : Multiset (W → SignType)) i = 0 :=
  rfl

@[simp] theorem comparisonSum_cons (v : W → SignType) (M : Multiset (W → SignType)) (i : W) :
    comparisonSum (v ::ₘ M) i = v i + comparisonSum M i := by
  simp [comparisonSum]

@[simp] theorem comparisonSum_add (M N : Multiset (W → SignType)) (i : W) :
    comparisonSum (M + N) i = comparisonSum M i + comparisonSum N i := by
  simp [comparisonSum]

theorem comparisonSum_coe (L : List (W → SignType)) (i : W) :
    comparisonSum (L : Multiset (W → SignType)) i = (L.map fun v ↦ (v i : ℤ)).sum := by
  simp [comparisonSum]

/-! ### Scott's condition -/

/-- Cancellation in **sign-vector form** says that when a multiset of valid comparisons of
    disjoint sets sums to zero as integer vectors, every comparison in it also holds reversed. -/
def SignCancellation (ge : Set W → Set W → Prop) : Prop :=
  ∀ M : Multiset (W → SignType), (∀ v ∈ M, ge (posSupport v) (negSupport v)) →
    comparisonSum M = 0 → ∀ v ∈ M, ge (negSupport v) (posSupport v)

section Bridge

private theorem comparisonSum_coe_eq (L : List (W → SignType)) (s : W) :
    comparisonSum (L : Multiset (W → SignType)) s =
      ((L.map fun w ↦ (posSupport w).indicator (1 : W → ℕ) s).sum : ℤ) -
        (L.map fun w ↦ (negSupport w).indicator (1 : W → ℕ) s).sum := by
  classical
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [← Multiset.cons_coe, comparisonSum_cons, ih, List.map_cons, List.sum_cons,
      Set.indicator_apply, mem_posSupport, mem_negSupport, Pi.one_apply, signCast_eq_ite (w s)]
    push_cast
    split_ifs <;> ring

/-- Cancellation gives its sign-vector form, listing the comparisons of a multiset with the
    chosen one first. -/
theorem Cancellation.signCancellation {r : Set W → Set W → Prop} (h : Cancellation r) :
    SignCancellation r := by
  classical
  intro M hge hsum v hv
  have hM : M = ((v :: (M.erase v).toList : List (W → SignType)) : Multiset (W → SignType)) := by
    rw [← Multiset.cons_coe, Multiset.coe_toList, Multiset.cons_erase hv]
  set L := (M.erase v).toList
  refine h L.length (Fin.cons (posSupport v) fun i ↦ posSupport L[i.1])
    (Fin.cons (negSupport v) fun i ↦ negSupport L[i.1]) (funext fun s ↦ ?_) fun i ↦ ?_
  · have := congrFun hsum s
    rw [hM, comparisonSum_coe_eq, Pi.zero_apply] at this
    simp only [List.map_cons, List.sum_cons] at this
    have hp : ∑ i : Fin L.length, (posSupport L[i.1]).indicator (1 : W → ℕ) s =
        (L.map fun w ↦ (posSupport w).indicator 1 s).sum :=
      Fin.sum_univ_fun_getElem L fun w ↦ (posSupport w).indicator 1 s
    have hn : ∑ i : Fin L.length, (negSupport L[i.1]).indicator (1 : W → ℕ) s =
        (L.map fun w ↦ (negSupport w).indicator 1 s).sum :=
      Fin.sum_univ_fun_getElem L fun w ↦ (negSupport w).indicator 1 s
    simp only [Finset.sum_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hp, hn]
    omega
  · simpa using hge _ (Multiset.mem_of_mem_erase (Multiset.mem_toList.mp (List.getElem_mem _)))

end Bridge

/-! ### The transposition direction -/

section Motzkin

open scoped Classical Matrix
open MeasureTheory

variable [Fintype W] (r : Set W → Set W → Prop)

/-- `coeffs r` has a row for each comparison `v`, `v` itself if it holds in `r` and `0`
otherwise. -/
private noncomputable def coeffs : Matrix (W → SignType) W ℤ :=
  Matrix.of fun v j ↦ if r (posSupport v) (negSupport v) then (v j : ℤ) else 0

/-- The comparisons that hold in `r` and do not hold reversed. -/
private def strict : Set (W → SignType) :=
  {v | r (posSupport v) (negSupport v) ∧ ¬r (negSupport v) (posSupport v)}

/-- `ofSets A B` is the sign vector `+1` on `A` and `-1` on `B`. -/
private noncomputable def ofSets (A B : Set W) (i : W) : SignType :=
  if i ∈ A then 1 else if i ∈ B then -1 else 0

omit [Fintype W] in
private theorem posSupport_ofSets (A B : Set W) : posSupport (ofSets A B) = A := by
  ext i
  simp only [mem_posSupport, ofSets]
  split_ifs <;> simp_all

omit [Fintype W] in
private theorem negSupport_ofSets {A B : Set W} (h : Disjoint A B) :
    negSupport (ofSets A B) = B := by
  ext i
  simp only [mem_negSupport, ofSets]
  split_ifs <;> simp_all [Set.disjoint_left.mp h]

private theorem sum_ofSets_mul {A B : Set W} (h : Disjoint A B) (x : W → ℚ) :
    ∑ j, (ofSets A B j : ℚ) * x j = ∑ j, A.indicator x j - ∑ j, B.indicator x j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B
  · exact absurd hB (Set.disjoint_left.mp h hA)
  all_goals simp [ofSets, hA, hB]

private theorem rel_iff_of_feasible [Std.Total r] [IsQualitativeAdditive r] {x : W → ℚ}
    (hx : 0 ≤ (coeffs r).map (↑) *ᵥ x)
    (hxS : ∀ v ∈ strict r, 0 < ((coeffs r).map (↑) *ᵥ x) v) (A B : Set W) :
    r A B ↔ ∑ j, B.indicator x j ≤ ∑ j, A.indicator x j := by
  have hsets (C D : Set W) (hd : Disjoint C D) (hg : r C D) :
      ∑ j, D.indicator x j ≤ ∑ j, C.indicator x j ∧
        (¬r D C → ∑ j, D.indicator x j < ∑ j, C.indicator x j) := by
    have hv : r (posSupport (ofSets C D)) (negSupport (ofSets C D)) := by
      rwa [posSupport_ofSets, negSupport_ofSets hd]
    have hrow : ((coeffs r).map (↑) *ᵥ x) (ofSets C D) = ∑ j, (ofSets C D j : ℚ) * x j := by
      simp [coeffs, Matrix.mulVec, dotProduct, hv]
    rw [← sub_nonneg, ← sub_pos, ← sum_ofSets_mul hd, ← hrow]
    exact ⟨hx _, fun hn ↦ hxS _ ⟨hv, by rwa [posSupport_ofSets, negSupport_ofSets hd]⟩⟩
  have hdisj (C D : Set W) (hd : Disjoint C D) :
      r C D ↔ ∑ j, D.indicator x j ≤ ∑ j, C.indicator x j :=
    ⟨fun h ↦ (hsets C D hd h).1, fun h ↦ by
      by_contra hCD
      exact ((hsets D C hd.symm ((total_of r C D).resolve_left hCD)).2 hCD).not_ge h⟩
  have hsplit (C D : Set W) :
      ∑ j, C.indicator x j = ∑ j, (C \ D).indicator x j + ∑ j, (C ∩ D).indicator x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hC : j ∈ C <;> by_cases hD : j ∈ D <;> simp [hC, hD]
  rw [qadd (r := r) A B, hdisj _ _ disjoint_sdiff_sdiff, hsplit A B, hsplit B A,
    Set.inter_comm B A, add_le_add_iff_right]

private theorem not_signCancellation_of_certificate {m : (W → SignType) → ℕ}
    (hm : (fun v ↦ (m v : ℤ)) ᵥ* coeffs r = 0) {v : W → SignType} (hv : v ∈ strict r)
    (hmv : 0 < m v) : ¬SignCancellation r := by
  intro hcancel
  -- the multiset with `m u` copies of each valid comparison `u`
  set M : Multiset (W → SignType) := (Finset.univ.filter fun u ↦
    r (posSupport u) (negSupport u)).val.bind fun u ↦ Multiset.replicate (m u) u with hM
  have hmem (u : W → SignType) : u ∈ M ↔ r (posSupport u) (negSupport u) ∧ 0 < m u := by
    simp [M, Multiset.mem_bind, Multiset.mem_replicate, Nat.pos_iff_ne_zero]
  refine hv.2 (hcancel M (fun u hu ↦ ((hmem u).1 hu).1) (funext fun i ↦ ?_) v
    ((hmem v).2 ⟨hv.1, hmv⟩))
  have h := congrFun hm i
  simp only [Matrix.vecMul, dotProduct, coeffs, Matrix.of_apply, Pi.zero_apply, mul_ite,
    mul_zero] at h
  rw [Pi.zero_apply, ← h, ← Finset.sum_filter]
  simp [M, comparisonSum, Multiset.map_bind, Multiset.sum_bind, Multiset.map_replicate,
    Multiset.sum_replicate]
  rfl

/-- A total, qualitatively additive relation on the subsets of a finite set that satisfies
sign-vector cancellation is the order of a weighting of the atoms, whose weights may be
negative. -/
theorem SignCancellation.exists_weights {r : Set W → Set W → Prop} [Std.Total r]
    [IsQualitativeAdditive r] (h : SignCancellation r) :
    ∃ x : W → ℚ, ∀ A B, r A B ↔ ∑ j, B.indicator x j ≤ ∑ j, A.indicator x j := by
  rcases Matrix.motzkin_int (coeffs r) (strict r) with ⟨x, hx, hxS⟩ | ⟨m, hm, v, hv, hmv⟩
  · exact ⟨x, rel_iff_of_feasible r hx hxS⟩
  · exact absurd h (not_signCancellation_of_certificate r hm hv hmv)

/-- **Scott's theorem**, hard direction. A qualitative probability on a finite carrier
satisfying sign-vector cancellation is represented by a probability measure, the normalization
of its weighting of the atoms. -/
theorem SignCancellation.representable [MeasurableSpace W] [DiscreteMeasurableSpace W]
    {r : Set W → Set W → Prop} [IsQualitativeProbability r] (h : SignCancellation r) :
    Representable r := by
  obtain ⟨x, hx⟩ := h.exists_weights
  have hnn (j : W) : 0 ≤ x j := by simpa using (hx {j} ∅).1 (rel_empty _)
  have hσ : 0 < ∑ j, x j := by simpa using (hx ∅ Set.univ).not.1 not_rel_empty_univ
  have hσR : (0 : ℝ) < ∑ j, (x j : ℝ) := by exact_mod_cast hσ
  have hw (j : W) : 0 ≤ (x j : ℝ) / ∑ j, (x j : ℝ) :=
    div_nonneg (by exact_mod_cast hnn j) hσR.le
  have hw1 : ∑ j, (x j : ℝ) / ∑ j, (x j : ℝ) = 1 := by rw [← Finset.sum_div, div_self hσR.ne']
  set μ : Measure W :=
    ∑ j, ENNReal.ofReal ((x j : ℝ) / ∑ j, (x j : ℝ)) • Measure.dirac j with hμ
  have : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_finsetSum_ofReal_smul_dirac hw hw1
  have hm (A : Set W) :
      μ.real A = ((∑ j, A.indicator x j : ℚ) : ℝ) / ((∑ j, x j : ℚ) : ℝ) := by
    rw [hμ, Measure.finsetSum_ofReal_smul_dirac_real_apply hw]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ A <;> simp [hj]
  refine ⟨μ, this, funext₂ fun A B ↦ propext ?_⟩
  rw [μ.preimage_ge_iff_real, hm, hm, div_le_div_iff_of_pos_right (by exact_mod_cast hσ),
    Rat.cast_le, hx]

end Motzkin

/-! ### Scott's theorem -/

/-- The order of a weighting of the atoms satisfies cancellation. -/
theorem cancellation_sum_indicator [Fintype W] (x : W → ℚ) :
    Cancellation fun A B : Set W ↦ ∑ j, B.indicator x j ≤ ∑ j, A.indicator x j := by
  intro n a b hbal hprem
  have key (c : Fin (n + 1) → Set W) : ∑ i, ∑ j, (c i).indicator x j =
      ∑ j, ((∑ i, (c i).indicator (1 : W → ℕ)) j : ℚ) * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_apply, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : j ∈ c i <;> simp [h]
  have hsum : ∑ i, ∑ j, (a i).indicator x j = ∑ i, ∑ j, (b i).indicator x j := by
    rw [key a, key b, hbal]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hprem i
  linarith

/-- A relation on the subsets of a finite set is the order of a weighting of the atoms, whose
weights may be negative, iff any two sets compare and cancellation holds. -/
theorem exists_weights_iff [Fintype W] {r : Set W → Set W → Prop} :
    (∃ x : W → ℚ, ∀ A B, r A B ↔ ∑ j, B.indicator x j ≤ ∑ j, A.indicator x j) ↔
      Std.Total r ∧ Cancellation r := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨_, h⟩ ↦ ?_⟩
  · obtain rfl : r = fun A B ↦ _ := funext₂ fun A B ↦ propext (hx A B)
    exact ⟨⟨fun A B ↦ le_total _ _⟩, cancellation_sum_indicator x⟩
  · have := h.isQualitativeAdditive
    exact h.signCancellation.exists_weights

/-- **Scott's theorem** for a qualitative probability. -/
theorem representable_iff_cancellation [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (r : Set W → Set W → Prop) [IsQualitativeProbability r] :
    Representable r ↔ Cancellation r :=
  ⟨Representable.cancellation, fun h ↦ h.signCancellation.representable⟩

/-- **Scott's theorem**. A relation on the subsets of a finite set is induced by a probability
    measure iff the whole space is strictly more likely than `∅`, every set is at least as likely
    as `∅`, any two sets compare, and cancellation holds ([scott-1964] Theorem 4.1). -/
theorem representable_iff [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    {r : Set W → Set W → Prop} :
    Representable r ↔ IsNontrivial r ∧ (∀ A, r A ∅) ∧ Std.Total r ∧ Cancellation r := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hnn, _, h⟩ ↦ ?_⟩
  · have hc := h.cancellation
    obtain ⟨μ, _, rfl⟩ := h
    exact ⟨inferInstance, rel_empty, inferInstance, hc⟩
  · have := h.isQualitativeProbability hnn
    exact h.signCancellation.representable

end ComparativeProbability
