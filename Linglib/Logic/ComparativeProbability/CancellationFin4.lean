module

public import Linglib.Logic.ComparativeProbability.Scott
public import Linglib.Logic.ComparativeProbability.SignVectors

/-! # Cancellation on at most four atoms

This file proves that every qualitative probability on at most four atoms satisfies Scott
cancellation, hence is representable by a probability measure. Kraft, Pratt and Seidenberg
combine two comparisons into one with their common part cancelled, and remark, without proof,
that five atoms are the fewest on which the extension to three comparisons can fail. Here every
family of comparisons on at most four atoms combines.

## Main results

* `ComparativeProbability.no_null_signCancellation`: cancellation on at most four atoms, none
  null.
* `ComparativeProbability.signCancellation_of_le_four`: cancellation on at most four atoms.

## Implementation notes

Comparisons are sign vectors under the pointwise order, in which the valid comparisons form an
upper set. Two comparisons with no shared nonzero coordinate *merge* into the sign of their sum,
again a valid comparison. With no null atom, a valid family whose sum is a single sign vector `t`
proves that comparison by merging recursively. When no pair merges and no member lies below `t`,
`exists_le_neg_of_comparisonSum_eq_zero` yields either two members `v < -w`, which force a null
atom, or a member that merges with the reversed target and is peeled off. A null atom drops out
by `signCancellation_of_null_atom`, so one induction covers every size up to four.

## References

* [kraft-pratt-seidenberg-1959]
-/

@[expose] public section

namespace ComparativeProbability

/-! ### Merging comparisons

Two sign vectors are *mergeable* when no coordinate carries the same nonzero
sign in both; their merge is the sign of their sum, which is then their sum. -/

/-- The merge of two sign vectors is the sign of their pointwise sum. -/
private def merge {n : ℕ} (v w : Fin n → SignType) (i : Fin n) : SignType :=
  SignType.sign ((v i : ℤ) + w i)

private lemma merge_apply_aux (a b : SignType) (h : a = b → a = 0) :
    (SignType.sign ((a : ℤ) + b) : ℤ) = a + b := by decide +revert

private lemma sign_add_eq_one_iff (a b : SignType) (h : a = b → a = 0) :
    SignType.sign ((a : ℤ) + b) = 1 ↔ (a = 1 ∨ b = 1) ∧ ¬(a = -1 ∨ b = -1) := by decide +revert

private lemma sign_add_eq_neg_one_iff (a b : SignType) (h : a = b → a = 0) :
    SignType.sign ((a : ℤ) + b) = -1 ↔ (a = -1 ∨ b = -1) ∧ ¬(a = 1 ∨ b = 1) := by decide +revert

private lemma or_of_lt_neg (a b : SignType) (h : a < -b) :
    (a = -1 ∧ ¬b = 1) ∨ (b = -1 ∧ ¬a = 1) := by decide +revert

private lemma coe_merge {n : ℕ} {v w : Fin n → SignType} (h : Mergeable v w) (i : Fin n) :
    (merge v w i : ℤ) = v i + w i :=
  merge_apply_aux _ _ (mergeable_iff.mp h i)

private lemma posSupport_merge {n : ℕ} {v w : Fin n → SignType} (h : Mergeable v w) :
    posSupport (merge v w) = (posSupport v ∪ posSupport w) \ (negSupport v ∪ negSupport w) := by
  ext i
  simp only [mem_posSupport, merge, Set.mem_sdiff, Set.mem_union, mem_negSupport]
  exact sign_add_eq_one_iff _ _ (mergeable_iff.mp h i)

private lemma negSupport_merge {n : ℕ} {v w : Fin n → SignType} (h : Mergeable v w) :
    negSupport (merge v w) = (negSupport v ∪ negSupport w) \ (posSupport v ∪ posSupport w) := by
  ext i
  simp only [mem_negSupport, merge, Set.mem_sdiff, Set.mem_union, mem_posSupport]
  exact sign_add_eq_neg_one_iff _ _ (mergeable_iff.mp h i)

variable {n : ℕ} {r : Set (Fin n) → Set (Fin n) → Prop}

private lemma merge_valid [IsQualitativeProbability r] {v w : Fin n → SignType}
    (hv : r (posSupport v) (negSupport v)) (hw : r (posSupport w) (negSupport w))
    (h : Mergeable v w) : r (posSupport (merge v w)) (negSupport (merge v w)) := by
  have hmerge := rel_sup_sup hv hw h.1 h.2
  rw [qadd (r := r)] at hmerge
  rwa [posSupport_merge h, negSupport_merge h]

/-- The valid comparisons form an upper set of sign vectors. -/
private lemma valid_mono [IsQualitativeProbability r] {v w : Fin n → SignType} (h : v ≤ w)
    (hv : r (posSupport v) (negSupport v)) : r (posSupport w) (negSupport w) :=
  trans_of r (mono _ _ (posSupport_mono h)) (trans_of r hv (mono _ _ (negSupport_anti h)))

private lemma null_from_pair [IsQualitativeProbability r] {v w : Fin n → SignType}
    (hv : r (posSupport v) (negSupport v)) (hw : r (posSupport w) (negSupport w))
    (h : v < -w) : ∃ i, r ∅ {i} := by
  obtain ⟨hAD, hCB⟩ := le_neg_iff_posSupport_subset_negSupport.1 h.le
  obtain ⟨i₀, hlt⟩ := (Pi.lt_def.1 h).2
  -- `pos w ≿ pos v` and `pos w ≿ neg v`
  have hCA : r (posSupport w) (posSupport v) := trans_of r hw (mono _ _ hAD)
  have hCB_ge : r (posSupport w) (negSupport v) := trans_of r hCA hv
  have hBC : r ∅ (negSupport v \ posSupport w) := by
    have hax := (qadd (r := r) _ _).mp hCB_ge
    rwa [Set.sdiff_eq_empty.mpr hCB] at hax
  have hAC : r (posSupport v) (posSupport w) := trans_of r hv (mono _ _ hCB)
  have hDA : r ∅ (negSupport w \ posSupport v) := by
    have hax := (qadd (r := r) _ _).mp (trans_of r hAC hw)
    rwa [Set.sdiff_eq_empty.mpr hAD] at hax
  rcases or_of_lt_neg _ _ hlt with hm | hm
  · exact ⟨i₀, trans_of r hBC (mono _ _ (Set.singleton_subset_iff.mpr hm))⟩
  · exact ⟨i₀, trans_of r hDA (mono _ _ (Set.singleton_subset_iff.mpr hm))⟩

/-! ### The stuck case of the merge recursion -/

private lemma comparisonSum_filter_ne_zero {n : ℕ} (M : Multiset (Fin n → SignType)) (i : Fin n) :
    comparisonSum (M.filter (· ≠ 0)) i = comparisonSum M i := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons v M ih =>
    by_cases hv : v = 0
    · rw [Multiset.filter_cons_of_neg _ (by simpa using hv), comparisonSum_cons, ih, hv]; simp
    · rw [Multiset.filter_cons_of_pos _ (by simpa using hv), comparisonSum_cons,
        comparisonSum_cons, ih]

private lemma exists_lt_neg_or_mergeable (hn : n ≤ 4) (M : Multiset (Fin n → SignType))
    {t : Fin n → SignType} (hsum : ∀ i, comparisonSum M i = t i) (hne : ¬0 ≤ t)
    (hnotdom : ∀ v ∈ M, ¬v ≤ t)
    (hnogm : ¬ ∃ v w rest, M = v ::ₘ w ::ₘ rest ∧ Mergeable v w) :
    (∃ v ∈ M, ∃ w ∈ M, v < -w) ∨ ∃ v ∈ M, Mergeable (-t) v := by
  classical
  -- a negative member lies strictly below its own reversal
  by_cases hneg : ∃ v ∈ M, v < 0
  · obtain ⟨v, hvM, hv⟩ := hneg
    exact .inl ⟨v, hvM, v, hvM, hv.trans_le fun i ↦
      SignType.neg_le_neg_iff.1 (by simpa using hv.le i)⟩
  by_cases hrd : ∃ v ∈ M, Mergeable (-t) v
  · exact .inr hrd
  -- the family `-t ::ₘ M'` sums to zero
  set M' := M.filter (· ≠ 0) with hM'
  have hmem : ∀ x ∈ -t ::ₘ M', x = -t ∨ x ∈ M' := fun x hx ↦ Multiset.mem_cons.1 hx
  have hbal : comparisonSum (-t ::ₘ M') = 0 := funext fun i ↦ by
    rw [comparisonSum_cons, hM', comparisonSum_filter_ne_zero, hsum, Pi.neg_apply,
      SignType.coe_neg, neg_add_cancel, Pi.zero_apply]
  have hpos : ∀ x ∈ -t ::ₘ M', ¬x ≤ 0 := by
    intro x hx hx0
    rcases hmem x hx with rfl | hx
    · exact hne fun i ↦ SignType.neg_le_neg_iff.1 (by simpa using hx0 i)
    · exact hneg ⟨x, Multiset.mem_of_mem_filter hx,
        hx0.lt_of_ne (by simpa using Multiset.of_mem_filter hx)⟩
  have hmerge : ∀ x ∈ -t ::ₘ M', ∀ y ∈ -t ::ₘ M', x ≠ y → ¬Mergeable x y := by
    intro x hx y hy hxy hm
    rcases hmem x hx with rfl | hx <;> rcases hmem y hy with rfl | hy
    · exact hxy rfl
    · exact hrd ⟨y, Multiset.mem_of_mem_filter hy, hm⟩
    · exact hrd ⟨x, Multiset.mem_of_mem_filter hx, hm.symm⟩
    · have hxM := Multiset.mem_of_mem_filter hx
      have hyx : y ∈ M.erase x :=
        (Multiset.mem_erase_of_ne hxy.symm).2 (Multiset.mem_of_mem_filter hy)
      exact hnogm ⟨x, y, (M.erase x).erase y,
        by rw [Multiset.cons_erase hyx, Multiset.cons_erase hxM], hm⟩
  obtain ⟨x, hxS, y, hyS, hxy, hle⟩ :=
    exists_le_neg_of_comparisonSum_eq_zero (by simpa using hn) hbal hpos hmerge
      Multiset.cons_ne_zero
  -- no member of `M` lies below `t`, so the pair comes from `M`
  rcases hmem x hxS with rfl | hx <;> rcases hmem y hyS with rfl | hy
  · exact (hxy rfl).elim
  · exact (hnotdom y (Multiset.mem_of_mem_filter hy) fun i ↦
      SignType.neg_le_neg_iff.1 (hle i)).elim
  · exact (hnotdom x (Multiset.mem_of_mem_filter hx) (by simpa using hle)).elim
  · refine .inl ⟨x, Multiset.mem_of_mem_filter hx, y, Multiset.mem_of_mem_filter hy,
      hle.lt_of_ne ?_⟩
    rintro rfl
    exact hmerge _ hxS _ hyS hxy (mergeable_iff.2 fun i hi ↦ by simpa using hi)

private lemma merge_residual_aux (a b : SignType) (h : -a = b → -a = 0) :
    SignType.sign ((SignType.sign ((a : ℤ) + (-b : SignType)) : ℤ) + b) = a := by decide +revert

private lemma mergeable_residual_aux (a b : SignType) (h : -a = b → -a = 0) :
    SignType.sign ((a : ℤ) + (-b : SignType)) = b →
      SignType.sign ((a : ℤ) + (-b : SignType)) = 0 := by decide +revert

private lemma recombine [IsQualitativeProbability r] {t v : Fin n → SignType}
    (hm : Mergeable (-t) v) (hv : r (posSupport v) (negSupport v))
    (hX : r (posSupport (merge t (-v))) (negSupport (merge t (-v)))) :
    r (posSupport t) (negSupport t) := by
  have hm' : Mergeable (merge t (-v)) v := mergeable_iff.mpr fun i ↦ by
    have := mergeable_iff.mp hm i
    simp only [Pi.neg_apply] at this
    exact mergeable_residual_aux (t i) (v i) this
  have := merge_valid hX hv hm'
  have e : merge (merge t (-v)) v = t := funext fun i ↦ by
    have := mergeable_iff.mp hm i
    simp only [Pi.neg_apply] at this
    exact merge_residual_aux (t i) (v i) this
  rwa [e] at this

private theorem merge_to_single (hn : n ≤ 4) (r : Set (Fin n) → Set (Fin n) → Prop)
    [IsQualitativeProbability r] (hnull : ∀ i, ¬ r ∅ {i})
    (M : Multiset (Fin n → SignType)) (hvalid : ∀ v ∈ M, r (posSupport v) (negSupport v))
    (t : Fin n → SignType) (hsum : ∀ i, comparisonSum M i = t i) :
    r (posSupport t) (negSupport t) := by
  by_cases hne : 0 ≤ t
  · rw [nonneg_iff_negSupport_eq_empty.1 hne]
    exact rel_empty _
  by_cases hdom : ∃ v ∈ M, v ≤ t
  · obtain ⟨v, hvM, hv⟩ := hdom
    exact valid_mono hv (hvalid v hvM)
  -- no member lies below `t`: either a mergeable pair (merge and recurse) or, failing that, a
  -- forced null atom contradicting `hnull`
  push Not at hdom
  by_cases hgm : ∃ v w rest, M = v ::ₘ w ::ₘ rest ∧ Mergeable v w
  case neg =>
    rcases exists_lt_neg_or_mergeable hn M hsum hne hdom hgm with
      ⟨v, hvM, w, hwM, hlt⟩ | ⟨v, hvM, hm⟩
    · obtain ⟨i, hi⟩ := null_from_pair (hvalid v hvM) (hvalid w hwM) hlt
      exact absurd hi (hnull i)
    · -- the reversed target merges with `v`: peel `v`, recurse on the residual, recombine
      have hmt : Mergeable t (-v) := ⟨by simpa using hm.2, by simpa using hm.1⟩
      have hsum' : ∀ i, comparisonSum (M.erase v) i = merge t (-v) i := fun i ↦ by
        have h1 := hsum i
        rw [← Multiset.cons_erase hvM, comparisonSum_cons] at h1
        rw [coe_merge hmt, Pi.neg_apply, SignType.coe_neg]
        omega
      exact recombine hm (hvalid v hvM) (merge_to_single hn r hnull (M.erase v)
        (fun x hx ↦ hvalid x (Multiset.mem_of_mem_erase hx)) (merge t (-v)) hsum')
  obtain ⟨v, w, rest, hM, hm⟩ := hgm
  -- new family: `merge v w ::ₘ rest`, one smaller
  have hvalid' : ∀ x ∈ merge v w ::ₘ rest, r (posSupport x) (negSupport x) := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact merge_valid (hvalid v (by simp [hM])) (hvalid w (by simp [hM])) hm
    · exact hvalid x (by simp [hM, hx])
  have hsum' : ∀ i, comparisonSum (merge v w ::ₘ rest) i = t i := fun i ↦ by
    rw [comparisonSum_cons, coe_merge hm, ← hsum i, hM]
    simp only [comparisonSum_cons]; omega
  exact merge_to_single hn r hnull (merge v w ::ₘ rest) hvalid' t hsum'
termination_by Multiset.card M
decreasing_by
  all_goals first
    | exact Multiset.card_erase_lt_of_mem ‹_›
    | (rw [‹M = _›]; simp)

/-- A qualitative probability on at most four atoms with no null atom satisfies cancellation, by
    the merge reduction `merge_to_single`. -/
theorem no_null_signCancellation (hn : n ≤ 4) (r : Set (Fin n) → Set (Fin n) → Prop)
    [IsQualitativeProbability r] (hnull : ∀ i, ¬ r ∅ {i}) : SignCancellation r := by
  intro M hvalid hsum v hv
  rw [← posSupport_neg v, ← negSupport_neg v]
  refine merge_to_single hn r hnull (M.erase v)
    (fun w hw ↦ hvalid w (Multiset.mem_of_mem_erase hw)) (-v) fun i ↦ ?_
  have h := congrFun hsum i
  rw [← Multiset.cons_erase hv, comparisonSum_cons, Pi.zero_apply] at h
  rw [Pi.neg_apply, SignType.coe_neg]
  omega

/-- Every qualitative probability on at most four atoms satisfies cancellation. A null atom
    reduces to one atom fewer (`signCancellation_of_null_atom`); otherwise the merge reduction
    applies. -/
theorem signCancellation_of_le_four : ∀ {n : ℕ}, n ≤ 4 →
    ∀ (r : Set (Fin n) → Set (Fin n) → Prop) [IsQualitativeProbability r], SignCancellation r
  | 0, _, r, hr => (not_isQualitativeProbability_of_isEmpty r hr).elim
  | 1, hn, r, _ => no_null_signCancellation hn r fun i hi ↦ by
      obtain ⟨j, hj⟩ := exists_not_rel_empty_singleton r
      exact hj (Subsingleton.elim i j ▸ hi)
  | n + 2, hn, r, _ => by
      by_cases h : ∃ j, r ∅ {j}
      · obtain ⟨j, hj⟩ := h
        exact signCancellation_of_null_atom r hj fun r' _ ↦
          (signCancellation_of_le_four (by omega) r').representable
      · push Not at h
        exact no_null_signCancellation hn r h

end ComparativeProbability
