module

public import Linglib.Logic.ComparativeProbability.Scott
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! # Cancellation on at most four atoms

This file proves that every qualitative probability on at most four atoms satisfies Scott
cancellation, hence is induced by a probability measure. Kraft, Pratt and Seidenberg state the
result without proof and show that it fails on five atoms.

A comparison of two disjoint events is a sign vector, positive on the event held at least as
likely. Two comparisons *merge* when no atom carries the same nonzero sign in both: their sum as
integer vectors is then again a comparison, and it holds when both do. List the atoms in
decreasing order. A comparison whose partial sums along this list are nonnegative holds in every
qualitative probability; on four atoms only six comparisons, up to sign, have partial sums of
both signs. The axioms relate comparisons two at a time, and four atoms leave no room for a
family of these six that sums to zero in which no two members merge.

## Main definitions

* `ComparativeProbability.Mergeable`: no atom carries the same nonzero sign in both comparisons.

## Main results

* `ComparativeProbability.mergeable_iff`: mergeable comparisons agree only on neutral atoms.
* `ComparativeProbability.dotProduct_eq_zero_of_comparisonSum_eq_zero`: an integer functional
  that is nonnegative on a multiset of comparisons summing to zero vanishes on it.
* `ComparativeProbability.signCancellation_of_sorted`: cancellation on four atoms in decreasing
  order.
* `ComparativeProbability.representable_of_card_le_four`: representability on at most four atoms.

## Implementation notes

The proof follows Fishburn's sketch for linear orders and extends it to orders with ties. A family
of valid comparisons that sums to zero is reduced until it is empty, by induction on its number of
members plus their number of nonzero entries. A zero member is dropped and two members that merge
are merged. A member with nonnegative partial sums gives up a *piece*, a comparison `{i} ≿ ∅` or
`{i} ≿ {j}` with `i` listed before `j`, to a member on which the piece, read as a functional, is
negative; such a member exists because the piece is positive on the donor and the family sums to
zero. A member with nonpositive partial sums holds both ways and gives up the reverse of a piece.
What remains is a family of the six comparisons and their negatives in which no two members merge,
and four integer functionals in turn show that it is empty.

The induction proves that every member of the family holds reversed, where Fishburn derives a
contradiction from a strict member. Each reduction recovers the reversed members of the larger
family from those of the smaller, so ties and null atoms need no separate treatment. Fewer than
four atoms are embedded in four as the first atoms of the list.

## References

* [kraft-pratt-seidenberg-1959]
* [fishburn-1996]
-/

@[expose] public section

open Matrix Finset

namespace ComparativeProbability

/-! ### Comparisons that merge -/

section General

variable {W : Type*}

/-- Two comparisons are mergeable when no atom carries the same nonzero sign in both. For
comparisons of disjoint sets this is the hypothesis of Theorem 1 of [kraft-pratt-seidenberg-1959],
that a common factor `ε` of `αγ` and `βδ` leaves two sets. -/
def Mergeable (v w : W → SignType) : Prop :=
  Disjoint (posSupport v) (posSupport w) ∧ Disjoint (negSupport v) (negSupport w)

theorem Mergeable.symm {v w : W → SignType} (h : Mergeable v w) : Mergeable w v :=
  ⟨h.1.symm, h.2.symm⟩

/-- Two comparisons are mergeable iff every atom on which they agree is neutral. -/
theorem mergeable_iff {v w : W → SignType} : Mergeable v w ↔ ∀ i, v i = w i → v i = 0 := by
  simp only [Mergeable, Set.disjoint_left, mem_posSupport, mem_negSupport]
  refine ⟨fun h i hvw ↦ ?_, fun h ↦ ⟨fun i h₁ h₂ ↦ ?_, fun i h₁ h₂ ↦ ?_⟩⟩
  · rcases SignType.trichotomy (v i) with h0 | h0 | h0
    exacts [(h.2 h0 (hvw ▸ h0)).elim, h0, (h.1 h0 (hvw ▸ h0)).elim]
  all_goals simp_all [h i (h₁.trans h₂.symm)]

/-- An integer functional that is nonnegative on a multiset of comparisons summing to zero
vanishes on each of them. -/
theorem dotProduct_eq_zero_of_comparisonSum_eq_zero [Fintype W] {M : Multiset (W → SignType)}
    (hM : comparisonSum M = 0) {u : W → ℤ} (hu : ∀ v ∈ M, 0 ≤ u ⬝ᵥ fun i ↦ (v i : ℤ))
    {v : W → SignType} (hv : v ∈ M) : (u ⬝ᵥ fun i ↦ (v i : ℤ)) = 0 := by
  have key (N : Multiset (W → SignType)) :
      (N.map fun w ↦ u ⬝ᵥ fun i ↦ (w i : ℤ)).sum = u ⬝ᵥ comparisonSum N := by
    induction N using Multiset.induction_on with
    | empty => exact (dotProduct_zero u).symm
    | cons a N ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, ← dotProduct_add]
      exact congrArg _ (funext fun i ↦ (comparisonSum_cons a N i).symm)
  obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hv
  have h := key (v ::ₘ N)
  rw [hM, dotProduct_zero, Multiset.map_cons, Multiset.sum_cons] at h
  have hN : 0 ≤ (N.map fun w ↦ u ⬝ᵥ fun i ↦ (w i : ℤ)).sum :=
    Multiset.sum_nonneg <| Multiset.forall_mem_map_iff.2 fun w hw ↦
      hu w (Multiset.mem_cons_of_mem hw)
  linarith [hu v (Multiset.mem_cons_self v N)]

end General

/-! ### Merging -/

section Merge

variable {n : ℕ} {r : Set (Fin n) → Set (Fin n) → Prop} {v w : Fin n → SignType}

private def merge (v w : Fin n → SignType) (i : Fin n) : SignType := SignType.sign ((v i : ℤ) + w i)

private lemma coe_merge (h : Mergeable v w) (i : Fin n) : (merge v w i : ℤ) = v i + w i := by
  have := mergeable_iff.1 h i
  simp only [merge]; revert this; generalize v i = a; generalize w i = b; decide +revert

private lemma posSupport_merge (h : Mergeable v w) :
    posSupport (merge v w) = (posSupport v ∪ posSupport w) \ (negSupport v ∪ negSupport w) := by
  ext i
  have := mergeable_iff.1 h i
  simp only [mem_posSupport, merge, Set.mem_sdiff, Set.mem_union, mem_negSupport]
  revert this; generalize v i = a; generalize w i = b; decide +revert

private lemma negSupport_merge (h : Mergeable v w) :
    negSupport (merge v w) = (negSupport v ∪ negSupport w) \ (posSupport v ∪ posSupport w) := by
  ext i
  have := mergeable_iff.1 h i
  simp only [mem_negSupport, merge, Set.mem_sdiff, Set.mem_union, mem_posSupport]
  revert this; generalize v i = a; generalize w i = b; decide +revert

private lemma merge_valid [IsQualitativeProbability r] (hv : r (posSupport v) (negSupport v))
    (hw : r (posSupport w) (negSupport w)) (h : Mergeable v w) :
    r (posSupport (merge v w)) (negSupport (merge v w)) := by
  have hmerge := rel_sup_sup hv hw h.1 h.2
  rw [qadd (r := r)] at hmerge
  rwa [posSupport_merge h, negSupport_merge h]

private lemma merge_comm (v w : Fin n → SignType) : merge v w = merge w v :=
  funext fun i ↦ by simp only [merge, add_comm]

private lemma merge_neg (v w : Fin n → SignType) : merge (-v) (-w) = -merge v w :=
  funext fun i ↦ by
    simp only [merge, Pi.neg_apply]; generalize v i = a; generalize w i = b; decide +revert

private lemma Mergeable.neg (h : Mergeable v w) : Mergeable (-v) (-w) :=
  ⟨by simpa using h.2, by simpa using h.1⟩

/-- If the merge of `v` and `w` holds reversed and `w` holds, then `v` holds reversed. -/
private lemma neg_valid_of_merge [IsQualitativeProbability r] (h : Mergeable v w)
    (hw : r (posSupport w) (negSupport w))
    (hneg : r (posSupport (-merge v w)) (negSupport (-merge v w))) :
    r (posSupport (-v)) (negSupport (-v)) := by
  have hm : Mergeable (-merge v w) w := mergeable_iff.2 fun i ↦ by
    have := mergeable_iff.1 h i
    simp only [merge, Pi.neg_apply]
    revert this; generalize v i = a; generalize w i = b; decide +revert
  have e : merge (-merge v w) w = -v := funext fun i ↦ by
    have := mergeable_iff.1 h i
    simp only [merge, Pi.neg_apply]
    revert this; generalize v i = a; generalize w i = b; decide +revert
  exact e ▸ merge_valid hneg hw hm

/-! ### The size of a family -/

/-- The number of nonzero entries of a comparison. -/
private def wt (v : Fin n → SignType) : ℕ := ∑ i, (v i : ℤ).natAbs

/-- The number of members of a family plus their total number of nonzero entries. -/
private def size (M : Multiset (Fin n → SignType)) : ℕ := M.card + (M.map wt).sum

private lemma wt_merge_le (v w : Fin n → SignType) : wt (merge v w) ≤ wt v + wt w := by
  rw [wt, wt, wt, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [merge]; generalize v i = a; generalize w i = b; decide +revert

private lemma wt_transfer_lt {x' q y : Fin n → SignType} (hdisj : ∀ i, q i ≠ 0 → x' i = 0)
    (hy : ∑ i, (q i : ℤ) * y i < 0) : wt x' + wt (merge y q) < wt (merge x' q) + wt y := by
  obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ univ, (q i : ℤ) * y i < 0 := by
    by_contra! h
    exact hy.not_ge (sum_nonneg h)
  simp only [wt, ← sum_add_distrib]
  refine sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, mem_univ _, ?_⟩
  · have := hdisj i
    simp only [merge]
    revert this; generalize x' i = a; generalize q i = b; generalize y i = c; decide +revert
  · have := hdisj i₀
    simp only [merge]
    revert this hi₀; generalize x' i₀ = a; generalize q i₀ = b; generalize y i₀ = c
    decide +revert

/-! ### Moving a piece from one member to another -/

/-- Suppose every smaller family that sums to zero has all its members holding reversed. If a
member `x` of `M` is the merge of `x'` and a piece `q`, both valid, then `M` has the same
property: some other member absorbs `q`. This is the step by which [fishburn-1996] removes a
forced comparison from a shortest violation of cancellation (Theorem 3.2). -/
private lemma transfer [IsQualitativeProbability r] {M : Multiset (Fin n → SignType)}
    (ih : ∀ N : Multiset (Fin n → SignType), size N < size M →
      (∀ v ∈ N, r (posSupport v) (negSupport v)) → comparisonSum N = 0 →
        ∀ v ∈ N, r (posSupport (-v)) (negSupport (-v)))
    (hvalid : ∀ v ∈ M, r (posSupport v) (negSupport v)) (hsum : comparisonSum M = 0)
    {x x' q : Fin n → SignType} (hx : x ∈ M) (hdisj : ∀ i, q i ≠ 0 → x' i = 0)
    (hxq : merge x' q = x) (hx' : r (posSupport x') (negSupport x'))
    (hq : r (posSupport q) (negSupport q))
    (hrecv : ∀ y : Fin n → SignType, ∑ i, (q i : ℤ) * y i < 0 → Mergeable y q)
    (hpos : 0 < ∑ i, (q i : ℤ) * x i) :
    ∀ v ∈ M, r (posSupport (-v)) (negSupport (-v)) := by
  classical
  obtain ⟨y, hyM, hy⟩ : ∃ y ∈ M, ∑ i, (q i : ℤ) * y i < 0 := by
    by_contra! h
    exact hpos.ne' (dotProduct_eq_zero_of_comparisonSum_eq_zero hsum (u := fun i ↦ (q i : ℤ)) h hx)
  have hyx : y ≠ x := by rintro rfl; exact (hy.trans hpos).false
  have hm : Mergeable y q := hrecv y hy
  have hmx : Mergeable x' q := mergeable_iff.2 fun i h ↦ by
    by_cases hq0 : q i = 0
    · rw [h, hq0]
    · exact hdisj i hq0
  have hyM' : y ∈ M.erase x := (Multiset.mem_erase_of_ne hyx).2 hyM
  set rest := (M.erase x).erase y with hrest
  have hM : M = x ::ₘ y ::ₘ rest := by
    rw [hrest, Multiset.cons_erase hyM', Multiset.cons_erase hx]
  have hsz : size (x' ::ₘ merge y q ::ₘ rest) < size (x ::ₘ y ::ₘ rest) := by
    have := wt_transfer_lt hdisj hy
    rw [hxq] at this
    simp only [size, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    omega
  have hN := ih (x' ::ₘ merge y q ::ₘ rest) (hM ▸ hsz)
    (by
      intro v hv
      rcases Multiset.mem_cons.1 hv with rfl | hv
      · exact hx'
      rcases Multiset.mem_cons.1 hv with rfl | hv
      · exact merge_valid (hvalid y hyM) hq hm
      · exact hvalid v (by simp [hM, hv]))
    (funext fun i ↦ by
      have h := congrFun hsum i
      rw [hM] at h
      simp only [comparisonSum_cons, Pi.zero_apply] at h ⊢
      rw [coe_merge hm]
      have := coe_merge hmx i
      rw [hxq] at this
      omega)
  have hyn := neg_valid_of_merge hm hq (hN _ (by simp))
  have hqn := neg_valid_of_merge hm.symm (hvalid y hyM) (merge_comm y q ▸ hN _ (by simp))
  have hxn : r (posSupport (-x)) (negSupport (-x)) := by
    rw [← hxq, ← merge_neg]
    exact merge_valid (hN _ (by simp)) hqn hmx.neg
  intro v hv
  rw [hM] at hv
  rcases Multiset.mem_cons.1 hv with rfl | hv
  · exact hxn
  rcases Multiset.mem_cons.1 hv with rfl | hv
  · exact hyn
  · exact hN v (by simp [hv])

private lemma mergeable_of_disj {x' q : Fin n → SignType} (hdisj : ∀ i, q i ≠ 0 → x' i = 0) :
    Mergeable x' q := mergeable_iff.2 fun i h ↦ by
  by_cases hq0 : q i = 0
  · rw [h, hq0]
  · exact hdisj i hq0

private lemma sum_mul_pos {q x : Fin n → SignType} (h : ∀ k, q k ≠ 0 → x k = q k)
    (hk : ∃ k, q k ≠ 0) :
    0 < ∑ i, (q i : ℤ) * x i := by
  obtain ⟨k, hk⟩ := hk
  refine sum_pos' (fun i _ ↦ ?_) ⟨k, mem_univ _, ?_⟩
  · by_cases hi : q i = 0
    · simp [hi]
    · rw [h i hi]; exact mul_self_nonneg _
  · rw [h k hk]; revert hk; generalize q k = b; decide +revert

end Merge


/-! ### Four atoms in decreasing order -/

section Four

/-- The partial sums of `x` along the atoms are nonnegative. -/
private def Dom (x : Fin 4 → SignType) : Prop :=
  0 ≤ (x 0 : ℤ) ∧ 0 ≤ (x 0 : ℤ) + x 1 ∧ 0 ≤ (x 0 : ℤ) + x 1 + x 2 ∧
    0 ≤ (x 0 : ℤ) + x 1 + x 2 + x 3

private instance : DecidablePred Dom := fun _ ↦ by unfold Dom; infer_instance

/-- `x` with the support of `p` zeroed out. -/
private def rem (x p : Fin 4 → SignType) : Fin 4 → SignType := fun k ↦ if p k = 0 then x k else 0

/-- The comparison `{i} ≿ {j}`. -/
private def pair (i j : Fin 4) : Fin 4 → SignType :=
  fun k ↦ if k = i then 1 else if k = j then -1 else 0

/-- A piece is a comparison `{i} ≿ ∅` or `{i} ≿ {j}` with `i` before `j`. -/
private def IsPiece (p : Fin 4 → SignType) : Prop :=
  (∃ i, p = Pi.single i 1) ∨ ∃ i j, i < j ∧ p = pair i j

private lemma tuple_eq (x : Fin 4 → SignType) : ![x 0, x 1, x 2, x 3] = x := by
  funext i; fin_cases i <;> rfl

private lemma rem_apply_of_ne {x p : Fin 4 → SignType} {k : Fin 4} (h : p k ≠ 0) :
    rem x p k = 0 := by
  simp [rem, h]

private lemma merge_rem {x p : Fin 4 → SignType} (h : ∀ k, p k ≠ 0 → x k = p k) :
    merge (rem x p) p = x := funext fun k ↦ by
  by_cases hk : p k = 0
  · have : rem x p k = x k := by simp [rem, hk]
    simp only [merge, this, hk]; generalize x k = a; decide +revert
  · simp only [merge, rem_apply_of_ne hk, h k hk]; generalize p k = b; decide +revert

private lemma wt_rem_lt {x p : Fin 4 → SignType} (h : ∀ k, p k ≠ 0 → x k = p k)
    (hk : ∃ k, p k ≠ 0) :
    wt (rem x p) < wt x := by
  obtain ⟨k, hk⟩ := hk
  unfold wt
  refine sum_lt_sum (fun i _ ↦ ?_) ⟨k, mem_univ _, ?_⟩
  · simp only [rem]; split_ifs <;> simp
  · rw [rem_apply_of_ne hk, h k hk]; revert hk; generalize p k = b; decide +revert

private theorem exists_piece_tuple : ∀ a b c d : SignType, Dom ![a, b, c, d] →
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
    (∃ i, ![a, b, c, d] i = 1 ∧ Dom (rem ![a, b, c, d] (Pi.single i 1))) ∨
    ∃ i j, i < j ∧ ![a, b, c, d] i = 1 ∧ ![a, b, c, d] j = -1 ∧
      Dom (rem ![a, b, c, d] (pair i j)) := by
  decide

/-- A nonzero comparison with nonnegative partial sums contains a piece whose removal leaves
nonnegative partial sums. -/
private lemma exists_piece {x : Fin 4 → SignType} (hd : Dom x) (h0 : x ≠ 0) :
    ∃ p, IsPiece p ∧ (∀ k, p k ≠ 0 → x k = p k) ∧ (∃ k, p k ≠ 0) ∧ Dom (rem x p) := by
  have h := exists_piece_tuple (x 0) (x 1) (x 2) (x 3)
  rw [tuple_eq] at h
  have h0' : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
    by_contra! hc
    exact h0 (funext fun i ↦ by fin_cases i <;> simp [hc])
  rcases h hd h0' with ⟨i, hi, hdr⟩ | ⟨i, j, hij, hi, hj, hdr⟩
  · refine ⟨Pi.single i 1, .inl ⟨i, rfl⟩, fun k hk ↦ ?_, ⟨i, by simp⟩, hdr⟩
    obtain rfl : k = i := by
      by_contra hki
      exact hk (Pi.single_eq_of_ne hki _)
    simp [hi]
  · refine ⟨pair i j, .inr ⟨i, j, hij, rfl⟩, fun k hk ↦ ?_, ⟨i, by simp [pair]⟩, hdr⟩
    simp only [pair] at hk ⊢
    split_ifs at hk ⊢ with h1 h2
    · rw [h1, hi]
    · rw [h2, hj]
    · exact absurd rfl hk

private def dot4 (u : Fin 4 → ℤ) (v : Fin 4 → SignType) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

private lemma sum_eq_dot4 (u : Fin 4 → ℤ) (v : Fin 4 → SignType) :
    ∑ i, u i * (v i : ℤ) = dot4 u v := by
  simp [Fin.sum_univ_four, dot4]

private lemma dot4_neg_left (u : Fin 4 → ℤ) (v : Fin 4 → SignType) : dot4 (-u) v = -dot4 u v := by
  simp only [dot4, Pi.neg_apply]; ring

private lemma dot4_neg_right (u : Fin 4 → ℤ) (v : Fin 4 → SignType) : dot4 u (-v) = -dot4 u v := by
  simp only [dot4, Pi.neg_apply, SignType.coe_neg]; ring

private theorem recv_single_tuple (i : Fin 4) : ∀ a b c d : SignType,
    dot4 (fun k ↦ ((Pi.single i 1 : Fin 4 → SignType) k : ℤ)) ![a, b, c, d] < 0 →
    ∀ k, ![a, b, c, d] k = (Pi.single i 1 : Fin 4 → SignType) k → ![a, b, c, d] k = 0 := by
  fin_cases i <;> decide

private theorem recv_pair_tuple (i j : Fin 4) : i < j → ∀ a b c d : SignType,
    dot4 (fun k ↦ (pair i j k : ℤ)) ![a, b, c, d] < 0 →
    ∀ k, ![a, b, c, d] k = pair i j k → ![a, b, c, d] k = 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- A comparison on which a piece is negative, as a functional, merges with the piece. -/
private lemma IsPiece.mergeable_of_sum_neg {p : Fin 4 → SignType} (hp : IsPiece p)
    (y : Fin 4 → SignType) (hy : ∑ i, (p i : ℤ) * y i < 0) : Mergeable y p := by
  rw [sum_eq_dot4 (fun k ↦ (p k : ℤ)) y, ← tuple_eq y] at hy
  refine mergeable_iff.2 fun k hk ↦ ?_
  rw [← tuple_eq y] at hk ⊢
  rcases hp with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact recv_single_tuple i _ _ _ _ hy k hk
  · exact recv_pair_tuple i j hij _ _ _ _ hy k hk

variable {r : Set (Fin 4) → Set (Fin 4) → Prop}

private lemma posSupport_single (i : Fin 4) : posSupport (Pi.single i (1 : SignType)) = {i} := by
  ext k; by_cases h : k = i <;> simp [h]

private lemma negSupport_single (i : Fin 4) : negSupport (Pi.single i (1 : SignType)) = ∅ := by
  ext k; by_cases h : k = i <;> simp [h]

private lemma posSupport_pair (i j : Fin 4) : posSupport (pair i j) = {i} := by
  ext k
  simp only [mem_posSupport, pair, Set.mem_singleton_iff]
  split_ifs with h1 h2 <;> simp_all

private lemma negSupport_pair {i j : Fin 4} (h : i ≠ j) : negSupport (pair i j) = {j} := by
  ext k
  simp only [mem_negSupport, pair, Set.mem_singleton_iff]
  split_ifs with h1 h2 <;> simp_all

private lemma IsPiece.valid [IsQualitativeProbability r] (hsort : ∀ i j : Fin 4, i ≤ j → r {i} {j})
    {p : Fin 4 → SignType} (hp : IsPiece p) : r (posSupport p) (negSupport p) := by
  rcases hp with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rw [posSupport_single, negSupport_single]; exact rel_empty _
  · rw [posSupport_pair, negSupport_pair hij.ne]; exact hsort i j hij.le

/-- A comparison with nonnegative partial sums holds in every qualitative probability whose atoms
are in decreasing order ([fishburn-1996], Lemma 3.1). -/
private lemma valid_of_dom [IsQualitativeProbability r] (hsort : ∀ i j : Fin 4, i ≤ j → r {i} {j}) :
    ∀ {x : Fin 4 → SignType}, Dom x → r (posSupport x) (negSupport x) := by
  intro x
  induction hwt : wt x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    subst hwt
    intro hd
    by_cases h0 : x = 0
    · subst h0
      have h1 : posSupport (0 : Fin 4 → SignType) = ∅ := by ext; simp
      have h2 : negSupport (0 : Fin 4 → SignType) = ∅ := by ext; simp
      rw [h1, h2]; exact rel_empty _
    obtain ⟨p, hp, hc, hk, hdr⟩ := exists_piece hd h0
    have := ih _ (wt_rem_lt hc hk) rfl hdr
    exact merge_rem hc ▸ merge_valid this (hp.valid hsort)
      (mergeable_of_disj fun k hk ↦ rem_apply_of_ne hk)

/-! ### Families of comparisons that are not forced -/

/-- Neither `x` nor `-x` has nonnegative partial sums. -/
private def Mixed (x : Fin 4 → SignType) : Prop := ¬Dom x ∧ ¬Dom (-x)

private instance : DecidablePred Mixed := fun _ ↦ by unfold Mixed; infer_instance

private lemma Mixed.neg {x : Fin 4 → SignType} (h : Mixed x) : Mixed (-x) :=
  ⟨h.2, by rw [neg_neg]; exact h.1⟩

/-- Every entry of `v` is zero or agrees with `s`. -/
private def Conf (s v : Fin 4 → SignType) : Prop := ∀ i, v i = 0 ∨ v i = s i

private lemma conf_of {s : Fin 4 → SignType} {a b c d : SignType}
    (h : (a = 0 ∨ a = s 0) ∧ (b = 0 ∨ b = s 1) ∧ (c = 0 ∨ c = s 2) ∧ (d = 0 ∨ d = s 3)) :
    Conf s ![a, b, c, d] := fun i ↦ by
  fin_cases i
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

private lemma mergeable_of_conf {s v w : Fin 4 → SignType} (hv : Conf s v) (hw : Conf s (-w)) :
    Mergeable v w := mergeable_iff.2 fun i h ↦ by
  rcases hv i with h0 | hvs
  · exact h0
  rcases hw i with h0 | hws
  · rw [Pi.neg_apply, SignType.neg_eq_zero_iff] at h0; rw [h, h0]
  · rw [Pi.neg_apply, ← h, ← hvs] at hws
    exact SignType.neg_eq_self_iff.1 hws

private theorem stage1_tuple : ∀ a b c d : SignType, Mixed ![a, b, c, d] →
    0 < dot4 ![2, 1, 1, 0] ![a, b, c, d] →
    (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = -1) ∧ (c = 0 ∨ c = -1) ∧ (d = 0 ∨ d = -1) := by decide

private theorem stage2_tuple : ∀ a b c d : SignType, Mixed ![a, b, c, d] →
    dot4 ![2, 1, 1, 0] ![a, b, c, d] = 0 → 0 < dot4 ![1, 1, 0, 0] ![a, b, c, d] →
    (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ (c = 0 ∨ c = -1) ∧ (d = 0 ∨ d = -1) := by decide

private theorem stage3_tuple : ∀ a b c d : SignType, Mixed ![a, b, c, d] →
    dot4 ![2, 1, 1, 0] ![a, b, c, d] = 0 → dot4 ![1, 1, 0, 0] ![a, b, c, d] = 0 →
    0 < dot4 ![1, 1, 1, 1] ![a, b, c, d] →
    (a = 0 ∨ a = -1) ∧ (b = 0 ∨ b = 1) ∧ (c = 0 ∨ c = 1) ∧ (d = 0 ∨ d = 1) := by decide

private theorem stage4_tuple : ∀ a b c d : SignType, Mixed ![a, b, c, d] →
    dot4 ![2, 1, 1, 0] ![a, b, c, d] = 0 → dot4 ![1, 1, 0, 0] ![a, b, c, d] = 0 →
    dot4 ![1, 1, 1, 1] ![a, b, c, d] = 0 → 0 < dot4 ![1, 1, 1, 0] ![a, b, c, d] →
    (a = 0 ∨ a = -1) ∧ (b = 0 ∨ b = 1) ∧ (c = 0 ∨ c = 1) ∧ (d = 0 ∨ d = -1) := by decide

private theorem stage5_tuple : ∀ a b c d : SignType, Mixed ![a, b, c, d] →
    dot4 ![2, 1, 1, 0] ![a, b, c, d] = 0 → dot4 ![1, 1, 0, 0] ![a, b, c, d] = 0 →
    dot4 ![1, 1, 1, 1] ![a, b, c, d] = 0 → dot4 ![1, 1, 1, 0] ![a, b, c, d] = 0 → False := by
  decide

variable {M : Multiset (Fin 4 → SignType)}

/-- If the members on which `u` is positive merge with those on which it is negative, and no two
members merge, then `u` vanishes on a family that sums to zero. -/
private lemma dot_eq_zero_of_sep (hsum : comparisonSum M = 0)
    (hnm : ∀ v ∈ M, ∀ w ∈ M, v ≠ w → ¬Mergeable v w) (u : Fin 4 → ℤ)
    (hsep : ∀ v ∈ M, ∀ w ∈ M, 0 < dot4 u v → dot4 u w < 0 → Mergeable v w) :
    ∀ v ∈ M, dot4 u v = 0 := by
  have key (u : Fin 4 → ℤ) (h : ∀ v ∈ M, 0 ≤ dot4 u v) : ∀ v ∈ M, dot4 u v = 0 := fun v hv ↦ by
    rw [← sum_eq_dot4]
    exact dotProduct_eq_zero_of_comparisonSum_eq_zero hsum
      (fun w hw ↦ by rw [dotProduct, sum_eq_dot4]; exact h w hw) hv
  by_cases hnn : ∀ v ∈ M, 0 ≤ dot4 u v
  · exact key u hnn
  push Not at hnn
  obtain ⟨w, hw, hwneg⟩ := hnn
  have := key (-u) (fun v hv ↦ by
    rw [dot4_neg_left, neg_nonneg]
    by_contra hpos
    rw [not_le] at hpos
    exact hnm v hv w hw (by rintro rfl; omega) (hsep v hv w hw hpos hwneg)) w hw
  rw [dot4_neg_left] at this
  omega

/-- A family of comparisons, none forced either way, that sums to zero and in which no two
members merge is empty. -/
private lemma eq_zero_of_mixed (hsum : comparisonSum M = 0) (hmix : ∀ v ∈ M, Mixed v)
    (hnm : ∀ v ∈ M, ∀ w ∈ M, v ≠ w → ¬Mergeable v w) : M = 0 := by
  have c1 {v : Fin 4 → SignType} (hv : Mixed v) (h : 0 < dot4 ![2, 1, 1, 0] v) :
      Conf ![1, -1, -1, -1] v := by
    rw [← tuple_eq v] at hv h ⊢; exact conf_of (stage1_tuple _ _ _ _ hv h)
  have h1 := dot_eq_zero_of_sep hsum hnm ![2, 1, 1, 0] fun v hv w hw hv1 hw1 ↦
    mergeable_of_conf (c1 (hmix v hv) hv1) (c1 (hmix w hw).neg (by rw [dot4_neg_right]; omega))
  have c2 {v : Fin 4 → SignType} (hv : Mixed v) (h1 : dot4 ![2, 1, 1, 0] v = 0)
      (h : 0 < dot4 ![1, 1, 0, 0] v) : Conf ![1, 1, -1, -1] v := by
    rw [← tuple_eq v] at hv h1 h ⊢; exact conf_of (stage2_tuple _ _ _ _ hv h1 h)
  have h2 := dot_eq_zero_of_sep hsum hnm ![1, 1, 0, 0] fun v hv w hw hv1 hw1 ↦
    mergeable_of_conf (c2 (hmix v hv) (h1 v hv) hv1)
      (c2 (hmix w hw).neg (by rw [dot4_neg_right, h1 w hw, neg_zero])
        (by rw [dot4_neg_right]; omega))
  have c3 {v : Fin 4 → SignType} (hv : Mixed v) (h1 : dot4 ![2, 1, 1, 0] v = 0)
      (h2 : dot4 ![1, 1, 0, 0] v = 0) (h : 0 < dot4 ![1, 1, 1, 1] v) :
      Conf ![-1, 1, 1, 1] v := by
    rw [← tuple_eq v] at hv h1 h2 h ⊢; exact conf_of (stage3_tuple _ _ _ _ hv h1 h2 h)
  have h3 := dot_eq_zero_of_sep hsum hnm ![1, 1, 1, 1] fun v hv w hw hv1 hw1 ↦
    mergeable_of_conf (c3 (hmix v hv) (h1 v hv) (h2 v hv) hv1)
      (c3 (hmix w hw).neg (by rw [dot4_neg_right, h1 w hw, neg_zero])
        (by rw [dot4_neg_right, h2 w hw, neg_zero]) (by rw [dot4_neg_right]; omega))
  have c4 {v : Fin 4 → SignType} (hv : Mixed v) (h1 : dot4 ![2, 1, 1, 0] v = 0)
      (h2 : dot4 ![1, 1, 0, 0] v = 0) (h3 : dot4 ![1, 1, 1, 1] v = 0)
      (h : 0 < dot4 ![1, 1, 1, 0] v) : Conf ![-1, 1, 1, -1] v := by
    rw [← tuple_eq v] at hv h1 h2 h3 h ⊢; exact conf_of (stage4_tuple _ _ _ _ hv h1 h2 h3 h)
  have h4 := dot_eq_zero_of_sep hsum hnm ![1, 1, 1, 0] fun v hv w hw hv1 hw1 ↦
    mergeable_of_conf (c4 (hmix v hv) (h1 v hv) (h2 v hv) (h3 v hv) hv1)
      (c4 (hmix w hw).neg (by rw [dot4_neg_right, h1 w hw, neg_zero])
        (by rw [dot4_neg_right, h2 w hw, neg_zero]) (by rw [dot4_neg_right, h3 w hw, neg_zero])
        (by rw [dot4_neg_right]; omega))
  refine Multiset.eq_zero_of_forall_notMem fun v hv ↦ ?_
  have hm := hmix v hv
  have e1 := h1 v hv; have e2 := h2 v hv; have e3 := h3 v hv; have e4 := h4 v hv
  rw [← tuple_eq v] at hm e1 e2 e3 e4
  exact stage5_tuple _ _ _ _ hm e1 e2 e3 e4

/-! ### Cancellation on four atoms -/

/-- A qualitative probability on four atoms in decreasing order satisfies cancellation: a family
of valid comparisons that sums to zero shrinks to nothing, by dropping zeros, merging two
members, or moving a piece out of a member that is forced. -/
theorem signCancellation_of_sorted (r : Set (Fin 4) → Set (Fin 4) → Prop)
    [IsQualitativeProbability r] (hsort : ∀ i j : Fin 4, i ≤ j → r {i} {j}) :
    SignCancellation r := by
  suffices h : ∀ M : Multiset (Fin 4 → SignType), (∀ v ∈ M, r (posSupport v) (negSupport v)) →
      comparisonSum M = 0 → ∀ v ∈ M, r (posSupport (-v)) (negSupport (-v)) from
    fun M hv hs v hvM ↦ by simpa using h M hv hs v hvM
  intro M
  induction hk : size M using Nat.strong_induction_on generalizing M with
  | _ k ih =>
  subst hk
  intro hvalid hsum
  have ih' : ∀ N : Multiset (Fin 4 → SignType), size N < size M →
      (∀ v ∈ N, r (posSupport v) (negSupport v)) → comparisonSum N = 0 →
        ∀ v ∈ N, r (posSupport (-v)) (negSupport (-v)) := fun N hN ↦ ih _ hN N rfl
  -- a zero member is dropped
  by_cases h0 : (0 : Fin 4 → SignType) ∈ M
  · obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem h0
    have hN := ih' N
      (by simp only [size, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]; omega)
      (fun v hv ↦ hvalid v (Multiset.mem_cons_of_mem hv))
      (funext fun i ↦ by simpa using congrFun hsum i)
    intro v hv
    rcases Multiset.mem_cons.1 hv with rfl | hv
    · simpa using hvalid 0 h0
    · exact hN v hv
  -- two members that merge are merged
  by_cases hgm : ∃ v w rest, M = v ::ₘ w ::ₘ rest ∧ Mergeable v w
  · obtain ⟨v, w, rest, rfl, hm⟩ := hgm
    have hN := ih' (merge v w ::ₘ rest)
      (by
        have := wt_merge_le v w
        simp only [size, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        omega)
      (by
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact merge_valid (hvalid v (by simp)) (hvalid w (by simp)) hm
        · exact hvalid x (by simp [hx]))
      (funext fun i ↦ by
        have h := congrFun hsum i
        simp only [comparisonSum_cons, Pi.zero_apply] at h ⊢
        rw [coe_merge hm]; omega)
    intro x hx
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact neg_valid_of_merge hm (hvalid w (by simp)) (hN _ (by simp))
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact neg_valid_of_merge hm.symm (hvalid v (by simp)) (merge_comm v x ▸ hN _ (by simp))
    · exact hN x (by simp [hx])
  -- a member with nonnegative partial sums gives up a piece
  by_cases hD : ∃ x ∈ M, Dom x
  · obtain ⟨x, hx, hd⟩ := hD
    obtain ⟨p, hp, hc, hk, hdr⟩ := exists_piece hd (ne_of_mem_of_not_mem hx h0)
    exact transfer ih' hvalid hsum hx (fun k hk ↦ rem_apply_of_ne hk) (merge_rem hc)
      (valid_of_dom hsort hdr) (hp.valid hsort) hp.mergeable_of_sum_neg (sum_mul_pos hc hk)
  -- so does a member with nonpositive partial sums, which then holds both ways
  by_cases hA : ∃ x ∈ M, Dom (-x)
  · obtain ⟨x, hx, hd⟩ := hA
    have hx0 : -x ≠ 0 := fun h ↦ ne_of_mem_of_not_mem hx h0 (by rw [← neg_neg x, h, neg_zero])
    obtain ⟨p, hp, hc, hk, hdr⟩ := exists_piece hd hx0
    have hz := valid_of_dom hsort hdr
    have hm : Mergeable (rem (-x) p) p := mergeable_of_disj fun k hk ↦ rem_apply_of_ne hk
    have hxz : -merge (rem (-x) p) p = x := by rw [merge_rem hc, neg_neg]
    have hzn := neg_valid_of_merge hm (hp.valid hsort) (hxz.symm ▸ hvalid x hx)
    have hpn := neg_valid_of_merge hm.symm hz
      (merge_comm (rem (-x) p) p ▸ hxz.symm ▸ hvalid x hx)
    refine transfer ih' hvalid hsum hx (x' := -rem (-x) p) (q := -p)
      (fun k hk ↦ by simpa using rem_apply_of_ne (x := -x) (p := p) (k := k) (by simpa using hk))
      (by rw [merge_neg, hxz]) hzn hpn (fun y hy ↦ ?_) (sum_mul_pos (fun k hk ↦ ?_) ?_)
    · have := hp.mergeable_of_sum_neg (-y) (by simpa using hy)
      simpa using this.neg
    · have := hc k (by simpa using hk)
      simpa [neg_eq_iff_eq_neg] using this
    · obtain ⟨k, hk⟩ := hk; exact ⟨k, by simpa using hk⟩
  -- what is left is a family of comparisons that are not forced, and it is empty
  have hM : M = 0 := eq_zero_of_mixed hsum
    (fun v hv ↦ ⟨fun h ↦ hD ⟨v, hv, h⟩, fun h ↦ hA ⟨v, hv, h⟩⟩)
    (fun v hv w hw hvw hm ↦ hgm ⟨v, w, (M.erase v).erase w, by
      rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne hvw.symm).2 hw),
        Multiset.cons_erase hv], hm⟩)
  simp [hM]

end Four

/-! ### At most four atoms -/

section Sorting

open MeasureTheory

variable {W : Type*} [Fintype W] (r : Set W → Set W → Prop) [IsQualitativeProbability r]

/-- The atoms of a qualitative probability on a finite type can be listed in decreasing order. -/
private lemma exists_equiv_fin_sorted :
    ∃ e : Fin (Fintype.card W) ≃ W, ∀ i j, i ≤ j → r {e i} {e j} := by
  classical
  let κ : W → ℕ := fun w ↦ #{u | r {u} {w}}
  have hκ (w w' : W) (h : κ w ≤ κ w') : r {w} {w'} := by
    by_contra hn
    have hw : r {w'} {w} := (total_of r {w'} {w}).resolve_right hn
    refine h.not_gt (card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact trans_of r hu hw
    · have := hsub (show w ∈ ({u | r {u} {w}} : Finset W) by simpa using refl_of r {w})
      exact hn (by simpa using this)
  let e₀ := (Fintype.equivFin W).symm
  exact ⟨(Tuple.sort (κ ∘ e₀)).trans e₀, fun i j hij ↦ hκ _ _ (Tuple.monotone_sort (κ ∘ e₀) hij)⟩

/-- Every qualitative probability on at most four atoms is induced by a probability measure. -/
theorem representable_of_card_le_four [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (hcard : Fintype.card W ≤ 4) : Representable r := by
  obtain ⟨e, he⟩ := exists_equiv_fin_sorted r
  let f : W → Fin 4 := fun w ↦ Fin.castLE hcard (e.symm w)
  have hf : Function.Injective f := (Fin.castLE_injective hcard).comp e.symm.injective
  have hpre (i : Fin (Fintype.card W)) : f ⁻¹' {Fin.castLE hcard i} = {e i} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f, (Fin.castLE_injective hcard).eq_iff,
      Equiv.symm_apply_eq]
  have hsort (i j : Fin 4) (hij : i ≤ j) : (Set.preimage f ⁻¹'o r) {i} {j} := by
    change r (f ⁻¹' {i}) (f ⁻¹' {j})
    by_cases hj : (j : ℕ) < Fintype.card W
    · have hi : (i : ℕ) < Fintype.card W := lt_of_le_of_lt hij hj
      have := he ⟨i, hi⟩ ⟨j, hj⟩ hij
      rwa [← hpre, ← hpre] at this
    · have hempty : f ⁻¹' {j} = ∅ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, f]
        rintro rfl
        exact hj (e.symm w).2
      rw [hempty]; exact rel_empty _
  exact (signCancellation_of_sorted _ hsort).representable.of_preimage hf

end Sorting

end ComparativeProbability
