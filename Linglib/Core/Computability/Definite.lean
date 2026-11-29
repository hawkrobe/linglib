/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Computability.Definite`.
-/
module

public import Linglib.Core.Computability.Edge
public import Linglib.Core.Computability.MyhillNerode
public import Linglib.Core.Data.List.Infix
public import Linglib.Core.Data.Setoid.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Finite.List

/-!
# Definite languages

A language is *`k`-definite* when membership of a word is decided by its last `k` letters: two
words with the same suffix of length `k` are both in the language or both outside it. A *reverse
`k`-definite* language is decided in the same way by the prefix of length `k`, and a *generalized
`k`-definite* language by the prefix and the suffix together. For each `k` the languages of each
kind are closed under the Boolean operations, and they grow with `k`.

A language is both `k`-definite and reverse `k`-definite exactly when it or its complement has
only words shorter than `k`. Over a finite alphabet these are, as `k` varies, the finite and the
cofinite languages. The least window of a definite language is smaller than its number of left
quotients, so an automaton for a language that is `(k + 1)`-definite and not `k`-definite has at
least `k + 2` states.

## Main definitions

* `Language.IsDefinite`, `Language.IsReverseDefinite`, `Language.IsGeneralizedDefinite`: membership
  is decided by the suffix of length `k`, by the prefix, by both.
* `Language.IsFiniteOrCofinite`: the language or its complement is finite.
* `Language.ofPrefix`, `Language.ofSuffix`: the words beginning with, or ending in, a given word.

## Main results

* `Language.isDefinite_and_isReverseDefinite_iff`: a language is `k`-definite and reverse
  `k`-definite exactly when it or its complement has only words shorter than `k`.
* `Language.isFiniteOrCofinite_iff_exists_isDefinite_and_isReverseDefinite`: over a finite
  alphabet, the finite and cofinite languages are those definite and reverse definite at some
  window.
* `Language.IsDefinite.lt_card_range_leftQuotient`, `DFA.lt_card_of_isDefinite`: a language that is
  `(k + 1)`-definite and not `k`-definite has more than `k + 1` left quotients, and an automaton
  accepting it more than `k + 1` states.
* `Language.IsDefinite.pred_card_range_leftQuotient`: a definite language with `n` left quotients
  is `(n - 1)`-definite.
* `Language.IsDefinite.isRegular`: over a finite alphabet definite languages are regular, and so
  are reverse definite and generalized definite ones.

## Implementation notes

`L.IsDefinite k` is what Perles, Rabin and Shamir call *weakly `k`-definite*. They keep
*`k`-definite* for the least such `k`, the degree of the language, which here is the hypothesis
`L.IsDefinite (k + 1) ∧ ¬ L.IsDefinite k`. Eilenberg indexes his classes by the window as this
file does.

The alphabet is arbitrary, where the sources fix a finite one. Finiteness is assumed only for
regularity and to pass from words of bounded length to finitely many words.

## References

* [perles-rabin-shamir-1963]
* [eilenberg-1976]
* [pin-mfa]
-/

@[expose] public section

namespace Language

variable {α : Type*} {L M : Language α} {k k' : ℕ}

/-! ### The definite family -/

/-- A language is *`k`-definite* when membership factors through the length-`k` suffix. -/
def IsDefinite (L : Language α) (k : ℕ) : Prop :=
  Function.FactorsThrough (· ∈ L) (Edge.right.takeAt k)

/-- A language is *reverse `k`-definite* when membership factors through the length-`k`
prefix. -/
def IsReverseDefinite (L : Language α) (k : ℕ) : Prop :=
  Function.FactorsThrough (· ∈ L) (Edge.left.takeAt k)

/-- A language is *generalized `k`-definite* when membership factors through the length-`k`
prefix and suffix together. -/
def IsGeneralizedDefinite (L : Language α) (k : ℕ) : Prop :=
  Function.FactorsThrough (· ∈ L) (fun w ↦ (Edge.left.takeAt k w, Edge.right.takeAt k w))

lemma isGeneralizedDefinite_iff_edges :
    L.IsGeneralizedDefinite k ↔
      ∀ ⦃a b⦄, Edge.left.takeAt k a = Edge.left.takeAt k b →
        Edge.right.takeAt k a = Edge.right.takeAt k b → (a ∈ L ↔ b ∈ L) :=
  ⟨fun h _ _ hpre hsuf ↦ iff_of_eq (h (by simp only [hpre, hsuf])),
   fun h _ _ hpair ↦ propext (h (congrArg Prod.fst hpair) (congrArg Prod.snd hpair))⟩

private lemma factorsThrough_takeAt_iff (e : Edge) :
    Function.FactorsThrough (· ∈ L) (e.takeAt k) ↔ ∀ w, w ∈ L ↔ e.takeAt k w ∈ L :=
  ⟨fun h w ↦ iff_of_eq (h (e.takeAt_idem k w).symm),
    fun h a b hab ↦ propext ((h a).trans (hab ▸ (h b).symm))⟩

/-- A language is `k`-definite exactly when a word belongs to it just in case its suffix of
length `k` does. -/
lemma isDefinite_iff_mem_takeAt :
    L.IsDefinite k ↔ ∀ w, w ∈ L ↔ Edge.right.takeAt k w ∈ L :=
  factorsThrough_takeAt_iff .right

lemma isReverseDefinite_iff_mem_takeAt :
    L.IsReverseDefinite k ↔ ∀ w, w ∈ L ↔ Edge.left.takeAt k w ∈ L :=
  factorsThrough_takeAt_iff .left

theorem isDefinite_setOf_right (k : ℕ) (P : Set (List α)) :
    IsDefinite {w | Edge.right.takeAt k w ∈ P} k :=
  fun _ _ hab ↦ congrArg (· ∈ P) hab

theorem isReverseDefinite_setOf_left (k : ℕ) (P : Set (List α)) :
    IsReverseDefinite {w | Edge.left.takeAt k w ∈ P} k :=
  fun _ _ hab ↦ congrArg (· ∈ P) hab

/-! ### Boolean operations -/

theorem IsDefinite.compl (h : L.IsDefinite k) : Lᶜ.IsDefinite k :=
  fun _ _ e ↦ congrArg Not (h e)

theorem IsDefinite.inter (hL : L.IsDefinite k) (hM : M.IsDefinite k) : (L ⊓ M).IsDefinite k :=
  fun _ _ e ↦ congrArg₂ And (hL e) (hM e)

theorem IsDefinite.union (hL : L.IsDefinite k) (hM : M.IsDefinite k) : (L ⊔ M).IsDefinite k :=
  fun _ _ e ↦ congrArg₂ Or (hL e) (hM e)

theorem IsReverseDefinite.compl (h : L.IsReverseDefinite k) : Lᶜ.IsReverseDefinite k :=
  fun _ _ e ↦ congrArg Not (h e)

theorem IsReverseDefinite.inter (hL : L.IsReverseDefinite k) (hM : M.IsReverseDefinite k) :
    (L ⊓ M).IsReverseDefinite k :=
  fun _ _ e ↦ congrArg₂ And (hL e) (hM e)

theorem IsReverseDefinite.union (hL : L.IsReverseDefinite k) (hM : M.IsReverseDefinite k) :
    (L ⊔ M).IsReverseDefinite k :=
  fun _ _ e ↦ congrArg₂ Or (hL e) (hM e)

theorem IsGeneralizedDefinite.compl (h : L.IsGeneralizedDefinite k) :
    Lᶜ.IsGeneralizedDefinite k :=
  fun _ _ e ↦ congrArg Not (h e)

theorem IsGeneralizedDefinite.inter (hL : L.IsGeneralizedDefinite k)
    (hM : M.IsGeneralizedDefinite k) : (L ⊓ M).IsGeneralizedDefinite k :=
  fun _ _ e ↦ congrArg₂ And (hL e) (hM e)

theorem IsGeneralizedDefinite.union (hL : L.IsGeneralizedDefinite k)
    (hM : M.IsGeneralizedDefinite k) : (L ⊔ M).IsGeneralizedDefinite k :=
  fun _ _ e ↦ congrArg₂ Or (hL e) (hM e)

/-! ### The window -/

theorem IsDefinite.mono (h : L.IsDefinite k) (hk : k ≤ k') : L.IsDefinite k' :=
  fun _ _ hab ↦ h (Edge.takeAt_eq_of_le .right hk hab)

theorem IsReverseDefinite.mono (h : L.IsReverseDefinite k) (hk : k ≤ k') :
    L.IsReverseDefinite k' :=
  fun _ _ hab ↦ h (Edge.takeAt_eq_of_le .left hk hab)

theorem IsGeneralizedDefinite.mono (h : L.IsGeneralizedDefinite k) (hk : k ≤ k') :
    L.IsGeneralizedDefinite k' :=
  fun _ _ hab ↦ h (Prod.ext (Edge.takeAt_eq_of_le .left hk (congrArg Prod.fst hab))
    (Edge.takeAt_eq_of_le .right hk (congrArg Prod.snd hab)))

/-- The only `0`-definite languages are the empty language and the language of all words. -/
theorem isDefinite_zero_iff : L.IsDefinite 0 ↔ L = ⊥ ∨ L = ⊤ := by
  rw [isDefinite_iff_mem_takeAt]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hn : [] ∈ L
    · exact .inr (eq_top_iff.2 fun w _ ↦ (h w).2 (by simpa using hn))
    · exact .inl (eq_bot_iff.2 fun w hw ↦ hn (by simpa using (h w).1 hw))
  · rintro (rfl | rfl) w
    exacts [iff_of_false (Set.notMem_empty _) (Set.notMem_empty _),
      iff_of_true (Set.mem_univ _) (Set.mem_univ _)]

/-! ### Affix languages -/

/-- The words beginning with `xs`. -/
def ofPrefix (xs : List α) : Language α := xs.cylinder

/-- The words ending in `xs`. -/
def ofSuffix (xs : List α) : Language α := {w | xs <:+ w}

@[simp] theorem mem_ofPrefix {xs w : List α} : w ∈ ofPrefix xs ↔ xs <+: w := Iff.rfl

@[simp] theorem mem_ofSuffix {xs w : List α} : w ∈ ofSuffix xs ↔ xs <:+ w := Iff.rfl

theorem isReverseDefinite_ofPrefix (xs : List α) : (ofPrefix xs).IsReverseDefinite xs.length :=
  fun a b hab ↦ by
    simp only [Edge.takeAt_left] at hab
    simp only [mem_ofPrefix, List.prefix_iff_eq_take, hab]

theorem isDefinite_ofSuffix (xs : List α) : (ofSuffix xs).IsDefinite xs.length :=
  fun a b hab ↦ by
    simp only [mem_ofSuffix, List.suffix_iff_eq_drop]
    exact congrArg (xs = ·) hab

/-! ### Reverse duality -/

theorem isReverseDefinite_iff_isDefinite_reverse :
    L.IsReverseDefinite k ↔ L.reverse.IsDefinite k := by
  constructor
  · intro h a b hab
    have key : Edge.left.takeAt k a.reverse = Edge.left.takeAt k b.reverse := by
      rw [Edge.takeAt_reverse, Edge.takeAt_reverse, Edge.swap_left, hab]
    simpa only [Language.mem_reverse] using h key
  · intro h a b hab
    have key : Edge.right.takeAt k a.reverse = Edge.right.takeAt k b.reverse := by
      rw [Edge.takeAt_reverse, Edge.takeAt_reverse, Edge.swap_right, hab]
    simpa only [Language.reverse_mem_reverse] using h key

/-! ### Inclusions into the generalized definite languages -/

/-- A `k`-definite language is generalized `k`-definite. -/
theorem IsDefinite.toIsGeneralizedDefinite (h : L.IsDefinite k) : L.IsGeneralizedDefinite k :=
  fun _ _ hab ↦ h (congrArg Prod.snd hab)

/-- A reverse `k`-definite language is generalized `k`-definite. -/
theorem IsReverseDefinite.toIsGeneralizedDefinite (h : L.IsReverseDefinite k) :
    L.IsGeneralizedDefinite k :=
  fun _ _ hab ↦ h (congrArg Prod.fst hab)

/-! ### Regularity -/

/-- A definite language over a finite alphabet is regular. -/
theorem IsDefinite.isRegular [Finite α] (h : L.IsDefinite k) : L.IsRegular :=
  .of_factorsThrough h (fun _ _ x e ↦ Edge.takeAt_append_congr .right e x)
    (Edge.finite_range_takeAt .right k)

/-- A reverse definite language over a finite alphabet is regular. -/
theorem IsReverseDefinite.isRegular [Finite α] (h : L.IsReverseDefinite k) : L.IsRegular :=
  .of_factorsThrough h (fun _ _ x e ↦ Edge.takeAt_append_congr .left e x)
    (Edge.finite_range_takeAt .left k)

/-- A generalized definite language over a finite alphabet is regular. -/
theorem IsGeneralizedDefinite.isRegular [Finite α] (h : L.IsGeneralizedDefinite k) :
    L.IsRegular :=
  .of_factorsThrough h
    (fun _ _ x e ↦ Prod.ext (Edge.takeAt_append_congr .left (congrArg Prod.fst e) x)
      (Edge.takeAt_append_congr .right (congrArg Prod.snd e) x))
    (((Edge.finite_range_takeAt .left k).prod (Edge.finite_range_takeAt .right k)).subset
      (Set.range_subset_iff.2 fun w ↦ ⟨⟨w, rfl⟩, ⟨w, rfl⟩⟩))

/-! ### Definite and reverse definite languages

A language decided both by the suffix and by the prefix of length `k` cannot tell two words of
length at least `k` apart, since the suffix of one and the prefix of the other are the two ends of
a single word. -/

private lemma factorsThrough_takeAt_of_forall_length_lt (e : Edge)
    (h : ∀ w ∈ L, w.length < k) : Function.FactorsThrough (· ∈ L) (e.takeAt k) := fun a b hab ↦ by
  by_cases ha : a.length < k
  · rw [e.eq_of_takeAt_eq_of_length_lt hab ha]
  · have hb : ¬ b.length < k := fun hb ↦ ha (e.eq_of_takeAt_eq_of_length_lt hab.symm hb ▸ hb)
    exact propext ⟨fun h' ↦ absurd (h a h') ha, fun h' ↦ absurd (h b h') hb⟩

theorem isDefinite_of_forall_length_lt (h : ∀ w ∈ L, w.length < k) : L.IsDefinite k :=
  factorsThrough_takeAt_of_forall_length_lt .right h

theorem isReverseDefinite_of_forall_length_lt (h : ∀ w ∈ L, w.length < k) :
    L.IsReverseDefinite k :=
  factorsThrough_takeAt_of_forall_length_lt .left h

/-- A language is `k`-definite and reverse `k`-definite exactly when it or its complement has only
words shorter than `k`. -/
theorem isDefinite_and_isReverseDefinite_iff :
    L.IsDefinite k ∧ L.IsReverseDefinite k ↔
      (∀ w ∈ L, w.length < k) ∨ ∀ w ∈ Lᶜ, w.length < k := by
  refine ⟨fun ⟨hD, hR⟩ ↦ ?_, ?_⟩
  · have key (a b : List α) (ha : k ≤ a.length) (hb : k ≤ b.length) : a ∈ L ↔ b ∈ L := by
      have h₁ : Edge.right.takeAt k (b.take k ++ a.rtake k) = Edge.right.takeAt k a :=
        (Edge.right.takeAt_append_takeAt k _ _).trans (List.rtake_append_of_le_length ha)
      have h₂ : Edge.left.takeAt k (b.take k ++ a.rtake k) = Edge.left.takeAt k b :=
        (Edge.left.takeAt_takeAt_append k _ _).trans (List.take_append_of_le_length hb)
      exact (iff_of_eq (hD h₁.symm)).trans (iff_of_eq (hR h₂))
    by_cases h : ∃ w ∈ L, k ≤ w.length
    · obtain ⟨w₀, hw₀, hk⟩ := h
      exact .inr fun w hw ↦ lt_of_not_ge fun hwk ↦ hw ((key w w₀ hwk hk).2 hw₀)
    · exact .inl fun w hw ↦ lt_of_not_ge fun hwk ↦ h ⟨w, hw, hwk⟩
  · rintro (h | h)
    · exact ⟨isDefinite_of_forall_length_lt h, isReverseDefinite_of_forall_length_lt h⟩
    · exact ⟨compl_compl L ▸ (isDefinite_of_forall_length_lt h).compl,
        compl_compl L ▸ (isReverseDefinite_of_forall_length_lt h).compl⟩

/-- A language is *finite or cofinite* when it or its complement is finite. -/
def IsFiniteOrCofinite (L : Language α) : Prop :=
  L.Finite ∨ Lᶜ.Finite

/-- A finite or cofinite language is definite and reverse definite, over any alphabet. -/
theorem IsFiniteOrCofinite.exists_isDefinite_and_isReverseDefinite (h : L.IsFiniteOrCofinite) :
    ∃ k, L.IsDefinite k ∧ L.IsReverseDefinite k := by
  have bdd {s : Set (List α)} (hs : s.Finite) : ∃ k, ∀ w ∈ s, w.length < k :=
    let ⟨N, hN⟩ := (hs.image List.length).bddAbove
    ⟨N + 1, fun w hw ↦ Nat.lt_succ_of_le (hN ⟨w, hw, rfl⟩)⟩
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := h.imp bdd bdd
  exacts [⟨k, isDefinite_and_isReverseDefinite_iff.2 (.inl hk)⟩,
    ⟨k, isDefinite_and_isReverseDefinite_iff.2 (.inr hk)⟩]

/-- Over a finite alphabet, a language is finite or cofinite exactly when it is definite and
reverse definite. -/
theorem isFiniteOrCofinite_iff_exists_isDefinite_and_isReverseDefinite [Finite α] :
    L.IsFiniteOrCofinite ↔ ∃ k, L.IsDefinite k ∧ L.IsReverseDefinite k :=
  ⟨IsFiniteOrCofinite.exists_isDefinite_and_isReverseDefinite, fun ⟨k, h⟩ ↦
    (isDefinite_and_isReverseDefinite_iff.1 h).imp
      (fun h ↦ (List.finite_length_lt α k).subset h)
      fun h ↦ (List.finite_length_lt α k).subset h⟩

/-! ### The number of left quotients

Two left quotients of `L` are related at level `i` when they agree on the words of length at least
`i`. If `L` is `(k + 1)`-definite and not `k`-definite, each of the levels `0` to `k + 1` relates
strictly more pairs than the one before, so each has fewer classes. -/

/-- Two left quotients of `L` are related when they have the same words of length at least
`i`. -/
private def agreeFrom (L : Language α) (i : ℕ) : Setoid (Set.range L.leftQuotient) where
  r s t := ∀ x : List α, i ≤ x.length → (x ∈ (s : Language α) ↔ x ∈ (t : Language α))
  iseqv := ⟨fun _ _ _ ↦ .rfl, fun h x hx ↦ (h x hx).symm,
    fun h h' x hx ↦ (h x hx).trans (h' x hx)⟩

private lemma agreeFrom_lt (h : L.IsDefinite (k + 1)) {y y' x : List α} (hx : x.length = k)
    (hy : y ++ x ∈ L) (hy' : y' ++ x ∉ L) {i : ℕ} (hi : i ≤ k) :
    L.agreeFrom i < L.agreeFrom (i + 1) := by
  refine lt_of_le_not_ge (fun s t hst z hz ↦ hst z (by omega)) fun hge ↦ ?_
  have hst : L.agreeFrom (i + 1) ⟨_, y ++ x.rdrop i, rfl⟩ ⟨_, y' ++ x.rdrop i, rfl⟩ := by
    intro z hz
    have hlen : k + 1 ≤ (x.rdrop i ++ z).length := by simp [hx]; omega
    refine iff_of_eq (h ?_)
    simp only [Edge.takeAt_right, List.append_assoc]
    rw [List.rtake_append_of_le_length hlen, List.rtake_append_of_le_length hlen]
  have := hge hst (x.rtake i) (by simp [hx, hi])
  simp only [mem_leftQuotient, List.append_assoc, List.rdrop_append_rtake] at this
  exact hy' (this.1 hy)

/-- A language that is `(k + 1)`-definite and not `k`-definite has more than `k + 1` left
quotients. -/
theorem IsDefinite.lt_card_range_leftQuotient (h : L.IsDefinite (k + 1)) (hk : ¬ L.IsDefinite k)
    (hfin : (Set.range L.leftQuotient).Finite) :
    k + 1 < Nat.card (Set.range L.leftQuotient) := by
  have := hfin.to_subtype
  obtain ⟨a, b, hab, ha, hb⟩ :
      ∃ a b, Edge.right.takeAt k a = Edge.right.takeAt k b ∧ a ∈ L ∧ b ∉ L := by
    by_contra hcon
    push Not at hcon
    exact hk fun a b hab ↦ propext ⟨hcon a b hab, hcon b a hab.symm⟩
  have hak : k ≤ a.length := le_of_not_gt fun hlt ↦
    hb (Edge.right.eq_of_takeAt_eq_of_length_lt hab hlt ▸ ha)
  rw [Edge.takeAt_right, Edge.takeAt_right] at hab
  have hlt (i : ℕ) (hi : i ≤ k) : L.agreeFrom i < L.agreeFrom (i + 1) :=
    agreeFrom_lt h (y := a.rdrop k) (y' := b.rdrop k) (x := a.rtake k) (by simp [hak])
      (by simpa using ha) (by rw [hab]; simpa using hb) hi
  have hcard (i : ℕ) (hi : i ≤ k + 1) :
      Nat.card (Quotient (L.agreeFrom i)) + i ≤ Nat.card (Quotient (L.agreeFrom 0)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have : Nat.card (Quotient (L.agreeFrom (i + 1))) < Nat.card (Quotient (L.agreeFrom i)) :=
        Setoid.card_quotient_strictAnti (hlt i (by omega))
      have := ih (by omega)
      omega
  have h₀ : Nat.card (Quotient (L.agreeFrom 0)) ≤ Nat.card (Set.range L.leftQuotient) :=
    Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  have := hcard (k + 1) le_rfl
  have : Nonempty (Quotient (L.agreeFrom (k + 1))) := ⟨Quotient.mk _ ⟨_, [], rfl⟩⟩
  have : 0 < Nat.card (Quotient (L.agreeFrom (k + 1))) := Nat.card_pos
  omega

/-- A definite language with `n` left quotients is `(n - 1)`-definite. -/
theorem IsDefinite.pred_card_range_leftQuotient (h : L.IsDefinite k)
    (hfin : (Set.range L.leftQuotient).Finite) :
    L.IsDefinite (Nat.card (Set.range L.leftQuotient) - 1) := by
  induction k with
  | zero => exact h.mono (Nat.zero_le _)
  | succ k ih =>
    by_cases hk : L.IsDefinite k
    · exact ih hk
    · exact h.mono (Nat.le_sub_one_of_lt (h.lt_card_range_leftQuotient hk hfin))

end Language

/-- An automaton accepting a language that is `(k + 1)`-definite and not `k`-definite has more
than `k + 1` states. -/
theorem DFA.lt_card_of_isDefinite {α σ : Type*} [Finite σ] (M : DFA α σ) {k : ℕ}
    (h : M.accepts.IsDefinite (k + 1)) (hk : ¬ M.accepts.IsDefinite k) : k + 1 < Nat.card σ := by
  have hsub : Set.range M.accepts.leftQuotient ⊆ Set.range M.acceptsFrom := by
    rw [Language.leftQuotient_accepts]
    exact Set.range_comp_subset_range _ _
  exact (h.lt_card_range_leftQuotient hk ((Set.finite_range _).subset hsub)).trans_le
    ((Nat.card_mono (Set.finite_range _) hsub).trans (Finite.card_range_le _))
