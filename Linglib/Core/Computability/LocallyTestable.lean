/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.Definite
public import Linglib.Core.Computability.StarFree
public import Linglib.Core.Data.List.Infix
public import Mathlib.Data.Fintype.Powerset

/-!
# Locally testable languages

The *`k`-test vector* of a word is its prefix of length `k - 1`, the set of its factors of length
`k`, and its suffix of length `k - 1`. Having the same `k`-test vector is a congruence of the free
monoid, of finite index over a finite alphabet, and a language is *locally `k`-testable* when it is
a union of classes of this congruence: two words with the same `k`-test vector are both in the
language or both outside it.

The congruences refine one another as `k` grows, so the locally `k`-testable languages grow with
`k`. A window of length `k` never spans a whole copy of a word `x` of length at least `k - 1`, so
the congruence cannot tell `x ++ s ++ x ++ s ++ x` from `x ++ s ++ x`, nor `x ++ s ++ x ++ t ++ x`
from `x ++ t ++ x ++ s ++ x`. A locally testable language therefore cannot count the occurrences
of a letter: the words with exactly one occurrence of a given letter are not locally `k`-testable
for any `k`.

## Main definitions

* `List.kTestVector k w`: the prefix of `w` of length `k - 1`, the set of its factors of length
  `k`, and its suffix of length `k - 1`.
* `kTestCon α k`: the congruence relating words with the same `List.kTestVector k`.
* `Language.IsLocallyTestable`: words with the same `List.kTestVector k` are both in the language
  or both outside it.

## Main results

* `List.kTestVector_append_congr`: words with the same `k`-test vectors have concatenations with
  the same `k`-test vector.
* `kTestCon_antitone`: words with the same `k`-test vector have the same `j`-test vector for
  `j ≤ k`.
* `List.kTestVector_local_idem`, `List.kTestVector_local_comm`: for `x` of length at least `k - 1`,
  the words `x ++ s ++ x ++ s ++ x` and `x ++ s ++ x` have the same `k`-test vector, and so do
  `x ++ s ++ x ++ t ++ x` and `x ++ t ++ x ++ s ++ x`.
* `Language.isLocallyTestable_iff_mem_languages`: the locally `k`-testable languages are those
  saturated by `kTestCon α k`.
* `Language.IsLocallyTestable.mono`: a locally `k`-testable language is locally `k'`-testable for
  `k ≤ k'`.
* `Language.IsLocallyTestable.isStarFree`: over a finite alphabet, locally testable languages are
  star-free, and with them the generalized definite and the finite or cofinite languages.
* `Language.IsLocallyTestable.leftQuotient`, `Language.IsLocallyTestable.rightQuotient`,
  `Language.IsLocallyTestable.preimage_map`: closure under quotients and under inverse images of
  letter-to-letter maps.
* `Language.not_isLocallyTestable_setOf_count_eq_one`: over an alphabet with two letters, the
  words with exactly one occurrence of a given letter are not locally `k`-testable.
* `Language.isStarFree_setOf_infix`: the words containing a given factor form a star-free
  language, over any alphabet.

## Implementation notes

The name is McNaughton and Papert's, the convention Pin's. McNaughton and Papert take the two ends
at length `k` and only the interior factors, and leave words shorter than `k` unconstrained. Here
the ends have length `k - 1` and every factor counts, so that a factor crossing the seam of a
concatenation lies in the suffix of one word followed by the prefix of the other, and so that a
word shorter than `k` is alone in its class, which is what makes the classes grow with `k`.

## References

* [mcnaughton-papert-1971]
* [pin-mfa]
-/

@[expose] public section

namespace List

variable {α β : Type*} {k k' : ℕ} {u u' v v' x : List α}

/-- The *`k`-test vector* of `w` is its prefix of length `k - 1`, the set of its factors of length
`k`, and its suffix of length `k - 1`. -/
def kTestVector (k : ℕ) (w : List α) : List α × Set (List α) × List α :=
  (w.take (k - 1), {f | f <:+: w ∧ f.length = k}, w.rtake (k - 1))

/-- A factor of `u ++ v` is a factor of `u` or `v`, or crosses the seam in the suffix of `u`
followed by the prefix of `v`, each of length at most `k - 1`, so words with the same `k`-test
vectors share it. -/
private theorem infix_append_of_kTestVector_eq (hu : u.kTestVector k = u'.kTestVector k)
    (hv : v.kTestVector k = v'.kTestVector k) {f : List α} (hf : f <:+: u ++ v)
    (hk : f.length = k) : f <:+: u' ++ v' := by
  simp only [kTestVector, Prod.mk.injEq, Set.ext_iff,
    Set.mem_ofPred_eq] at hu hv
  obtain ⟨-, huf, hur⟩ := hu
  obtain ⟨hvl, hvf, -⟩ := hv
  rcases infix_append_iff_ne_nil.1 hf with h | h | ⟨l₁, l₂, h₁, h₂, rfl, h₃, h₄⟩
  · exact ((huf f).1 ⟨h, hk⟩).1.trans (prefix_append _ _).isInfix
  · exact ((hvf f).1 ⟨h, hk⟩).1.trans (suffix_append _ _).isInfix
  · have := length_pos_iff.2 h₁
    have := length_pos_iff.2 h₂
    rw [length_append] at hk
    exact infix_append_iff.2 (.inr (.inr ⟨l₁, l₂, rfl,
      (suffix_rtake_iff.1 (hur ▸ suffix_rtake_iff.2 ⟨h₃, by omega⟩)).1,
      (prefix_take_iff.1 (hvl ▸ prefix_take_iff.2 ⟨h₄, by omega⟩)).1⟩))

/-- Words with the same `k`-test vectors have concatenations with the same `k`-test vector. -/
theorem kTestVector_append_congr (hu : u.kTestVector k = u'.kTestVector k)
    (hv : v.kTestVector k = v'.kTestVector k) :
    (u ++ v).kTestVector k = (u' ++ v').kTestVector k := by
  have hu' := hu
  have hv' := hv
  simp only [kTestVector, Prod.mk.injEq] at hu' hv' ⊢
  exact ⟨take_append_congr hu'.1 hv'.1,
    Set.ext fun f ↦ and_congr_left fun hk ↦ ⟨fun hf ↦ infix_append_of_kTestVector_eq hu hv hf hk,
      fun hf ↦ infix_append_of_kTestVector_eq hu.symm hv.symm hf hk⟩,
    rtake_append_congr hu'.2.2 hv'.2.2⟩

theorem kTestVector_map (g : α → β) (w : List α) :
    (w.map g).kTestVector k =
      Prod.map (map g) (Prod.map (Set.image (map g)) (map g)) (w.kTestVector k) := by
  ext <;> simp [kTestVector, rtake, map_take, map_drop, infix_map_iff]
  grind

theorem kTestVector_flatten_replicate_succ (k : ℕ) (w : List α) :
    (replicate (k + 1) w).flatten.kTestVector k = (replicate k w).flatten.kTestVector k := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  obtain _ | n := k
  · simp [kTestVector, Set.ext_iff]
  have hlen (m : ℕ) : m ≤ (replicate m w).flatten.length := by
    simpa using Nat.le_mul_of_pos_right m (length_pos_iff.mpr hw)
  have hl (m : ℕ) : (replicate (m + 1) w).flatten = (replicate m w).flatten ++ w := by
    rw [replicate_succ', flatten_append, flatten_singleton]
  have hr (m : ℕ) : (replicate (m + 1) w).flatten = w ++ (replicate m w).flatten := by
    rw [replicate_succ, flatten_cons]
  simp only [kTestVector, Nat.add_sub_cancel, Prod.mk.injEq,
    Set.ext_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun f ↦ and_congr_left fun hf ↦ ⟨fun h ↦ ?_, fun h ↦ h.trans ?_⟩, ?_⟩
  · rw [hl, take_append_of_le_length ((Nat.le_succ n).trans (hlen _))]
  · rw [hl, hr, infix_append_append_iff (by have := hlen n; omega), ← hr, ← hl] at h
    exact h.elim id id
  · rw [hl (n + 1)]
    exact (prefix_append _ _).isInfix
  · rw [hr, rtake_append_of_le_length ((Nat.le_succ n).trans (hlen _))]

/-- A factor of length `k` extends to one of length `k + 1` unless the word has length `k`, and
then the factor is the whole word and its prefix of length `k`. -/
private theorem infix_of_kTestVector_succ_eq (h : u.kTestVector (k + 1) = v.kTestVector (k + 1))
    {f : List α} (hf : f <:+: u) (hk : f.length = k) : f <:+: v := by
  simp only [kTestVector, Nat.add_sub_cancel, Prod.mk.injEq, Set.ext_iff, Set.mem_ofPred_eq] at h
  obtain ⟨hl, hF, -⟩ := h
  rcases le_or_gt (k + 1) u.length with hu | hu
  · obtain ⟨g, hg, hgk, hfg⟩ := exists_infix_length_eq hf (by omega) hu
    exact hfg.trans ((hF g).1 ⟨hg, hgk⟩).1
  · obtain rfl : f = u := hf.eq_of_length_le (by omega)
    rw [take_of_length_le hk.le] at hl
    exact (hl ▸ take_prefix k v).isInfix

/-- Words with the same `k'`-test vector have the same `k`-test vector for `k ≤ k'`. -/
theorem kTestVector_eq_kTestVector_of_le (h : u.kTestVector k' = v.kTestVector k') (hk : k ≤ k') :
    u.kTestVector k = v.kTestVector k := by
  induction k', hk using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    refine ih ?_
    have h' := h
    simp only [kTestVector, Nat.add_sub_cancel, Prod.mk.injEq] at h' ⊢
    exact ⟨take_eq_take_of_le h'.1 (Nat.sub_le n 1), Set.ext fun f ↦ and_congr_left fun hf ↦
      ⟨fun hu ↦ infix_of_kTestVector_succ_eq h hu hf,
        fun hv ↦ infix_of_kTestVector_succ_eq h.symm hv hf⟩,
      rtake_eq_rtake_of_le h'.2.2 (Nat.sub_le n 1)⟩

/-- Around a block `x` of length at least `k - 1` the `k`-test vector splits: the factors of
`u ++ x ++ v` of length `k` are those of `u ++ x` and those of `x ++ v`. -/
theorem kTestVector_append_append (hx : k ≤ x.length + 1) (u v : List α) :
    (u ++ x ++ v).kTestVector k = ((u ++ x).take (k - 1),
      {f | (f <:+: u ++ x ∨ f <:+: x ++ v) ∧ f.length = k}, (x ++ v).rtake (k - 1)) := by
  refine Prod.ext (take_append_of_le_length (by simp; omega)) (Prod.ext
    (Set.ext fun f ↦ and_congr_left fun hf ↦ infix_append_append_iff (by omega)) ?_)
  simp only [kTestVector, append_assoc]
  exact rtake_append_of_le_length (by simp; omega)

/-- Between copies of a word `x` of length at least `k - 1`, repeating `s` does not change the
`k`-test vector. -/
theorem kTestVector_local_idem (hx : k ≤ x.length + 1) (s : List α) :
    (x ++ s ++ x ++ s ++ x).kTestVector k = (x ++ s ++ x).kTestVector k := by
  rw [show x ++ s ++ x ++ s ++ x = x ++ s ++ x ++ (s ++ x) by simp, kTestVector_append_append hx]
  simp [kTestVector, append_assoc]

/-- Between copies of a word `x` of length at least `k - 1`, exchanging `s` and `t` does not
change the `k`-test vector. -/
theorem kTestVector_local_comm (hx : k ≤ x.length + 1) (s t : List α) :
    (x ++ s ++ x ++ t ++ x).kTestVector k = (x ++ t ++ x ++ s ++ x).kTestVector k := by
  rw [show x ++ s ++ x ++ t ++ x = x ++ s ++ x ++ (t ++ x) by simp,
    show x ++ t ++ x ++ s ++ x = x ++ t ++ x ++ (s ++ x) by simp,
    kTestVector_append_append hx, kTestVector_append_append hx]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [append_assoc]
    rw [take_append_of_le_length (by omega), take_append_of_le_length (by omega)]
  · simp only [append_assoc, or_comm]
  · simp only [← append_assoc]
    rw [rtake_append_of_le_length (by omega), rtake_append_of_le_length (by omega)]

theorem finite_range_kTestVector [Finite α] (k : ℕ) :
    (Set.range (kTestVector (α := α) k)).Finite :=
  ((finite_range_take (k - 1)).prod <| (List.finite_length_eq α k).finite_subsets.prod
    (finite_range_rtake (k - 1))).subset <| Set.range_subset_iff.2 fun w ↦
      ⟨⟨w, rfl⟩, fun _ hf ↦ hf.2, ⟨w, rfl⟩⟩

end List

variable (α : Type*) in
/-- The *`k`-test congruence* relates two words with the same `k`-test vector. -/
def kTestCon (k : ℕ) : Con (FreeMonoid α) where
  toSetoid := Setoid.ker fun u : FreeMonoid α ↦ u.toList.kTestVector k
  mul' h₁ h₂ := List.kTestVector_append_congr h₁ h₂

@[simp] theorem kTestCon_iff {α : Type*} {k : ℕ} {u v : FreeMonoid α} :
    kTestCon α k u v ↔ u.toList.kTestVector k = v.toList.kTestVector k :=
  .rfl

/-- The `k`-test congruences refine one another as `k` grows. -/
theorem kTestCon_antitone {α : Type*} : Antitone (kTestCon α) := fun _ _ hk _ _ e ↦
  List.kTestVector_eq_kTestVector_of_le e hk

namespace Language

variable {α β : Type*} {L M : Language α} {k k' : ℕ}

/-- A language is *locally `k`-testable* when two words with the same `k`-test vector, that is the
same prefix and suffix of length `k - 1` and the same factors of length `k`, are both in it or
both outside it. -/
def IsLocallyTestable (L : Language α) (k : ℕ) : Prop :=
  ∀ ⦃a b : List α⦄, a.kTestVector k = b.kTestVector k → (a ∈ L ↔ b ∈ L)

/-- The locally `k`-testable languages are those the `k`-test congruence saturates. -/
theorem isLocallyTestable_iff_mem_languages :
    L.IsLocallyTestable k ↔ L ∈ (kTestCon α k).languages :=
  Con.mem_languages_iff_forall.trans
    ⟨fun h _ _ e ↦ h (u := .ofList _) (v := .ofList _) e, fun h _ _ e ↦ h e⟩ |>.symm

theorem IsLocallyTestable.mono (h : L.IsLocallyTestable k) (hk : k ≤ k') :
    L.IsLocallyTestable k' :=
  fun _ _ e ↦ h (List.kTestVector_eq_kTestVector_of_le e hk)

protected theorem IsLocallyTestable.compl (h : L.IsLocallyTestable k) : Lᶜ.IsLocallyTestable k :=
  fun _ _ e ↦ not_congr (h e)

theorem IsLocallyTestable.of_compl (h : Lᶜ.IsLocallyTestable k) : L.IsLocallyTestable k :=
  compl_compl L ▸ h.compl

@[simp] theorem isLocallyTestable_compl : Lᶜ.IsLocallyTestable k ↔ L.IsLocallyTestable k :=
  ⟨.of_compl, .compl⟩

theorem IsLocallyTestable.inf (hL : L.IsLocallyTestable k) (hM : M.IsLocallyTestable k) :
    (L ⊓ M).IsLocallyTestable k :=
  fun _ _ e ↦ and_congr (hL e) (hM e)

theorem IsLocallyTestable.sup (hL : L.IsLocallyTestable k) (hM : M.IsLocallyTestable k) :
    (L ⊔ M).IsLocallyTestable k :=
  fun _ _ e ↦ or_congr (hL e) (hM e)

theorem isLocallyTestable_setOf_factors (k : ℕ) (P : Set (Set (List α))) :
    IsLocallyTestable {w | {f | f <:+: w ∧ f.length = k} ∈ P} k :=
  fun _ _ e ↦ (congrArg (fun p ↦ p.2.1 ∈ P) e).to_iff

theorem IsLocallyTestable.leftQuotient (h : L.IsLocallyTestable k) (u : List α) :
    (L.leftQuotient u).IsLocallyTestable k :=
  fun _ _ e ↦ h (List.kTestVector_append_congr rfl e)

theorem IsLocallyTestable.rightQuotient (h : L.IsLocallyTestable k) (u : List α) :
    (L.rightQuotient u).IsLocallyTestable k :=
  fun _ _ e ↦ h (List.kTestVector_append_congr e rfl)

/-- Locally testable languages are closed under inverse images of letter-to-letter maps. -/
theorem IsLocallyTestable.preimage_map {L : Language β} (h : L.IsLocallyTestable k) (g : α → β) :
    IsLocallyTestable (List.map g ⁻¹' L) k :=
  fun _ _ e ↦ h (by rw [List.kTestVector_map, List.kTestVector_map, e])

/-- Over a finite alphabet locally testable languages are star-free. -/
theorem IsLocallyTestable.isStarFree [Finite α] (h : L.IsLocallyTestable k) : L.IsStarFree :=
  .of_factorsThrough h (fun _ _ _ _ ↦ List.kTestVector_append_congr)
    (List.finite_range_kTestVector k) (List.kTestVector_flatten_replicate_succ k)

theorem IsLocallyTestable.isRegular [Finite α] (h : L.IsLocallyTestable k) : L.IsRegular :=
  h.isStarFree.isRegular

/-- Over an alphabet with two letters, the words with exactly one occurrence of a given letter
are not locally `k`-testable for any `k`. -/
theorem not_isLocallyTestable_setOf_count_eq_one [DecidableEq α] {a b : α} (hab : a ≠ b) (k : ℕ) :
    ¬ IsLocallyTestable {w | w.count b = 1} k := fun h ↦ by
  have := h (List.kTestVector_local_idem (x := List.replicate k a) (by simp) [b])
  change List.count b _ = 1 ↔ List.count b _ = 1 at this
  simp [List.count_replicate, hab] at this

/-! ### Generalized definite languages -/

theorem IsGeneralizedDefinite.toIsLocallyTestable (h : L.IsGeneralizedDefinite k) :
    L.IsLocallyTestable (k + 1) :=
  fun _ _ e ↦ h (congrArg Prod.fst e) (congrArg (·.2.2) e)

section Finite

variable [Finite α]

/-- Over a finite alphabet generalized definite languages are star-free. -/
theorem IsGeneralizedDefinite.isStarFree (h : L.IsGeneralizedDefinite k) : L.IsStarFree :=
  h.toIsLocallyTestable.isStarFree

theorem IsDefinite.isStarFree (h : L.IsDefinite k) : L.IsStarFree :=
  h.toIsGeneralizedDefinite.isStarFree

theorem IsReverseDefinite.isStarFree (h : L.IsReverseDefinite k) : L.IsStarFree :=
  h.toIsGeneralizedDefinite.isStarFree

/-- Over a finite alphabet finite and cofinite languages are star-free. -/
theorem IsFiniteOrCofinite.isStarFree (h : L.IsFiniteOrCofinite) : L.IsStarFree :=
  let ⟨_, hD, _⟩ := h.exists_isDefinite_and_isReverseDefinite
  hD.isStarFree

end Finite

/-! ### Containing a factor -/

theorem isLocallyTestable_setOf_infix (c : List α) :
    IsLocallyTestable {w | c <:+: w} c.length := by
  simpa using isLocallyTestable_setOf_factors c.length {S | c ∈ S}

/-- The positions of `c` that hold the letter `a`. Recording them for each letter of a word
collapses any alphabet onto a finite one without losing the occurrences of `c`. -/
private def occ (c : List α) (a : α) : Set (Fin c.length) := {i | c[i] = a}

private theorem eq_of_map_occ_eq {c m : List α} (h : m.map (occ c) = c.map (occ c)) : m = c := by
  refine List.ext_getElem (by simpa using congrArg List.length h) fun i h₁ h₂ ↦ ?_
  have hi : occ c m[i] = occ c c[i] := by simpa [h₁, h₂] using congrArg (·[i]?) h
  exact ((Set.ext_iff.mp hi ⟨i, h₂⟩).mpr rfl).symm

private theorem infix_iff_map_occ (c x : List α) :
    c <:+: x ↔ c.map (occ c) <:+: x.map (occ c) := by
  refine ⟨fun h ↦ h.map _, fun ⟨s, t, hst⟩ ↦ ?_⟩
  obtain ⟨l, q, rfl, hl, -⟩ := List.map_eq_append_iff.mp hst.symm
  obtain ⟨p, m, rfl, -, hm⟩ := List.map_eq_append_iff.mp hl
  exact eq_of_map_occ_eq hm ▸ ⟨p, q, rfl⟩

/-- The words containing `c` as a factor form a star-free language over any alphabet, finite or
not. -/
theorem isStarFree_setOf_infix (c : List α) : IsStarFree {w | c <:+: w} := by
  convert (isLocallyTestable_setOf_infix (c.map (occ c))).isStarFree.comap
    (FreeMonoid.map (occ c)) using 1
  ext w
  exact infix_iff_map_occ c w

end Language
