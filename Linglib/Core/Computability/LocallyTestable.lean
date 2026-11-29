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

A language is *locally `k`-testable* when membership of a word depends only on its prefix and
suffix of length `k - 1` and on the set of its factors of length `k`. Over all `k` these are the
locally testable events of McNaughton and Papert.

## Main definitions

* `List.kTestVector k w`: the prefix of `w` of length `k - 1`, the set of its factors of length
  `k`, and its suffix of length `k - 1`.
* `Language.IsLocallyTestable`: words with the same `List.kTestVector k` are both in the language
  or both outside it.

## Main results

* `List.kTestVector_append_congr`: words with the same `k`-test vectors have concatenations with
  the same `k`-test vector.
* `Language.IsLocallyTestable.isStarFree`: over a finite alphabet, locally testable languages are
  star-free, and with them the generalized definite and the finite or cofinite languages.
* `Language.IsLocallyTestable.leftQuotient`, `Language.IsLocallyTestable.rightQuotient`,
  `Language.IsLocallyTestable.preimage_map`: closure under quotients and under inverse images of
  letter-to-letter maps.
* `Language.isStarFree_setOf_infix`: the words containing a given factor form a star-free
  language, over any alphabet.

## Implementation notes

The name is McNaughton and Papert's, the convention Pin's. McNaughton and Papert take the two ends
at length `k` and only the interior factors, and leave words shorter than `k` unconstrained. Here
the ends have length `k - 1` and every factor counts, so that a factor crossing the seam of a
concatenation lies in the suffix of one word followed by the prefix of the other.

## References

* [mcnaughton-papert-1971]
* [pin-mfa]
-/

@[expose] public section

namespace List

variable {α β : Type*} {k : ℕ} {u u' v v' : List α}

/-- The *`k`-test vector* of `w` is its prefix of length `k - 1`, the set of its factors of length
`k`, and its suffix of length `k - 1`. -/
def kTestVector (k : ℕ) (w : List α) : List α × Set (List α) × List α :=
  (Edge.left.takeAt (k - 1) w, {f | f <:+: w ∧ f.length = k}, Edge.right.takeAt (k - 1) w)

/-- A factor of `u ++ v` is a factor of `u` or `v`, or crosses the seam in the suffix of `u`
followed by the prefix of `v`, each of length at most `k - 1`, so words with the same `k`-test
vectors share it. -/
private theorem infix_append_of_kTestVector_eq (hu : u.kTestVector k = u'.kTestVector k)
    (hv : v.kTestVector k = v'.kTestVector k) {f : List α} (hf : f <:+: u ++ v)
    (hk : f.length = k) : f <:+: u' ++ v' := by
  simp only [kTestVector, Prod.mk.injEq, Edge.takeAt_left, Edge.takeAt_right, Set.ext_iff,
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
  exact ⟨(Edge.takeAt_append_congr _ hu'.1 _).trans (Edge.takeAt_append_congr_right _ hv'.1 _),
    Set.ext fun f ↦ and_congr_left fun hk ↦ ⟨fun hf ↦ infix_append_of_kTestVector_eq hu hv hf hk,
      fun hf ↦ infix_append_of_kTestVector_eq hu.symm hv.symm hf hk⟩,
    (Edge.takeAt_append_congr _ hu'.2.2 _).trans (Edge.takeAt_append_congr_right _ hv'.2.2 _)⟩

theorem kTestVector_map (g : α → β) (w : List α) :
    (w.map g).kTestVector k =
      Prod.map (map g) (Prod.map (Set.image (map g)) (map g)) (w.kTestVector k) := by
  ext <;> simp [kTestVector, Edge.takeAt_map, infix_map_iff]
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
  simp only [kTestVector, Nat.add_sub_cancel, Prod.mk.injEq, Edge.takeAt_left, Edge.takeAt_right,
    Set.ext_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun f ↦ and_congr_left fun hf ↦ ⟨fun h ↦ ?_, fun h ↦ h.trans ?_⟩, ?_⟩
  · rw [hl, take_append_of_le_length ((Nat.le_succ n).trans (hlen _))]
  · rw [hl, hr, infix_append_append_iff (by have := hlen n; omega), ← hr, ← hl] at h
    exact h.elim id id
  · rw [hl (n + 1)]
    exact (prefix_append _ _).isInfix
  · rw [hr, rtake_append_of_le_length ((Nat.le_succ n).trans (hlen _))]

theorem finite_range_kTestVector [Finite α] (k : ℕ) :
    (Set.range (kTestVector (α := α) k)).Finite :=
  ((Edge.finite_range_takeAt .left (k - 1)).prod <| (List.finite_length_eq α k).finite_subsets.prod
    (Edge.finite_range_takeAt .right (k - 1))).subset <| Set.range_subset_iff.2 fun w ↦
      ⟨⟨w, rfl⟩, fun _ hf ↦ hf.2, ⟨w, rfl⟩⟩

end List

namespace Language

variable {α β : Type*} {L M : Language α} {k : ℕ}

/-- A language is *locally `k`-testable* when two words with the same `k`-test vector, that is the
same prefix and suffix of length `k - 1` and the same factors of length `k`, are both in it or
both outside it. -/
def IsLocallyTestable (L : Language α) (k : ℕ) : Prop :=
  ∀ ⦃a b : List α⦄, a.kTestVector k = b.kTestVector k → (a ∈ L ↔ b ∈ L)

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
