/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Finite.List
public import Linglib.Core.Computability.StarFree

/-!
# Piecewise testable languages

A language is *piecewise `k`-testable* when membership of a word depends only on the set of its
subsequences of length at most `k`. These are the piecewise testable events of Simon. Having the
same subsequences of length at most `k` is a congruence of the free monoid, and the piecewise
`k`-testable languages are those it saturates, so they form a Boolean algebra closed under
quotients by words.

## Main definitions

* `subseqSet k w`: the subsequences of `w` of length at most `k`.
* `subseqCon α k`: Simon's congruence, relating words with the same `subseqSet k`.
* `Language.IsPiecewiseTestable`: words with the same `subseqSet k` are both in the language or
  both outside it.

## Main results

* `subseqSet_append_congr`: words with the same subsequences of length at most `k` still have the
  same ones after concatenation.
* `subseqSet_flatten_replicate_succ`: `k + 1` copies of a word have the same subsequences of
  length at most `k` as `k` copies.
* `isAperiodic_subseqCon`: the quotient by `subseqCon α k` is aperiodic, and finite over a finite
  alphabet.
* `Language.isPiecewiseTestable_iff_mem_languages`: the piecewise `k`-testable languages are those
  saturated by `subseqCon α k`.
* `Language.IsPiecewiseTestable.isStarFree`: over a finite alphabet, piecewise testable languages
  are star-free.

## References

* [simon-1975]
-/

@[expose] public section

open List

variable {α : Type*}

/-- The subsequences of `w` of length at most `k`. The bound is at most `k`, not exactly `k`, so
that words shorter than `k` stay distinguishable. -/
def subseqSet (k : ℕ) (w : List α) : Set (List α) :=
  { s | s <+ w ∧ s.length ≤ k }

@[simp] lemma mem_subseqSet {k : ℕ} {s w : List α} :
    s ∈ subseqSet k w ↔ s <+ w ∧ s.length ≤ k :=
  Iff.rfl

lemma subseqSet_eq_iff {k : ℕ} {w₁ w₂ : List α}
    (heq : subseqSet k w₁ = subseqSet k w₂) {s : List α} (hlen : s.length ≤ k) :
    s <+ w₁ ↔ s <+ w₂ := by
  simpa [hlen] using Set.ext_iff.mp heq s

/-- Sharing `subseqSet k` is preserved by concatenation, since a subsequence of `u ++ v` splits
as a subsequence of `u` followed by one of `v`. -/
theorem subseqSet_append_congr {k : ℕ} {u₁ u₂ v₁ v₂ : List α}
    (hu : subseqSet k u₁ = subseqSet k u₂) (hv : subseqSet k v₁ = subseqSet k v₂) :
    subseqSet k (u₁ ++ v₁) = subseqSet k (u₂ ++ v₂) := by
  have aux : ∀ {u₁ u₂ v₁ v₂ : List α}, subseqSet k u₁ = subseqSet k u₂ →
      subseqSet k v₁ = subseqSet k v₂ →
      subseqSet k (u₁ ++ v₁) ⊆ subseqSet k (u₂ ++ v₂) := by
    rintro u₁ u₂ v₁ v₂ hu hv s ⟨hsub, hlen⟩
    obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := sublist_append_iff.mp hsub
    rw [length_append] at hlen
    exact ⟨((subseqSet_eq_iff hu (by omega)).mp h₁).append
      ((subseqSet_eq_iff hv (by omega)).mp h₂), by simp [length_append]; omega⟩
  exact Set.Subset.antisymm (aux hu hv) (aux hu.symm hv.symm)

theorem List.sublist_flatten_replicate_of_length_le {w : List α} :
    ∀ {m : ℕ} {s : List α}, s.length ≤ m → s <+ (replicate (m + 1) w).flatten →
      s <+ (replicate m w).flatten
  | 0, s, hs, _ => by simp [length_eq_zero_iff.mp (Nat.le_zero.mp hs)]
  | m + 1, s, hs, h => by
    rw [replicate_succ, flatten_cons] at h ⊢
    obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := sublist_append_iff.mp h
    rcases s₁ with _ | ⟨a, s₁⟩
    · exact h₂
    · exact h₁.append (sublist_flatten_replicate_of_length_le
        (by simp only [length_append, length_cons] at hs; omega) h₂)

/-- `k + 1` copies of a word have the same subsequences of length at most `k` as `k` copies. -/
theorem subseqSet_flatten_replicate_succ (k : ℕ) (w : List α) :
    subseqSet k (replicate (k + 1) w).flatten = subseqSet k (replicate k w).flatten :=
  Set.ext fun _ ↦ ⟨fun h ↦ ⟨sublist_flatten_replicate_of_length_le h.2 h.1, h.2⟩,
    fun h ↦ ⟨h.1.trans (by simp [replicate_succ]), h.2⟩⟩

theorem finite_subseqSet (k : ℕ) (w : List α) : (subseqSet k w).Finite :=
  (List.finite_toSet w.sublists).subset fun _ hs ↦ List.mem_sublists.mpr hs.1

theorem finite_range_subseqSet [Finite α] (k : ℕ) :
    (Set.range (subseqSet (α := α) k)).Finite :=
  ((List.finite_length_le α k).finite_subsets).subset
    (by rintro _ ⟨w, rfl⟩; exact fun s hs ↦ hs.2)

variable (α) in
/-- *Simon's congruence* relates two words with the same subsequences of length at most `k`. -/
def subseqCon (k : ℕ) : Con (FreeMonoid α) where
  toSetoid := Setoid.ker fun u : FreeMonoid α ↦ subseqSet k u.toList
  mul' h₁ h₂ := subseqSet_append_congr h₁ h₂

@[simp] theorem subseqCon_iff {k : ℕ} {u v : FreeMonoid α} :
    subseqCon α k u v ↔ subseqSet k u.toList = subseqSet k v.toList :=
  .rfl

/-- Simon's congruences refine one another as the bound grows. -/
instance [Finite α] {k : ℕ} : Finite (subseqCon α k).Quotient :=
  have : Finite (Set.range fun u : FreeMonoid α ↦ subseqSet k u.toList) :=
    ((finite_range_subseqSet k).subset
      (Set.range_comp_subset_range FreeMonoid.toList _)).to_subtype
  .of_equiv _ (Setoid.quotientKerEquivRange fun u : FreeMonoid α ↦ subseqSet k u.toList).symm

theorem isAperiodic_subseqCon {k : ℕ} : Monoid.IsAperiodic (subseqCon α k).Quotient :=
  fun x ↦ ⟨k, by
    induction x using Con.induction_on with
    | H w =>
      change (subseqCon α k).mk' w ^ (k + 1) = (subseqCon α k).mk' w ^ k
      rw [← map_pow, ← map_pow]
      refine (Con.eq _).2 (subseqCon_iff.2 ?_)
      simpa [FreeMonoid.toList_pow] using subseqSet_flatten_replicate_succ k w.toList⟩

theorem subseqCon_antitone : Antitone (subseqCon α) := fun _ _ hk _ _ e ↦
  Set.ext fun _ ↦ and_congr_left fun hs ↦ subseqSet_eq_iff e (hs.trans hk)

namespace Language

/-- A language is *piecewise `k`-testable* when two words with the same set `subseqSet k` of
subsequences of length at most `k` are both in it or both outside it. -/
def IsPiecewiseTestable (L : Language α) (k : ℕ) : Prop :=
  ∀ ⦃a b : List α⦄, subseqSet k a = subseqSet k b → (a ∈ L ↔ b ∈ L)

variable {L M : Language α} {k : ℕ}

/-- The piecewise `k`-testable languages are those Simon's congruence saturates. -/
theorem isPiecewiseTestable_iff_mem_languages :
    L.IsPiecewiseTestable k ↔ L ∈ (subseqCon α k).languages :=
  Con.mem_languages_iff_forall.trans
    ⟨fun h _ _ e ↦ h (u := .ofList _) (v := .ofList _) e, fun h _ _ e ↦ h e⟩ |>.symm

theorem IsPiecewiseTestable.mono {k' : ℕ} (h : L.IsPiecewiseTestable k) (hk : k ≤ k') :
    L.IsPiecewiseTestable k' :=
  isPiecewiseTestable_iff_mem_languages.2 <|
    Con.languages_antitone (subseqCon_antitone hk) (isPiecewiseTestable_iff_mem_languages.1 h)

theorem IsPiecewiseTestable.leftQuotient (h : L.IsPiecewiseTestable k) (u : List α) :
    (L.leftQuotient u).IsPiecewiseTestable k :=
  isPiecewiseTestable_iff_mem_languages.2 <|
    Con.leftQuotient_mem_languages (isPiecewiseTestable_iff_mem_languages.1 h) u

theorem IsPiecewiseTestable.rightQuotient (h : L.IsPiecewiseTestable k) (u : List α) :
    (L.rightQuotient u).IsPiecewiseTestable k :=
  isPiecewiseTestable_iff_mem_languages.2 <|
    Con.rightQuotient_mem_languages (isPiecewiseTestable_iff_mem_languages.1 h) u

protected theorem IsPiecewiseTestable.compl (h : L.IsPiecewiseTestable k) :
    Lᶜ.IsPiecewiseTestable k :=
  fun _ _ e ↦ not_congr (h e)

theorem IsPiecewiseTestable.of_compl (h : Lᶜ.IsPiecewiseTestable k) : L.IsPiecewiseTestable k :=
  compl_compl L ▸ h.compl

@[simp] theorem isPiecewiseTestable_compl :
    Lᶜ.IsPiecewiseTestable k ↔ L.IsPiecewiseTestable k :=
  ⟨.of_compl, .compl⟩

theorem IsPiecewiseTestable.inf (hL : L.IsPiecewiseTestable k)
    (hM : M.IsPiecewiseTestable k) : (L ⊓ M).IsPiecewiseTestable k :=
  fun _ _ e ↦ and_congr (hL e) (hM e)

theorem IsPiecewiseTestable.sup (hL : L.IsPiecewiseTestable k)
    (hM : M.IsPiecewiseTestable k) : (L ⊔ M).IsPiecewiseTestable k :=
  fun _ _ e ↦ or_congr (hL e) (hM e)

theorem IsPiecewiseTestable.iSup {ι : Sort*} {f : ι → Language α}
    (h : ∀ i, (f i).IsPiecewiseTestable k) : (⨆ i, f i).IsPiecewiseTestable k :=
  fun _ _ e ↦ by simp only [mem_iSup]; exact exists_congr fun i ↦ h i e

/-- Over a finite alphabet piecewise testable languages are star-free. -/
theorem IsPiecewiseTestable.isStarFree [Finite α] (h : L.IsPiecewiseTestable k) : L.IsStarFree :=
  Con.isStarFree_of_mem_languages isAperiodic_subseqCon (isPiecewiseTestable_iff_mem_languages.1 h)

theorem IsPiecewiseTestable.isRegular [Finite α] (h : L.IsPiecewiseTestable k) : L.IsRegular :=
  h.isStarFree.isRegular

end Language
