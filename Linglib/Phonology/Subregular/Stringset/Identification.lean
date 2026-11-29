/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.InductiveInference.Basic
public import Linglib.Phonology.Subregular.Stringset.StrictlyLocal
public import Linglib.Phonology.Subregular.Stringset.StrictlyPiecewise

/-!
# Identification of strictly local and strictly piecewise languages in the limit

A strictly local or strictly piecewise grammar is a set of permitted factors or subsequences, and
a word belongs to its language when all of the word's factors or subsequences are permitted. At a
fixed width the languages of all such grammars are identifiable in the limit from positive data
exactly when the alphabet is finite, since only then do finitely many factors or subsequences
occur. The width has to be fixed: the words of length at most `n` are strictly local and strictly
piecewise for every `n`, and so is the set of all words, so the languages strictly local at some
width are not identifiable, and likewise the strictly piecewise ones.

## Main results

* `Language.identifiable_isStrictlyLocal_iff`: the strictly `k`-local languages are identifiable
  exactly when the alphabet is finite.
* `Language.identifiable_isStrictlyPiecewise_iff`: the strictly `k`-piecewise languages are
  identifiable exactly when the alphabet is finite.
* `Language.not_identifiable_exists_isStrictlyLocal`: the languages strictly local at some width
  are not identifiable.
* `Language.not_identifiable_exists_isStrictlyPiecewise`: the languages strictly piecewise at some
  width are not identifiable.

## References

* [gold-1967]
* [angluin-1980]
-/

@[expose] public section

namespace Language

open InductiveInference Set Subregular

variable {α : Type*}

/-- At a fixed width the strictly local languages are identifiable in the limit exactly when the
alphabet is finite. -/
theorem identifiable_isStrictlyLocal_iff [Countable α] {k : ℕ} (hk : 1 ≤ k) :
    Identifiable {L : Set (List α) | IsStrictlyLocal L k} ↔ Finite α := by
  have hclass : {L : Set (List α) | IsStrictlyLocal L k} = range fun G : Set (Augmented α) ↦
      {w | {f | f <:+: boundary k w ∧ f.length = k} ⊆ G} :=
    Set.ext fun L ↦ exists_congr fun G ↦ by rw [StrictlyLocalGrammar.language_eq_core]; rfl
  rw [hclass, identifiable_range_setOf_subset_iff _
    (StrictlyLocalGrammar.finite_setOf_infix_boundary k)]
  refine ⟨fun hfin ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hinf
    have : Infinite α := not_finite_iff_infinite.mp hinf
    refine infinite_of_injective_forall_mem (f := fun a : α ↦
      List.replicate (k - 1) none ++ [some a]) (fun a b hab ↦ by simpa using hab) (fun a ↦ ?_) hfin
    refine mem_iUnion.mpr ⟨[a], ⟨[], List.replicate (k - 1) none, ?_⟩, ?_⟩
    · simp [boundary]
    · simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
  · refine (List.finite_length_eq (Option α) k).subset fun f hf ↦ ?_
    obtain ⟨w, hw⟩ := mem_iUnion.mp hf
    exact hw.2

/-- At a fixed width the strictly piecewise languages are identifiable in the limit exactly when
the alphabet is finite. -/
theorem identifiable_isStrictlyPiecewise_iff [Countable α] {k : ℕ} (hk : 1 ≤ k) :
    Identifiable {L : Set (List α) | IsStrictlyPiecewise L k} ↔ Finite α := by
  have hclass : {L : Set (List α) | IsStrictlyPiecewise L k} =
      range fun G : Set (List α) ↦ {w | subseqSet k w ⊆ G} :=
    Set.ext fun L ↦ exists_congr fun G ↦ by rw [StrictlyPiecewiseGrammar.language_eq_core]; rfl
  rw [hclass, identifiable_range_setOf_subset_iff _ (finite_subseqSet k)]
  refine ⟨fun hf ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hinf
    have : Infinite α := not_finite_iff_infinite.mp hinf
    refine infinite_of_injective_forall_mem (f := fun a : α ↦ [a])
      (fun a b hab ↦ by simpa using hab) (fun a ↦ ?_) hf
    exact mem_iUnion.mpr ⟨[a], List.Sublist.refl _, by simpa using hk⟩
  · refine (List.finite_length_le α k).subset fun s hs ↦ ?_
    obtain ⟨w, hw⟩ := mem_iUnion.mp hs
    exact hw.2

/-- The languages strictly local at some width are not identifiable in the limit. -/
theorem not_identifiable_exists_isStrictlyLocal [Countable α] [Nonempty α] :
    ¬Identifiable {L : Set (List α) | ∃ k, IsStrictlyLocal L k} := by
  refine not_identifiable_of_length_le_mem (fun n ↦ ?_)
    ⟨1, univ, eq_univ_of_forall fun _ _ _ _ ↦ mem_univ _⟩
  refine ⟨n + 1, {f | none ∈ f}, Set.ext fun w ↦ ?_⟩
  rw [StrictlyLocalGrammar.mem_language_iff_window (by omega)]
  constructor
  · intro h
    by_contra hlen
    have hlen' : n < w.length := not_le.mp hlen
    have := h 0 (by omega) (by omega)
    obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).mp this
    have hnone := List.getElem?_int_eq_none_iff.mp hj
    have := j.2
    omega
  · intro h i hi₁ _
    have hw : (w.length : ℤ) ≤ n := by exact_mod_cast (show w.length ≤ n from h)
    refine (List.mem_ofFn' _ _).mpr ?_
    rcases lt_or_ge i 0 with hi | hi
    · exact ⟨⟨0, by omega⟩, List.getElem?_int_eq_none_iff.mpr (by push_cast; omega)⟩
    · exact ⟨⟨n, by omega⟩, List.getElem?_int_eq_none_iff.mpr (by push_cast; omega)⟩

/-- The languages strictly piecewise at some width are not identifiable in the limit. -/
theorem not_identifiable_exists_isStrictlyPiecewise [Countable α] [Nonempty α] :
    ¬Identifiable {L : Set (List α) | ∃ k, IsStrictlyPiecewise L k} := by
  refine not_identifiable_of_length_le_mem (fun n ↦ ?_)
    ⟨0, univ, eq_univ_of_forall fun _ _ _ _ ↦ mem_univ _⟩
  refine ⟨n + 1, {s | s.length ≤ n}, Set.ext fun w ↦ ⟨fun h ↦ ?_, fun h s _ hs ↦ ?_⟩⟩
  · by_contra hlen
    have hlen' : n + 1 ≤ w.length := Nat.lt_of_not_le hlen
    have := h (w.take (n + 1)) (by simp) (List.take_sublist _ _)
    simp only [mem_ofPred_eq, List.length_take, min_eq_left hlen'] at this
    omega
  · exact hs.length_le.trans h

end Language
