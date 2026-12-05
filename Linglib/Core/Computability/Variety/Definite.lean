/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Computability.Variety.Definite`.
-/
module

public import Linglib.Core.Computability.Definite
public import Linglib.Core.Computability.Variety.Semigroup

/-!
# The varieties of definite languages

Over a finite alphabet, a language is `k`-definite for some `k` exactly when its syntactic
semigroup is finite and definite, so the definite languages are the languages of the pseudovariety
of definite semigroups. In the same way the reverse definite languages are those of the reverse
definite semigroups, and the generalized definite languages those of the locally trivial
semigroups. The languages of the semigroups that are both definite and reverse definite, the
nilpotent ones, are the finite and the cofinite languages.

In one direction, a product of at least `k` letters in the syntactic semigroup of a `k`-definite
language is a right zero, since a word of length `k` or more hides everything to its left from the
window. In the other, a long product in a finite definite semigroup is a right zero, so the class
of a long word is the class of its suffix. The reverse definite case follows from the definite one,
since the syntactic semigroup of the reversal of a language is the opposite semigroup.

## Main results

* `Language.IsDefinite.syntacticSemigroup`: the syntactic semigroup of a definite language is
  definite.
* `Language.isDefinite_of_syntacticSemigroup`: a language whose syntactic semigroup `S` is finite
  and definite is `(|S| + 1)`-definite.
* `Semigroup.mem_languages_definiteVariety`, `Semigroup.mem_languages_reverseDefiniteVariety`,
  `Semigroup.mem_languages_locallyTrivialVariety`: over a finite alphabet, the languages of the
  definite, reverse definite and locally trivial pseudovarieties are the definite, reverse
  definite and generalized definite languages.
* `Semigroup.mem_languages_definiteVariety_inf_reverseDefiniteVariety`: over a finite alphabet, the
  languages of the nilpotent semigroups are the finite and the cofinite languages.

## References

* [eilenberg-1976]
* [pin-mfa]
-/

@[expose] public section

universe u

namespace Language

open FreeSemigroup

variable {α : Type*} {L : Language α} {k : ℕ}

private theorem length_toList_toFreeMonoid (u : FreeSemigroup α) :
    u.toFreeMonoid.toList.length = u.length := by
  cases u; rw [toFreeMonoid_mk_eq_cons]; rfl

private theorem exists_toList_toFreeMonoid_eq {w : List α} (hw : 0 < w.length) :
    ∃ u : FreeSemigroup α, u.toFreeMonoid.toList = w := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hw)
  exact ⟨⟨a, l⟩, congrArg FreeMonoid.toList (toFreeMonoid_mk_eq_cons a l)⟩

/-! ### Definite languages -/

theorem IsDefinite.syntacticSemigroup (h : L.IsDefinite k) :
    Semigroup.IsDefinite L.SyntacticSemigroup :=
  .of_isRightZero_map (k := k) L.toSyntacticSemigroup_surjective fun w hw s ↦ by
    obtain ⟨u, rfl⟩ := L.toSyntacticSemigroup_surjective s
    rw [← map_mul, toSyntacticSemigroup_eq_iff, syntacticSemigroupCon_iff, syntacticCon_iff]
    refine fun x y ↦ h ?_
    have hk : k ≤ (w.toFreeMonoid.toList ++ y).length := by
      rw [List.length_append, length_toList_toFreeMonoid]; omega
    simp only [map_mul, FreeMonoid.toList_mul, List.append_assoc]
    rw [List.rtake_append_of_le_length hk, ← List.append_assoc,
      List.rtake_append_of_le_length hk]

theorem isDefinite_of_syntacticSemigroup [Finite L.SyntacticSemigroup]
    (h : Semigroup.IsDefinite L.SyntacticSemigroup) :
    L.IsDefinite (Nat.card L.SyntacticSemigroup + 1) := by
  refine isDefinite_iff_mem_rtake.2 fun w ↦ ?_
  rcases le_or_gt w.length (Nat.card L.SyntacticSemigroup + 1) with hw | hw
  · rw [List.rtake_of_length_le hw]
  · obtain ⟨s, hs⟩ := exists_toList_toFreeMonoid_eq
      (w := w.rtake (Nat.card L.SyntacticSemigroup + 1)) (by simp; omega)
    obtain ⟨p, hp⟩ := exists_toList_toFreeMonoid_eq
      (w := w.rdrop (Nat.card L.SyntacticSemigroup + 1)) (by simp; omega)
    have hz := h.isRightZero_map L.toSyntacticSemigroup (w := s)
      (by rw [← length_toList_toFreeMonoid, hs]; simp; omega) (L.toSyntacticSemigroup p)
    rw [← map_mul, toSyntacticSemigroup_eq_iff] at hz
    simpa [mem_nonemptyWords, map_mul, FreeMonoid.toList_mul, hs, hp] using
      Con.mem_iff_of_syntactic hz

/-! ### Reverse definite languages -/

theorem IsReverseDefinite.syntacticSemigroup (h : L.IsReverseDefinite k) :
    Semigroup.IsReverseDefinite L.SyntacticSemigroup :=
  Semigroup.isDefinite_mulOpposite.1 <|
    (isReverseDefinite_iff_isDefinite_reverse.1 h).syntacticSemigroup.of_injective
      (f := L.syntacticSemigroupReverseEquiv.symm.toMulHom)
      L.syntacticSemigroupReverseEquiv.symm.injective

theorem isReverseDefinite_of_syntacticSemigroup [Finite L.SyntacticSemigroup]
    (h : Semigroup.IsReverseDefinite L.SyntacticSemigroup) :
    L.IsReverseDefinite (Nat.card L.SyntacticSemigroup + 1) := by
  have e := L.syntacticSemigroupReverseEquiv
  have : Finite L.reverse.SyntacticSemigroup :=
    .of_equiv _ (MulOpposite.opEquiv.trans e.symm.toEquiv)
  rw [isReverseDefinite_iff_isDefinite_reverse,
    ← Nat.card_congr (e.toEquiv.trans MulOpposite.opEquiv.symm)]
  exact isDefinite_of_syntacticSemigroup <|
    (Semigroup.isDefinite_mulOpposite.2 h).of_injective (f := e.toMulHom) e.injective

/-! ### Generalized definite languages -/

theorem IsGeneralizedDefinite.syntacticSemigroup (h : L.IsGeneralizedDefinite k) :
    Semigroup.IsLocallyTrivial L.SyntacticSemigroup :=
  .of_map_mul_map_eq (k := k) L.toSyntacticSemigroup_surjective fun w hw s ↦ by
    obtain ⟨u, rfl⟩ := L.toSyntacticSemigroup_surjective s
    rw [← map_mul, ← map_mul, toSyntacticSemigroup_eq_iff, syntacticSemigroupCon_iff,
      syntacticCon_iff]
    refine fun x y ↦ h ?_ ?_
    · have hk : k ≤ (x ++ w.toFreeMonoid.toList).length := by
        rw [List.length_append, length_toList_toFreeMonoid]; omega
      simp only [map_mul, FreeMonoid.toList_mul, List.append_assoc]
      rw [← List.append_assoc x, List.take_append_of_le_length hk, ← List.append_assoc x,
        List.take_append_of_le_length hk]
    · have hk : k ≤ (w.toFreeMonoid.toList ++ y).length := by
        rw [List.length_append, length_toList_toFreeMonoid]; omega
      simp only [map_mul, FreeMonoid.toList_mul, List.append_assoc]
      rw [List.rtake_append_of_le_length hk, ← List.append_assoc, ← List.append_assoc,
        List.rtake_append_of_le_length hk]

private theorem mem_iff_take_append_rtake [Finite L.SyntacticSemigroup]
    (h : Semigroup.IsLocallyTrivial L.SyntacticSemigroup) {w : List α}
    (hw : 2 * (Nat.card L.SyntacticSemigroup + 1) ≤ w.length) :
    w ∈ L ↔ w.take (Nat.card L.SyntacticSemigroup + 1) ++
      w.rtake (Nat.card L.SyntacticSemigroup + 1) ∈ L := by
  generalize hN : Nat.card L.SyntacticSemigroup + 1 = N at hw ⊢
  rcases hw.eq_or_lt with hw | hw
  · rw [List.rtake, show w.length - N = N by omega, List.take_append_drop]
  · obtain ⟨p, hp⟩ := exists_toList_toFreeMonoid_eq (w := w.take N) (by simp; omega)
    obtain ⟨v, hv⟩ := exists_toList_toFreeMonoid_eq (w := (w.drop N).rdrop N) (by simp; omega)
    obtain ⟨s, hs⟩ := exists_toList_toFreeMonoid_eq (w := w.rtake N) (by simp; omega)
    have hP := h.map_mul_map_eq L.toSyntacticSemigroup (w := p)
      (by rw [← length_toList_toFreeMonoid, hp]; simp; omega)
    have hS := h.map_mul_map_eq L.toSyntacticSemigroup (w := s)
      (by rw [← length_toList_toFreeMonoid, hs]; simp; omega)
    have key : L.toSyntacticSemigroup (p * v * s) = L.toSyntacticSemigroup (p * s) := by
      simp only [map_mul]
      conv_lhs => rw [← hS (L.toSyntacticSemigroup p)]
      simp only [← mul_assoc]
      rw [mul_assoc (L.toSyntacticSemigroup p), hP]
    have hmem := Con.mem_iff_of_syntactic (toSyntacticSemigroup_eq_iff.1 key)
    simp only [mem_nonemptyWords, map_mul, FreeMonoid.toList_mul, hp, hv, hs] at hmem
    have hw' : w.take N ++ (w.drop N).rdrop N ++ w.rtake N = w := by
      have hr : (w.drop N).rtake N = w.rtake N := by
        conv_rhs => rw [← List.take_append_drop N w]
        exact (List.rtake_append_of_le_length (by simp; omega)).symm
      rw [List.append_assoc, ← hr, List.rdrop_append_rtake, List.take_append_drop]
    rwa [hw'] at hmem

theorem isGeneralizedDefinite_of_syntacticSemigroup [Finite L.SyntacticSemigroup]
    (h : Semigroup.IsLocallyTrivial L.SyntacticSemigroup) :
    L.IsGeneralizedDefinite (2 * (Nat.card L.SyntacticSemigroup + 1)) := by
  intro a b hl hr
  by_cases hab : 2 * (Nat.card L.SyntacticSemigroup + 1) ≤ a.length ∧
      2 * (Nat.card L.SyntacticSemigroup + 1) ≤ b.length
  · rw [mem_iff_take_append_rtake h hab.1, mem_iff_take_append_rtake h hab.2]
    exact iff_of_eq (congrArg₂ (fun p s : List α ↦ p ++ s ∈ L)
      (List.take_eq_take_of_le hl (by omega)) (List.rtake_eq_rtake_of_le hr (by omega)))
  · have hlen := congrArg List.length hl
    rw [List.length_take, List.length_take] at hlen
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hl
    rw [hl]

end Language

/-! ### The varieties -/

namespace Semigroup

open Language

variable {α : Type u} [Finite α] {L : Language α}

/-- Over a finite alphabet the languages of the pseudovariety of definite semigroups are the
definite languages. -/
theorem mem_languages_definiteVariety :
    L ∈ definiteVariety.languages α ↔ ∃ k, L.IsDefinite k :=
  ⟨fun h ↦ have : Finite L.SyntacticSemigroup := h.1; ⟨_, isDefinite_of_syntacticSemigroup h.2⟩,
    fun ⟨_, h⟩ ↦ ⟨h.isRegular.finite_syntacticSemigroup, h.syntacticSemigroup⟩⟩

/-- Over a finite alphabet the languages of the pseudovariety of reverse definite semigroups are
the reverse definite languages. -/
theorem mem_languages_reverseDefiniteVariety :
    L ∈ reverseDefiniteVariety.languages α ↔ ∃ k, L.IsReverseDefinite k :=
  ⟨fun h ↦ have : Finite L.SyntacticSemigroup := h.1
      ⟨_, isReverseDefinite_of_syntacticSemigroup h.2⟩,
    fun ⟨_, h⟩ ↦ ⟨h.isRegular.finite_syntacticSemigroup, h.syntacticSemigroup⟩⟩

/-- Over a finite alphabet the languages of the pseudovariety of locally trivial semigroups are
the generalized definite languages. -/
theorem mem_languages_locallyTrivialVariety :
    L ∈ locallyTrivialVariety.languages α ↔ ∃ k, L.IsGeneralizedDefinite k :=
  ⟨fun h ↦ have : Finite L.SyntacticSemigroup := h.1
      ⟨_, isGeneralizedDefinite_of_syntacticSemigroup h.2⟩,
    fun ⟨_, h⟩ ↦ ⟨h.isRegular.finite_syntacticSemigroup, h.syntacticSemigroup⟩⟩

/-- Over a finite alphabet the languages of the pseudovariety of nilpotent semigroups, the meet of
the definite and the reverse definite ones, are the finite and the cofinite languages. -/
theorem mem_languages_definiteVariety_inf_reverseDefiniteVariety :
    L ∈ (definiteVariety ⊓ reverseDefiniteVariety).languages α ↔ L.IsFiniteOrCofinite := by
  rw [Pseudovariety.mem_languages, Pseudovariety.mem_inf, ← Pseudovariety.mem_languages,
    ← Pseudovariety.mem_languages, mem_languages_definiteVariety,
    mem_languages_reverseDefiniteVariety,
    isFiniteOrCofinite_iff_exists_isDefinite_and_isReverseDefinite]
  exact ⟨fun ⟨⟨k, hD⟩, k', hR⟩ ↦ ⟨max k k', hD.mono (le_max_left _ _), hR.mono (le_max_right _ _)⟩,
    fun ⟨k, hD, hR⟩ ↦ ⟨⟨k, hD⟩, k, hR⟩⟩

end Semigroup
