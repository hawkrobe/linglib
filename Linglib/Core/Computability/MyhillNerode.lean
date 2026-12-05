/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Computability.MyhillNerode`, beside
`Language.IsRegular.of_finite_range_leftQuotient`.
-/
module

public import Mathlib.Basic.Finite.Set
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Set.Finite.Basic

/-!
# Regularity from a finite invariant

This file adds two consequences of the Myhill–Nerode theorem for languages. A language is regular
when membership is decided by an invariant of the word that takes finitely many values and is
preserved by appending on the right, and a regular language has only finitely many pairwise
distinguishable words. It also shows that the automaton of left quotients is accessible and
reduced, and defines the right quotient of a language by a word, the mirror image of the left
quotient.

## Main definitions

* `Language.rightQuotient`: the words `w` with `w ++ u` in the language.

## Main results

* `Language.IsRegular.of_factorsThrough_leftQuotient`: a language whose left quotients factor
  through a map with finite range is regular.
* `Language.IsRegular.of_factorsThrough`: a language whose membership factors through a map with
  finite range, compatible with appending on the right, is regular.
* `Language.IsRegular.finite_of_injective_leftQuotient`: a family of words with pairwise distinct
  left quotients by a regular language is finite.
* `Language.eval_toDFA_surjective`, `Language.acceptsFrom_toDFA`: every state of the automaton of
  left quotients is reached by a word, and the language accepted from a state is that state.
* `Language.rightQuotient_eq_reverse_leftQuotient`: a right quotient is the reversal of a left
  quotient of the reversal.

## References

* [hopcroft-ullman-1979]
-/

public section

namespace Language

variable {α β : Type*} {L : Language α}

/-- A language whose left quotients factor through a map with finite range is regular. -/
theorem IsRegular.of_factorsThrough_leftQuotient {g : List α → β}
    (hL : L.leftQuotient.FactorsThrough g) (hfin : (Set.range g).Finite) : L.IsRegular :=
  .of_finite_range_leftQuotient <|
    (hfin.image (Function.extend g L.leftQuotient fun _ ↦ 0)).subset <|
      Set.range_subset_iff.mpr fun u ↦ ⟨_, Set.mem_range_self u, hL.extend_apply _ u⟩

/-- A language is regular when words with the same value under a map `g` with finite range are
both in it or both outside it, and still have the same value after appending the same word. -/
theorem IsRegular.of_factorsThrough {g : List α → β}
    (hL : ∀ ⦃u v⦄, g u = g v → (u ∈ L ↔ v ∈ L))
    (hg : ∀ ⦃u v⦄ (x : List α), g u = g v → g (u ++ x) = g (v ++ x))
    (hfin : (Set.range g).Finite) : L.IsRegular :=
  .of_factorsThrough_leftQuotient (fun _ _ e ↦ Set.ext fun x ↦ hL (hg x e)) hfin

/-- A family of words with pairwise distinct left quotients by a regular language is finite. -/
theorem IsRegular.finite_of_injective_leftQuotient (h : L.IsRegular) {ι : Type*}
    {f : ι → List α} (hf : (L.leftQuotient ∘ f).Injective) : Finite ι :=
  have := (h.finite_range_leftQuotient.subset (Set.range_comp_subset_range f _)).to_subtype
  Finite.of_injective_finite_range hf

/-! ### The automaton of left quotients -/

@[simp] theorem evalFrom_toDFA (s : Set.range L.leftQuotient) (w : List α) :
    (L.toDFA.evalFrom s w).val = s.val.leftQuotient w := by
  induction w using List.reverseRecOn <;> simp_all [leftQuotient_append]

theorem eval_toDFA_surjective (L : Language α) : Function.Surjective L.toDFA.eval := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, Subtype.ext (by simp [DFA.eval])⟩

theorem acceptsFrom_toDFA (s : Set.range L.leftQuotient) : L.toDFA.acceptsFrom s = s.val := by
  ext w
  simp [DFA.mem_acceptsFrom, mem_leftQuotient]

/-! ### Right quotients -/

/-- The *right quotient* of `L` by `u` is the set of prefixes `w` such that `w ++ u` is in `L`. -/
@[expose] def rightQuotient (L : Language α) (u : List α) : Language α := {w | w ++ u ∈ L}

@[simp] theorem mem_rightQuotient {u w : List α} :
    w ∈ L.rightQuotient u ↔ w ++ u ∈ L := Iff.rfl

@[simp] theorem rightQuotient_nil (L : Language α) : L.rightQuotient [] = L := by
  ext w; simp

theorem rightQuotient_append (L : Language α) (u v : List α) :
    L.rightQuotient (u ++ v) = (L.rightQuotient v).rightQuotient u := by
  ext w; simp [List.append_assoc]

theorem rightQuotient_eq_reverse_leftQuotient (L : Language α) (u : List α) :
    L.rightQuotient u = (L.reverse.leftQuotient u.reverse).reverse := by
  ext w; simp [List.reverse_append]

end Language
