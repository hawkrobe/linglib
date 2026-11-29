/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Computability.StarFree`, after the
syntactic-monoid and variety substrate.
-/
module

public import Mathlib.Order.CompleteLattice.Finset
public import Linglib.Core.Algebra.FreeMonoid.Basic
public import Linglib.Core.Computability.Variety.Basic

/-!
# Star-free languages

This file defines the [star-free languages](##Language.IsStarFree) as the regular languages with
[an aperiodic syntactic monoid](##Language.isStarFree_iff). The name is Schützenberger's theorem,
not proved here: the languages of the star-free regular expressions, built from finite sets by
union, concatenation and complement without Kleene star, are exactly these. Star-free is the
instance `Monoid.aperiodicVariety` of the languages of a pseudovariety, so its Boolean closure
comes from `Monoid.Pseudovariety.languages`. A language is star-free when
[a finite aperiodic monoid recognizes it](##Language.IsStarFree.of_recognizes), or when membership
[factors through a finite invariant](##Language.IsStarFree.of_factorsThrough) that respects
concatenation and stabilizes on powers, and the class is closed under
[inverse homomorphisms](##Language.IsStarFree.comap).

## References

* [schutzenberger-1965]
* [mcnaughton-papert-1971]
-/

@[expose] public section

namespace Language

variable {α : Type*} {L : Language α}

/-- A language is *star-free* when its syntactic monoid is finite and aperiodic, that is, when it
is a language of the pseudovariety of aperiodic monoids. That these are the languages of the
star-free regular expressions is Schützenberger's theorem, which this definition presupposes
rather than proves. -/
def IsStarFree (L : Language α) : Prop := L ∈ Monoid.aperiodicVariety.languages α

/-- A language is star-free exactly when it is regular with an aperiodic syntactic monoid. -/
theorem isStarFree_iff : L.IsStarFree ↔ L.IsRegular ∧ Monoid.IsAperiodic L.SyntacticMonoid :=
  ⟨fun h ↦ ⟨.of_finite_syntacticMonoid h.1, h.2⟩, fun h ↦ ⟨h.1.finite_syntacticMonoid, h.2⟩⟩

theorem IsStarFree.isRegular (h : L.IsStarFree) : L.IsRegular := .of_finite_syntacticMonoid h.1

theorem IsStarFree.isAperiodic (h : L.IsStarFree) :
    Monoid.IsAperiodic L.SyntacticMonoid := h.2

/-- A word is neutral for a star-free language exactly when each of its symbols is. -/
theorem IsStarFree.syntacticClass_eq_one_iff (h : L.IsStarFree) {w : List α} :
    L.syntacticClass w = 1 ↔ ∀ a ∈ w, L.syntacticClass [a] = 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [← List.singleton_append, syntacticClass_append, h.isAperiodic.mul_eq_one_iff, ih]
    simp

/-- Star-free languages are closed under complement. -/
theorem IsStarFree.compl (h : L.IsStarFree) : Lᶜ.IsStarFree :=
  (Monoid.aperiodicVariety.languages α).compl_mem h

/-- Star-free languages are closed under intersection. -/
theorem IsStarFree.inter {M : Language α} (hL : L.IsStarFree) (hM : M.IsStarFree) :
    (L ⊓ M).IsStarFree :=
  (Monoid.aperiodicVariety.languages α).inf_mem hL hM

/-- Star-free languages are closed under union. -/
theorem IsStarFree.union {M : Language α} (hL : L.IsStarFree) (hM : M.IsStarFree) :
    (L ⊔ M).IsStarFree :=
  (Monoid.aperiodicVariety.languages α).sup_mem hL hM

/-- A language recognized by a finite aperiodic monoid is star-free. Unlike
`Monoid.Pseudovariety.mem_languages_of_recognizes`, the recognizer may live in any universe. -/
theorem IsStarFree.of_recognizes {M : Type*} [Monoid M] [Finite M]
    (hM : Monoid.IsAperiodic M) (η : FreeMonoid α →* M) (P : Set M)
    (hL : ∀ w : List α, w ∈ L ↔ η (FreeMonoid.ofList w) ∈ P) : L.IsStarFree := by
  obtain ⟨N, f, hf⟩ := Recognizes.syntacticMonoid_isSubquotient (φ := η) ⟨P, Set.ext hL⟩
  exact ⟨.of_surjective f hf, (hM.of_injective N.subtype_injective).of_surjective hf⟩

/-- A language is star-free when membership factors through a map `g` with finite range that
respects concatenation and takes the same value on `n + 1` copies of a word as on `n`. -/
theorem IsStarFree.of_factorsThrough {β : Type*} {g : List α → β} {n : ℕ}
    (hL : Function.FactorsThrough (· ∈ L) g)
    (hg : ∀ ⦃u u' v v'⦄, g u = g u' → g v = g v' → g (u ++ v) = g (u' ++ v'))
    (hfin : (Set.range g).Finite)
    (hpow : ∀ w, g (List.replicate (n + 1) w).flatten = g (List.replicate n w).flatten) :
    L.IsStarFree := by
  have hcls : Function.FactorsThrough L.syntacticClass g := fun _ _ e ↦
    syntacticClass_eq_iff.mpr fun _ _ ↦ iff_of_eq (hL (hg (hg rfl e) rfl))
  refine ⟨Set.finite_univ_iff.mp ?_, n, fun x ↦ ?_⟩
  · refine (hfin.image (Function.extend g L.syntacticClass fun _ ↦ 1)).subset fun x _ ↦ ?_
    obtain ⟨w, rfl⟩ := L.syntacticClass_surjective x
    exact ⟨_, Set.mem_range_self w, hcls.extend_apply _ w⟩
  · obtain ⟨w, rfl⟩ := L.syntacticClass_surjective x
    simpa [syntacticClass_flatten] using hcls (hpow w)

theorem IsStarFree.exists_flatten_replicate_succ_mem_iff (h : L.IsStarFree) :
    ∃ n, ∀ w : List α,
      (List.replicate (n + 1) w).flatten ∈ L ↔ (List.replicate n w).flatten ∈ L := by
  obtain ⟨n, hn⟩ := h.isAperiodic
  exact ⟨n, fun w ↦ mem_iff_of_syntacticClass_eq <| by
    simpa [syntacticClass_flatten] using hn (L.syntacticClass w)⟩

theorem not_isStarFree_setOf_even_length [Nonempty α] :
    ¬ IsStarFree {w : List α | Even w.length} := fun h ↦ by
  obtain ⟨n, hn⟩ := h.exists_flatten_replicate_succ_mem_iff
  have h' := hn [Classical.arbitrary α]
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq] at h'
  simp [Nat.even_add_one, -Nat.not_even_iff_odd] at h'

/-- Star-free languages are closed under inverse homomorphisms of free monoids. -/
theorem IsStarFree.comap {α β : Type*} {L : Language β} (h : L.IsStarFree)
    (φ : FreeMonoid α →* FreeMonoid β) :
    Language.IsStarFree {w : List α | (φ (FreeMonoid.ofList w)).toList ∈ L} := by
  have := h.1
  obtain ⟨S, hS⟩ := L.recognizes_toSyntacticMonoid.comap φ
  exact .of_recognizes h.2 _ S (Set.ext_iff.mp hS)

/-- Star-free languages are closed under preimage by erasure, the instance of `IsStarFree.comap`
for `FreeMonoid.filter p`, which erases the letters failing `p`. -/
theorem IsStarFree.preimage_filter (h : L.IsStarFree) (p : α → Prop) [DecidablePred p] :
    IsStarFree {w | w.filter p ∈ L} :=
  h.comap (FreeMonoid.filter p)

theorem isStarFree_univ : IsStarFree (Set.univ : Language α) :=
  (Monoid.aperiodicVariety.languages α).top_mem

theorem IsStarFree.iInter {ι : Type*} [Finite ι] {f : ι → Set (List α)}
    (h : ∀ i, IsStarFree (f i)) : IsStarFree (⋂ i, f i) :=
  (Monoid.aperiodicVariety.languages α).infClosed.iInf_mem BooleanSubalgebra.top_mem h

end Language
