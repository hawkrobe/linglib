/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Quantifier.Counting
public import Linglib.Semantics.Quantifier.DegreeOfMonotonicity
public import Linglib.Semantics.Quantifier.Monotone
public import Studies.ZaslavskyKempRegierTishby2018

/-!
# Steinert-Threlkeld and Szymanik (2026): Computational Explanations of Semantic Universals

[steinert-threlkeld-szymanik-2026] survey explanations of semantic universals by ease of learning
and by efficient communication, grading each universal by a degree that is `1` for the
expressions that have it.

Monotonicity is graded by the degree of [haberland-steinert-threlkeld-2025]: the uncertainty
coefficient $I(f ; f^{\uparrow}) / H(f)$ of a function $f$ between ordered sets given its minimal
monotone extension $f^{\uparrow}(x) = \sup \{ f(x') \mid x' \le x \}$, the least monotone function
above $f$. For a predicate the minimal monotone extension is membership in the upper closure, and
the degree is the upward degree of monotonicity of [carcassi-steinert-threlkeld-szymanik-2021].
Under a probability that gives every point positive mass, a function into a finite total order
that is not constant has degree `1` exactly when it is monotone. A function from a two-point
chain to `Bool × Bool` whose two values are incomparable is not monotone, yet its minimal monotone
extension separates the two points, so its degree is `1`.

For quantifiers over a finite restrictor, the minimal monotone extension of *between 3 and 5* is
*at least 3*. *Between 3 and 5* is the meet of an upward and a downward monotone quantifier, and
on a restrictor of two or more individuals *an even number of* is the meet of no two quantifiers
each upward or downward monotone. The minimal monotone extension need not be the monotone
quantifier closest to a given one. *All or none* differs from *every* only at the empty scope and
from *no* only at the full scope, yet on a restrictor of two or more individuals its upward and
downward degrees are both `0`.

On efficient communication, the complexity of a lexicon that names each meaning by one word
depends only on how often each word is used, not on the shape of its categories.

## Implementation notes

* The paper states that the degree is `1` exactly for the monotone functions, for any function
  between partial orders whose codomain has the suprema needed. The formalized characterization
  assumes that the codomain is finite and totally ordered.
* The paper ranks *between 3 and 5* above *an even number of* because the second is no Boolean
  combination of monotone quantifiers. This is formalized for the meet of two quantifiers each
  upward or downward monotone: with joins as well, every quantifier on a finite restrictor is a
  Boolean combination of monotone ones.
* Closeness to a monotone quantifier is measured by the scopes at which the two disagree, the
  distance to monotonicity of [goldreich-etal-2000]. The source fixes no distance.

## References

* [steinert-threlkeld-szymanik-2026]
* [haberland-steinert-threlkeld-2025]
* [carcassi-steinert-threlkeld-szymanik-2021]
* [goldreich-etal-2000]
* [zaslavsky-kemp-regier-tishby-2018]
-/

@[expose] public section

namespace SteinertThrelkeldSzymanik2026

open MeasureTheory ProbabilityTheory InformationTheory Quantifier

/-! ### The degree of monotonicity of a function between ordered sets -/

/-- A function from a two-point chain to `Bool × Bool` can have degree of monotonicity `1` without
being monotone. -/
theorem exists_mon_eq_one_and_not_monotone {μ : Measure (Fin 2)} [IsProbabilityMeasure μ]
    (hμ : ∀ i, μ {i} ≠ 0) : ∃ f : Fin 2 → Bool × Bool, mon f μ = 1 ∧ ¬ Monotone f := by
  refine ⟨![(true, false), (false, true)], ?_, fun h ↦ absurd (h zero_le_one) (by decide)⟩
  rw [mon, uncertaintyCoeff_eq_one_iff_factorsThrough hμ .of_discrete .of_discrete
    (entropy_ne_zero_of_ne hμ .of_discrete (a := 0) (b := 1) (by decide))]
  simp only [← partialSups_eq_biSup]
  exact Function.Injective.factorsThrough (by decide) _

/-! ### Quantifiers -/

section quantifier

open Set

variable {α : Type*}

-- §1.1.3, §A.2
theorem coe_upperClosure_between [Finite α] :
    (upperClosure {B | Det.between 3 5 (univ : Set α) B} : Set (Set α)) =
      {B | Det.atLeast 3 univ B} := by
  ext B
  simp only [SetLike.mem_coe, mem_upperClosure, mem_ofPred_eq, Det.atLeast_apply, univ_inter]
  refine ⟨fun ⟨C, ⟨hC, _⟩, hCB⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [univ_inter] at hC
    exact hC.trans (ncard_le_ncard hCB)
  · obtain ⟨C, hCB, hC⟩ := exists_subset_card_eq h
    exact ⟨C, ⟨by simp [hC], by simp [hC]⟩, hCB⟩

example : (Det.between 3 5 univ : Quantifier α) = Det.atLeast 3 univ ⊓ Det.atMost 5 univ := rfl

-- §1.1.3
theorem not_exists_even_eq_inf [Finite α] [Nontrivial α] :
    ¬ ∃ Q₁ Q₂ : Quantifier α, (Monotone Q₁ ∨ Antitone Q₁) ∧ (Monotone Q₂ ∨ Antitone Q₂) ∧
      (fun B ↦ Even B.ncard) = Q₁ ⊓ Q₂ := by
  rw [← ordConnected_setOf_iff_exists_eq_inf]
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have := h.out (x := ∅) (y := {a, b}) (by simp) (by simp [ncard_pair hab])
    ⟨empty_subset {a}, singleton_subset_iff.2 (mem_insert a {b})⟩
  simp at this

/-- *All or none*: the scope holds of every individual or of none. -/
def allOrNone : Quantifier α := (Det.every ⊔ Det.no) univ

theorem allOrNone_iff {B : Set α} : allOrNone B ↔ B = univ ∨ B = ∅ := by
  simp [allOrNone, Det.every, Det.no, univ_subset_iff]

-- §A.3
theorem exists_monotone_ne_allOrNone [Nonempty α] :
    (∃ g : Quantifier α, Monotone g ∧ {B | allOrNone B ≠ g B} = {∅}) ∧
      ∃ g : Quantifier α, Antitone g ∧ {B | allOrNone B ≠ g B} = {univ} := by
  refine ⟨⟨Det.every univ, Det.scopeMonotone_every _, ext fun B ↦ ?_⟩,
    Det.no univ, Det.scopeAntitone_no _, ext fun B ↦ ?_⟩
  · simp only [mem_ofPred_eq, ne_eq, eq_iff_iff, allOrNone_iff, Det.every,
      univ_subset_iff, mem_singleton_iff]
    exact ⟨fun h ↦ by_contra fun hB ↦ h ⟨fun h' ↦ h'.resolve_right hB, .inl⟩,
      fun hB h ↦ empty_ne_univ (hB ▸ h.1 (.inr hB))⟩
  · simp only [mem_ofPred_eq, ne_eq, eq_iff_iff, allOrNone_iff, Det.no,
      univ_subset_iff, compl_univ_iff, mem_singleton_iff]
    exact ⟨fun h ↦ by_contra fun hB ↦ h ⟨fun h' ↦ h'.resolve_left hB, .inr⟩,
      fun hB h ↦ empty_ne_univ (hB ▸ h.1 (.inl hB)).symm⟩

/-- On a restrictor of at least two individuals, *all or none* has upward and downward degree of
monotonicity `0`. -/
theorem mon_allOrNone [Finite α] [Nontrivial α] {μ : Measure (Set α)} [IsProbabilityMeasure μ]
    (hμ : ∀ B, μ {B} ≠ 0) :
    mon (allOrNone (α := α)) μ = 0 ∧
      monDown (allOrNone (α := α)) μ = 0 := by
  have h₁ : ∃ B : Set α, allOrNone B := ⟨∅, allOrNone_iff.2 (.inr rfl)⟩
  have h₀ : ∃ B : Set α, ¬ allOrNone B := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    refine ⟨{a}, fun h ↦ (allOrNone_iff.1 h).elim (fun h ↦ hab ?_) (singleton_ne_empty a)⟩
    exact (mem_singleton_iff.1 (h.ge (mem_univ b))).symm
  exact ⟨(mon_eq_zero_iff hμ h₁ h₀).2 (allOrNone_iff.2 (.inr rfl)),
    (monDown_eq_zero_iff hμ h₁ h₀).2 (allOrNone_iff.2 (.inl rfl))⟩

end quantifier

/-! ### The complexity of a lexicon with one word for each meaning -/

section complexity

open ZaslavskyKempRegierTishby2018

variable {M W : Type*} [MeasurableSpace M] [MeasurableSpace W] [Fintype M] [Fintype W]
  [MeasurableSingletonClass M] [MeasurableSingletonClass W] (source : Measure M)
  [IsProbabilityMeasure source] {f g : M → W}

/-- Two lexicons that each name every meaning by one word, and use each word equally often, are
equally complex, whatever the shapes of their categories. -/
theorem complexity_deterministic_congr (hf : Measurable f) (hg : Measurable g)
    (h : source.map f = source.map g) :
    complexity source (Kernel.deterministic f hf) =
      complexity source (Kernel.deterministic g hg) := by
  rw [complexity_deterministic, complexity_deterministic, entropy_def, entropy_def, h]

end complexity

end SteinertThrelkeldSzymanik2026
