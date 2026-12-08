/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Quantifier.Counting
public import Linglib.Semantics.Quantifier.DegreeOfMonotonicity
public import Linglib.Semantics.Quantifier.Permutation

/-!
# Carcassi, Steinert-Threlkeld and Szymanik (2021): Monotone Quantifiers Emerge

[carcassi-steinert-threlkeld-szymanik-2021] grade the upward monotonicity of a quantifier by the
uncertainty coefficient ([theil-1970]) of its truth value given whether some substructure
verifies it, and its downward monotonicity given whether some superstructure does. A structure
records which members of a fixed restrictor lie in the scope, so structures are sets ordered by
inclusion, a quantifier is a predicate of them, and its two degrees are the degrees of
monotonicity of that predicate.

The degree the paper reports for a learner reads the input and output bits of the quantifier
either way, and is the largest upward degree among the quantifier, its inner and outer negations
and its dual. Under a probability that complementation preserves, as the uniform one does, it is
the largest of the upward and downward degrees of the quantifier and of its outer negation. For
a quantifier that is neither trivially true nor trivially false it is `1` exactly when the
quantifier is upward or downward monotone. The degree of quantity is the uncertainty coefficient
of the truth value given the number of individuals in the scope, and is `1` exactly for the
quantifiers that no permutation of the restrictor changes.

## Implementation notes

* The paper's probability is uniform; the characterizations assume only that every scope has
  positive probability.
* The values the paper prints for *between 3 and 5* and *an even number of* on a restrictor of
  ten are those of the learner's degree. The iterated-learning simulations are not formalized.

## References

* [carcassi-steinert-threlkeld-szymanik-2021]
* [theil-1970]
-/

@[expose] public section

namespace CarcassiSteinertThrelkeldSzymanik2021

open MeasureTheory ProbabilityTheory InformationTheory Quantifier

/-! ### Degrees of a quantifier over a fixed restrictor -/

section quantifier

variable {α : Type*} [Finite α] {μ : Measure (Set α)} {Q : Quantifier α}

/-- The degree of monotonicity of a learner: the largest upward degree among the quantifier, its
inner negation, its outer negation and its dual. -/
noncomputable def maxMon (Q : Quantifier α) (μ : Measure (Set α)) : ℝ :=
  mon Q μ ⊔ mon Q.innerNeg μ ⊔ (mon Qᶜ μ ⊔ mon Q.dual μ)

theorem maxMon_eq (hμ : μ.map compl = μ) (Q : Quantifier α) :
    maxMon Q μ = mon Q μ ⊔ monDown Q μ ⊔ (mon Qᶜ μ ⊔ monDown Qᶜ μ) := by
  rw [maxMon, mon_innerNeg hμ, Q.dual_eq_innerNeg_compl, mon_innerNeg hμ]

variable [IsProbabilityMeasure μ]

/-- A quantifier that is neither trivially true nor trivially false has a learner's degree of
monotonicity `1` exactly when it is upward or downward monotone. -/
theorem maxMon_eq_one_iff (hμ : ∀ B, μ {B} ≠ 0) (h₁ : ∃ B, Q B) (h₀ : ∃ B, ¬ Q B) :
    maxMon Q μ = 1 ↔ Monotone Q ∨ Antitone Q := by
  obtain ⟨B, hB⟩ := h₁
  obtain ⟨C, hC⟩ := h₀
  have key {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) : a ⊔ b = 1 ↔ a = 1 ∨ b = 1 :=
    ⟨fun h ↦ (max_choice a b).imp (fun h' ↦ h'.symm.trans h) fun h' ↦ h'.symm.trans h,
      fun h ↦ le_antisymm (sup_le ha hb) (h.elim (· ▸ le_sup_left) (· ▸ le_sup_right))⟩
  have ne (P : Quantifier α) (B C : Set α) (hB : P B) (hC : ¬ P C) : ∃ B C, P B ≠ P C :=
    ⟨B, C, fun h ↦ hC (h ▸ hB)⟩
  rw [maxMon, key (sup_le (mon_le_one _) (mon_le_one _)) (sup_le (mon_le_one _) (mon_le_one _)),
    key (mon_le_one _) (mon_le_one _), key (mon_le_one _) (mon_le_one _),
    mon_eq_one_iff hμ (ne Q B C hB hC),
    mon_eq_one_iff hμ (ne Q.innerNeg Bᶜ Cᶜ (by simpa using hB) (by simpa using hC)),
    mon_eq_one_iff hμ (ne Qᶜ C B hC fun h ↦ h hB),
    mon_eq_one_iff hμ (ne Q.dual Cᶜ Bᶜ (by simpa using hC) (by simpa using hB)),
    Quantifier.monotone_innerNeg_iff, Quantifier.monotone_compl_iff, Quantifier.monotone_dual_iff]
  tauto

/-- The number of individuals in the scope. -/
noncomputable def size (B : Set α) : Fin (Nat.card α + 1) :=
  ⟨B.ncard, Nat.lt_succ_of_le (Set.ncard_le_card B)⟩

/-- The degree of quantity: the share of the uncertainty about a quantifier at a scope that is
removed by knowing the number of individuals in the scope. -/
noncomputable def qua (Q : Quantifier α) (μ : Measure (Set α)) : ℝ := uncertaintyCoeff Q size μ

/-- A quantifier that is neither trivially true nor trivially false has degree of quantity `1`
exactly when no permutation of the restrictor changes it. -/
theorem qua_eq_one_iff (hμ : ∀ B, μ {B} ≠ 0) (h₁ : ∃ B, Q B) (h₀ : ∃ B, ¬ Q B) :
    qua Q μ = 1 ↔ Q.QuantityInvariant := by
  obtain ⟨B, hB⟩ := h₁
  obtain ⟨C, hC⟩ := h₀
  rw [qua, uncertaintyCoeff_eq_one_iff_factorsThrough hμ .of_discrete .of_discrete
    (entropy_ne_zero_of_ne (X := Q) (a := B) (b := C) hμ .of_discrete fun h ↦ hC (h ▸ hB)),
    Quantifier.quantityInvariant_iff_forall_ncard_eq]
  exact ⟨fun h _ _ hB ↦ (h (Fin.ext hB)).to_iff, fun h _ _ hB ↦ propext (h _ _ (Fin.ext_iff.1 hB))⟩

end quantifier

/-! ### Counting quantifiers -/

section examples

open Quantifier.Det

/-- *At least two* of three has upward degree `1`. -/
example {μ : Measure (Set (Fin 3))} [IsProbabilityMeasure μ] (hμ : ∀ B, μ {B} ≠ 0) :
    mon (atLeast 2 Set.univ : Quantifier (Fin 3)) μ = 1 :=
  (mon_eq_one_iff hμ ⟨Set.univ, ∅, fun h ↦ absurd (h.mp (by decide)) (by decide)⟩).2
    (scopeMonotone_atLeast 2 _)

/-- *Exactly one* of two falls short of upward degree `1`: one individual verifies it and both do
not. -/
example {μ : Measure (Set (Fin 2))} [IsProbabilityMeasure μ] (hμ : ∀ B, μ {B} ≠ 0) :
    mon (exactly 1 Set.univ : Quantifier (Fin 2)) μ ≠ 1 := fun h ↦
  absurd ((mon_eq_one_iff hμ ⟨{0}, ∅, fun h ↦ absurd (h.mp (by decide)) (by decide)⟩).1 h
    (Set.subset_univ {0}) (by decide)) (by decide)

/-- *At most one* of three has downward degree `1` and upward degree `0`. -/
example {μ : Measure (Set (Fin 3))} [IsProbabilityMeasure μ] (hμ : ∀ B, μ {B} ≠ 0) :
    monDown (atMost 1 Set.univ : Quantifier (Fin 3)) μ = 1 ∧
      mon (atMost 1 Set.univ : Quantifier (Fin 3)) μ = 0 :=
  ⟨(monDown_eq_one_iff hμ ⟨∅, Set.univ, fun h ↦ absurd (h.mp (by decide)) (by decide)⟩).2
    (scopeAntitone_atMost 1 _),
    (mon_eq_zero_iff hμ ⟨∅, by decide⟩ ⟨Set.univ, by decide⟩).2
      (show atMost 1 Set.univ (∅ : Set (Fin 3)) by decide)⟩

/-- *An even number of* four has upward degree `0`. -/
example {μ : Measure (Set (Fin 4))} [IsProbabilityMeasure μ] (hμ : ∀ B, μ {B} ≠ 0) :
    mon (fun B : Set (Fin 4) ↦ Even B.ncard) μ = 0 :=
  (mon_eq_zero_iff hμ ⟨∅, by simp⟩ ⟨{0}, by simp⟩).2 (by simp)

/-- Under the uniform probability, the downward degree of *at most one* of three is the upward
degree of *at least two*. -/
example : monDown (atMost 1 Set.univ : Quantifier (Fin 3)) (uniformOn Set.univ) =
    mon (atMost 1 Set.univ : Quantifier (Fin 3)).innerNeg (uniformOn Set.univ) :=
  (mon_innerNeg map_compl_uniformOn_univ _).symm

/-- Under the uniform probability, *exactly two* of three has a higher upward degree than
*exactly one*: both hold of three scopes, and fewer scopes have a subset of two than of one. -/
example : mon (exactly 1 Set.univ : Quantifier (Fin 3)) (uniformOn Set.univ) <
    mon (exactly 2 Set.univ : Quantifier (Fin 3)) (uniformOn Set.univ) := by
  have hμ := uniformOn_univ_singleton_ne_zero (Ω := Set (Fin 3))
  have hneg : (exactly 2 Set.univ : Quantifier (Fin 3)).innerNeg = exactly 1 Set.univ := by
    funext B
    have := Set.ncard_add_ncard_compl B
    simp only [Quantifier.innerNeg_apply, exactly_apply, Set.univ_inter, Nat.card_fin,
      eq_iff_iff] at this ⊢
    omega
  refine mon_lt_mon_of_ssubset hμ
    (entropy_ne_zero_of_ne (a := {0, 1}) (b := ∅) hμ .of_discrete (by simp [exactly_apply]))
    (by rw [← hneg, measure_innerNeg map_compl_uniformOn_univ]) ⟨?_, fun h ↦ ?_⟩
  · rintro B ⟨C, hC, hCB⟩
    obtain ⟨i, hi⟩ : C.Nonempty := Set.nonempty_of_ncard_ne_zero (by
      simp only [Set.mem_ofPred_eq, exactly_apply, Set.univ_inter] at hC; omega)
    exact ⟨{i}, by simp [exactly_apply], by simpa using hCB hi⟩
  · obtain ⟨C, hC, hCB⟩ :=
      h (show ({0} : Set (Fin 3)) ∈ _ from ⟨{0}, by simp [exactly_apply], le_rfl⟩)
    have := Set.ncard_le_ncard hCB
    simp only [Set.mem_ofPred_eq, exactly_apply, Set.univ_inter] at hC
    rw [Set.ncard_singleton] at this
    omega

end examples

end CarcassiSteinertThrelkeldSzymanik2021
