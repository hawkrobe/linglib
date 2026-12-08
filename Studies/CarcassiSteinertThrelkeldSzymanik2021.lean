/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.BinaryEntropy
public import Linglib.Core.Probability.UniformOn
public import Linglib.Semantics.Quantifier.Counting
public import Linglib.Semantics.Quantifier.Permutation
public import Mathlib.Order.UpperLower.Closure

/-!
# Carcassi, Steinert-Threlkeld and Szymanik (2021): Monotone Quantifiers Emerge

[carcassi-steinert-threlkeld-szymanik-2021] grade the upward monotonicity of a quantifier by the
uncertainty coefficient ([theil-1970]) of its truth value given whether some substructure
verifies it, and its downward monotonicity given whether some superstructure does. A structure
records which members of a fixed restrictor lie in the scope, so structures are sets ordered by
inclusion and a quantifier is a property of them. A quantifier that is neither trivially true nor
trivially false has upward degree `1` exactly when it is upward monotone and downward degree `1`
exactly when it is downward monotone.

Reading the bits of a structure the other way complements the scope, which reverses inclusion:
under a probability that complementation preserves, as the uniform one does, the downward degree
of a quantifier is the upward degree of its inner negation. The degree the paper reports for a
learner is the largest upward degree among the four quantifiers obtained by reading its input
and output bits either way, the quantifier, its inner and outer negations and its dual. It is `1`
exactly when the quantifier is upward or downward monotone. The degree of quantity is the
uncertainty coefficient of the truth value given the number of individuals in the scope, and is
`1` exactly for the quantifiers that no permutation of the restrictor changes.

## Implementation notes

* The degrees of monotonicity are defined for a property of the points of any preorder, so that
  the models of a determiner, ordered by their scopes, are a second instance. The paper's
  probability is uniform; the characterizations assume only that every point has positive
  probability.
* The upward degree depends only on the probabilities of the quantifier and of its upward
  closure. Among quantifiers of one probability it strictly decreases as the upward closure
  grows, from `1` when the closure adds nothing.
* The upward degree is `0` exactly for the quantifiers true of the empty scope, and the downward
  degree is `0` exactly for those true of the full scope, so a downward monotone quantifier has
  upward degree `0`. A quantifier with constant truth value has both degrees `0`.
* The values the paper prints for *between 3 and 5* and *an even number of* on a restrictor of
  ten are those of the learner's degree. The iterated-learning simulations are not formalized.

## References

* [carcassi-steinert-threlkeld-szymanik-2021]
* [theil-1970]
-/

@[expose] public section

namespace CarcassiSteinertThrelkeldSzymanik2021

open MeasureTheory ProbabilityTheory InformationTheory Real

/-! ### The degrees of a property of the points of a preorder -/

section preorder

variable {Ω Ω' : Type*} [Preorder Ω] [Preorder Ω'] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [DiscreteMeasurableSpace Ω] [DiscreteMeasurableSpace Ω'] {μ : Measure Ω} {X : Ω → Prop}

/-- The degree of upward monotonicity: the share of the uncertainty about a property at a point
that is removed by knowing whether it holds at some smaller point. -/
@[to_dual monDown /-- The degree of downward monotonicity: the share of the uncertainty about a
property at a point that is removed by knowing whether it holds at some larger point. -/]
noncomputable def mon (X : Ω → Prop) (μ : Measure Ω) : ℝ :=
  uncertaintyCoeff X (· ∈ upperClosure {ω | X ω}) μ

@[to_dual monDown_map]
theorem mon_map (e : Ω ≃o Ω') (X : Ω' → Prop) : mon X (μ.map e) = mon (X ∘ e) μ := by
  rw [mon, uncertaintyCoeff_map μ .of_discrete .of_discrete .of_discrete, mon]
  congr 1
  exact funext fun ω ↦ propext ⟨fun ⟨a, ha, h⟩ ↦ ⟨e.symm a, by simpa using ha,
    e.symm_apply_le.2 h⟩, fun ⟨a, ha, h⟩ ↦ ⟨e a, ha, e.monotone h⟩⟩

open OrderDual in
@[to_dual mon_map_ofDual]
theorem monDown_map_ofDual (e : Ω ≃o Ω'ᵒᵈ) (X : Ω' → Prop) :
    monDown X (μ.map (ofDual ∘ e)) = mon (X ∘ ofDual ∘ e) μ := by
  rw [monDown, uncertaintyCoeff_map μ .of_discrete .of_discrete .of_discrete, mon]
  congr 1
  exact funext fun ω ↦ propext ⟨fun ⟨a, ha, h⟩ ↦ ⟨e.symm (toDual a), by simpa using ha,
    e.symm_apply_le.2 h⟩, fun ⟨a, ha, h⟩ ↦ ⟨ofDual (e a), ha, e.monotone h⟩⟩

variable [IsProbabilityMeasure μ]

@[to_dual monDown_le_one]
theorem mon_le_one (X : Ω → Prop) : mon X μ ≤ 1 :=
  uncertaintyCoeff_le_one μ .of_discrete .of_discrete

@[to_dual monDown_eq]
theorem mon_eq (hX : H[X ; μ] ≠ 0) :
    mon X μ = 1 - μ.real ↑(upperClosure {ω | X ω}) *
      binEntropy (μ.real {ω | X ω} / μ.real ↑(upperClosure {ω | X ω})) /
        binEntropy (μ.real {ω | X ω}) := by
  rw [mon, uncertaintyCoeff_eq_one_sub μ .of_discrete .of_discrete hX]
  congr 2
  · exact condEntropy_mem_mem_of_subset (s := {ω | X ω}) .of_discrete .of_discrete
      subset_upperClosure
  · exact entropy_mem (s := {ω | X ω}) .of_discrete

/-- Of two properties with the same probability, the one whose upward closure is less probable
has the higher upward degree. -/
@[to_dual monDown_lt_monDown]
theorem mon_lt_mon {X' : Ω → Prop} (hX : H[X ; μ] ≠ 0) (h : μ {ω | X ω} = μ {ω | X' ω})
    (hlt : μ.real ↑(upperClosure {ω | X ω}) < μ.real ↑(upperClosure {ω | X' ω})) :
    mon X' μ < mon X μ :=
  uncertaintyCoeff_mem_mem_lt_of_subset (s := {ω | X ω}) (s' := {ω | X' ω}) .of_discrete
    .of_discrete .of_discrete .of_discrete subset_upperClosure subset_upperClosure hX h hlt

@[to_dual monDown_lt_monDown_of_ssubset]
theorem mon_lt_mon_of_ssubset {X' : Ω → Prop} (hμ : ∀ ω, μ {ω} ≠ 0) (hX : H[X ; μ] ≠ 0)
    (h : μ {ω | X ω} = μ {ω | X' ω})
    (hss : (↑(upperClosure {ω | X ω}) : Set Ω) ⊂ ↑(upperClosure {ω | X' ω})) :
    mon X' μ < mon X μ := by
  refine mon_lt_mon hX h (ENNReal.toReal_strict_mono (measure_ne_top μ _) ?_)
  obtain ⟨ω, hω, hω'⟩ := Set.exists_of_ssubset hss
  calc μ ↑(upperClosure {ω | X ω})
      < μ ↑(upperClosure {ω | X ω}) + μ {ω} := ENNReal.lt_add_right (measure_ne_top μ _) (hμ ω)
    _ = μ (↑(upperClosure {ω | X ω}) ∪ {ω}) :=
      (measure_union (by simpa using hω') (.singleton ω)).symm
    _ ≤ _ := measure_mono (Set.union_subset hss.subset (Set.singleton_subset_iff.2 hω))

/-- A property that holds somewhere and fails somewhere has upward degree `1` exactly when it is
upward monotone. -/
theorem mon_eq_one_iff (hμ : ∀ ω, μ {ω} ≠ 0) (h₁ : ∃ ω, X ω) (h₀ : ∃ ω, ¬ X ω) :
    mon X μ = 1 ↔ Monotone X := by
  rw [← isUpperSet_setOfPred]
  exact (uncertaintyCoeff_mem_mem_eq_one_iff_of_subset (s := {ω | X ω}) hμ .of_discrete
    .of_discrete subset_upperClosure h₁ (Set.ne_univ_iff_exists_notMem _ |>.2 h₀)).trans
    ⟨fun h ↦ h ▸ (upperClosure _).upper, fun h ↦ h.upperClosure.symm⟩

theorem monDown_eq_one_iff (hμ : ∀ ω, μ {ω} ≠ 0) (h₁ : ∃ ω, X ω) (h₀ : ∃ ω, ¬ X ω) :
    monDown X μ = 1 ↔ Antitone X := by
  rw [← isLowerSet_setOfPred]
  exact (uncertaintyCoeff_mem_mem_eq_one_iff_of_subset (s := {ω | X ω}) hμ .of_discrete
    .of_discrete subset_lowerClosure h₁ (Set.ne_univ_iff_exists_notMem _ |>.2 h₀)).trans
    ⟨fun h ↦ h ▸ (lowerClosure _).lower, fun h ↦ h.lowerClosure.symm⟩

end preorder

section partialOrder

variable {Ω : Type*} [PartialOrder Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Prop}

theorem mon_eq_zero_iff [OrderBot Ω] (hμ : ∀ ω, μ {ω} ≠ 0) (h₁ : ∃ ω, X ω) (h₀ : ∃ ω, ¬ X ω) :
    mon X μ = 0 ↔ X ⊥ := by
  refine (uncertaintyCoeff_mem_mem_eq_zero_iff_of_subset (s := {ω | X ω}) hμ .of_discrete
    .of_discrete subset_upperClosure h₁ (Set.ne_univ_iff_exists_notMem _ |>.2 h₀)).trans
    ⟨fun h ↦ ?_, fun h ↦ Set.eq_univ_of_forall fun ω ↦ ⟨⊥, h, bot_le⟩⟩
  obtain ⟨ω, hω, hle⟩ := h.ge (Set.mem_univ ⊥)
  exact le_bot_iff.1 hle ▸ hω

theorem monDown_eq_zero_iff [OrderTop Ω] (hμ : ∀ ω, μ {ω} ≠ 0) (h₁ : ∃ ω, X ω)
    (h₀ : ∃ ω, ¬ X ω) : monDown X μ = 0 ↔ X ⊤ := by
  refine (uncertaintyCoeff_mem_mem_eq_zero_iff_of_subset (s := {ω | X ω}) hμ .of_discrete
    .of_discrete subset_lowerClosure h₁ (Set.ne_univ_iff_exists_notMem _ |>.2 h₀)).trans
    ⟨fun h ↦ ?_, fun h ↦ Set.eq_univ_of_forall fun ω ↦ ⟨⊤, h, le_top⟩⟩
  obtain ⟨ω, hω, hle⟩ := h.ge (Set.mem_univ ⊤)
  exact top_le_iff.1 hle ▸ hω

end partialOrder

/-! ### Quantifiers over a fixed restrictor -/

section quantifier

variable {α : Type*} [Finite α] {μ : Measure (Set α)} {Q : Quantifier α}

theorem monDown_map_compl (Q : Quantifier α) : monDown Q (μ.map compl) = mon Q.innerNeg μ :=
  monDown_map_ofDual (OrderIso.compl (Set α)) Q

theorem mon_map_compl (Q : Quantifier α) : mon Q (μ.map compl) = monDown Q.innerNeg μ :=
  mon_map_ofDual (OrderIso.compl (Set α)) Q

/-- Under a probability that complementation preserves, the upward degree of the inner negation
of a quantifier is the downward degree of the quantifier. -/
theorem mon_innerNeg (hμ : μ.map compl = μ) (Q : Quantifier α) :
    mon Q.innerNeg μ = monDown Q μ := by
  rw [← monDown_map_compl, hμ]

theorem monDown_innerNeg (hμ : μ.map compl = μ) (Q : Quantifier α) :
    monDown Q.innerNeg μ = mon Q μ := by
  rw [← mon_map_compl, hμ]

theorem measure_innerNeg (hμ : μ.map compl = μ) (Q : Quantifier α) :
    μ {B | Q.innerNeg B} = μ {B | Q B} := by
  conv_rhs => rw [← hμ]
  exact (Measure.map_apply .of_discrete .of_discrete).symm

theorem map_compl_uniformOn_univ :
    (uniformOn (Set.univ : Set (Set α))).map compl = uniformOn Set.univ :=
  map_equiv_uniformOn_univ (compl_involutive.toPerm compl)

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
  rw [maxMon, key (sup_le (mon_le_one _) (mon_le_one _)) (sup_le (mon_le_one _) (mon_le_one _)),
    key (mon_le_one _) (mon_le_one _), key (mon_le_one _) (mon_le_one _),
    mon_eq_one_iff hμ ⟨B, hB⟩ ⟨C, hC⟩,
    mon_eq_one_iff hμ ⟨Bᶜ, by simpa using hB⟩ ⟨Cᶜ, by simpa using hC⟩,
    mon_eq_one_iff hμ ⟨C, hC⟩ ⟨B, fun h ↦ h hB⟩,
    mon_eq_one_iff hμ ⟨Cᶜ, by simpa using hC⟩ ⟨Bᶜ, by simpa using hB⟩,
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
  (mon_eq_one_iff hμ ⟨Set.univ, by decide⟩ ⟨∅, by decide⟩).2 (scopeMonotone_atLeast 2 _)

/-- *Exactly one* of two falls short of upward degree `1`: one individual verifies it and both do
not. -/
example {μ : Measure (Set (Fin 2))} [IsProbabilityMeasure μ] (hμ : ∀ B, μ {B} ≠ 0) :
    mon (exactly 1 Set.univ : Quantifier (Fin 2)) μ ≠ 1 := fun h ↦
  absurd ((mon_eq_one_iff hμ ⟨{0}, by decide⟩ ⟨∅, by decide⟩).1 h (Set.subset_univ {0})
    (by decide)) (by decide)

/-- *At most one* of three has downward degree `1` and upward degree `0`. -/
example {μ : Measure (Set (Fin 3))} [IsProbabilityMeasure μ] (hμ : ∀ B, μ {B} ≠ 0) :
    monDown (atMost 1 Set.univ : Quantifier (Fin 3)) μ = 1 ∧
      mon (atMost 1 Set.univ : Quantifier (Fin 3)) μ = 0 :=
  ⟨(monDown_eq_one_iff hμ ⟨∅, by decide⟩ ⟨Set.univ, by decide⟩).2 (scopeAntitone_atMost 1 _),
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
