/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.BinaryEntropy
public import Linglib.Core.MeasureTheory.Measure.Basic
public import Linglib.Core.Order.Monotone.Extension
public import Linglib.Core.Probability.UniformOn
public import Linglib.Semantics.Quantifier.Defs
public import Mathlib.Order.UpperLower.Closure

/-!
# Degrees of monotonicity

Given a function `f` from a preorder to a complete lattice and a measure `μ` on the preorder,
the least monotone majorant of `f` is $f^{\uparrow}(i) = ⨆_{j ≤ i} f(j)$. The degree of
monotonicity of `f` is the uncertainty coefficient $I(f ; f^{\uparrow}) / H(f)$, the share of the
uncertainty about the value of `f` that is removed by knowing the value of $f^{\uparrow}$. The
degree of downward monotonicity takes the supremum over the points above instead. For a predicate,
$f^{\uparrow}$ holds on the upper closure of the set where the predicate holds, and the degrees of
a quantifier are those of its truth value as a predicate of the scope.

Under a probability that gives every point positive mass, a function into a finite totally
ordered complete lattice that is not constant has degree `1` exactly when it is monotone. A
predicate on an order with a bottom that holds somewhere and fails somewhere has degree `0`
exactly when it holds at the bottom. Among predicates of one probability the degree depends only
on the probability of the upper closure, and strictly decreases as it grows. Complementing the
scope reverses inclusion, so under a probability that complementation preserves, the degree of
the inner negation of a quantifier is its downward degree.

## Main results

* `Quantifier.mon_eq_one_iff`: a function into a finite totally ordered complete lattice that is
  not constant has degree `1` exactly when it is monotone.
* `Quantifier.mon_Prop_eq`: the degree of a predicate is its uncertainty coefficient given
  membership in its upper closure.
* `Quantifier.mon_eq_zero_iff`: a predicate on an order with a bottom that holds somewhere and
  fails somewhere has degree `0` exactly when it holds at the bottom.
* `Quantifier.mon_innerNeg`: under a probability that complementation preserves, the degree of the
  inner negation of a quantifier is its downward degree.

## Implementation notes

* The suprema are taken in a complete lattice, so the degrees are defined on every preorder,
  including the infinite preorders of models. Where each point has finitely many points below it,
  $f^{\uparrow}$ is `partialSups f`, and its Galois insertion gives the three properties by which
  the least monotone majorant is introduced: it is monotone, it is `f` exactly when `f` is
  monotone, and it lies below every monotone function above `f`.
* The characterization of degree `1` assumes the lattice is totally ordered. Over one that is
  not, $f^{\uparrow}$ can separate points at which `f` takes incomparable values, so a function
  that is not monotone can have degree `1`.
* The probability is arbitrary, where the literature's is uniform: the characterizations assume
  only that every point has positive probability.

## References

* [haberland-steinert-threlkeld-2025]
* [carcassi-steinert-threlkeld-szymanik-2021]
* [theil-1970]
-/

@[expose] public section

namespace Quantifier

open MeasureTheory ProbabilityTheory InformationTheory Real

/-! ### The degrees of a function -/

section preorder

variable {ι ι' β : Type*} [Preorder ι] [Preorder ι'] [CompleteLattice β] [MeasurableSpace ι]
  [MeasurableSpace ι'] [MeasurableSpace β] {μ : Measure ι}

/-- The degree of monotonicity: the share of the uncertainty about the value of a function that is
removed by knowing the value of its least monotone majorant. -/
@[to_dual (dont_translate := β) monDown /-- The degree of downward monotonicity: the share of the
uncertainty about the value of a function that is removed by knowing the value of its least
antitone majorant. -/]
noncomputable def mon (f : ι → β) (μ : Measure ι) : ℝ :=
  uncertaintyCoeff f (fun i ↦ ⨆ j ≤ i, f j) μ

/-- The degree of monotonicity of a predicate is its uncertainty coefficient given membership in
its upper closure. -/
@[to_dual monDown_Prop_eq]
theorem mon_Prop_eq (X : ι → Prop) (μ : Measure ι) :
    mon X μ = uncertaintyCoeff X (· ∈ upperClosure {i | X i}) μ := by
  simp only [mon, mem_upperClosure, Set.mem_ofPred_eq, iSup_Prop_eq, exists_prop, and_comm]

variable [DiscreteMeasurableSpace ι] [DiscreteMeasurableSpace ι']

@[to_dual (dont_translate := β) monDown_map]
theorem mon_map (e : ι ≃o ι') (f : ι' → β) : mon f (μ.map e) = mon (f ∘ e) μ := by
  rw [mon, uncertaintyCoeff_map μ .of_discrete .of_discrete .of_discrete, mon]
  congr 1
  funext i
  rw [Function.comp_apply, ← e.surjective.iSup_comp]
  simp only [e.le_iff_le, Function.comp_apply]

open OrderDual in
@[to_dual (dont_translate := β) mon_map_ofDual]
theorem monDown_map_ofDual (e : ι ≃o ι'ᵒᵈ) (f : ι' → β) :
    monDown f (μ.map (ofDual ∘ e)) = mon (f ∘ ofDual ∘ e) μ := by
  rw [monDown, uncertaintyCoeff_map μ .of_discrete .of_discrete .of_discrete, mon]
  congr 1
  funext i
  rw [Function.comp_apply, ← (ofDual.surjective.comp e.surjective).iSup_comp]
  simp only [Function.comp_apply, ofDual_le_ofDual, e.le_iff_le]

variable [Fintype β] [MeasurableSingletonClass β] [IsProbabilityMeasure μ]

@[to_dual (dont_translate := β) monDown_le_one]
theorem mon_le_one (f : ι → β) : mon f μ ≤ 1 :=
  uncertaintyCoeff_le_one μ .of_discrete .of_discrete

/-- A function into a finite totally ordered complete lattice that is not constant has degree of
monotonicity `1` exactly when it is monotone. -/
theorem mon_eq_one_iff [Std.Total (α := β) (· ≤ ·)] (hμ : ∀ i, μ {i} ≠ 0) {f : ι → β}
    (h : ∃ a b, f a ≠ f b) : mon f μ = 1 ↔ Monotone f := by
  obtain ⟨a, b, hab⟩ := h
  rw [mon, uncertaintyCoeff_eq_one_iff_factorsThrough hμ .of_discrete .of_discrete
    (entropy_ne_zero_of_ne hμ .of_discrete hab), factorsThrough_biSup_le_iff]

theorem monDown_eq_one_iff [Std.Total (α := β) (· ≤ ·)] (hμ : ∀ i, μ {i} ≠ 0) {f : ι → β}
    (h : ∃ a b, f a ≠ f b) : monDown f μ = 1 ↔ Antitone f := by
  obtain ⟨a, b, hab⟩ := h
  rw [monDown, uncertaintyCoeff_eq_one_iff_factorsThrough hμ .of_discrete .of_discrete
    (entropy_ne_zero_of_ne hμ .of_discrete hab), factorsThrough_biSup_ge_iff]

/-! ### The degrees of a predicate -/

variable {X X' : ι → Prop}

@[to_dual monDown_eq]
theorem mon_eq (hX : H[X ; μ] ≠ 0) :
    mon X μ = 1 - μ.real ↑(upperClosure {i | X i}) *
      binEntropy (μ.real {i | X i} / μ.real ↑(upperClosure {i | X i})) /
        binEntropy (μ.real {i | X i}) := by
  rw [mon_Prop_eq, uncertaintyCoeff_eq_one_sub μ .of_discrete .of_discrete hX]
  congr 2
  · exact condEntropy_mem_mem_of_subset (s := {i | X i}) .of_discrete .of_discrete
      subset_upperClosure
  · exact entropy_mem (s := {i | X i}) .of_discrete

/-- Of two predicates with the same probability, the one whose upper closure is less probable has
the higher degree of monotonicity. -/
@[to_dual monDown_lt_monDown]
theorem mon_lt_mon (hX : H[X ; μ] ≠ 0) (h : μ {i | X i} = μ {i | X' i})
    (hlt : μ.real ↑(upperClosure {i | X i}) < μ.real ↑(upperClosure {i | X' i})) :
    mon X' μ < mon X μ := by
  rw [mon_Prop_eq, mon_Prop_eq]
  exact uncertaintyCoeff_mem_mem_lt_of_subset (s := {i | X i}) (s' := {i | X' i}) .of_discrete
    .of_discrete .of_discrete .of_discrete subset_upperClosure subset_upperClosure hX h hlt

@[to_dual monDown_lt_monDown_of_ssubset]
theorem mon_lt_mon_of_ssubset (hμ : ∀ i, μ {i} ≠ 0) (hX : H[X ; μ] ≠ 0)
    (h : μ {i | X i} = μ {i | X' i})
    (hss : (↑(upperClosure {i | X i}) : Set ι) ⊂ ↑(upperClosure {i | X' i})) :
    mon X' μ < mon X μ :=
  mon_lt_mon hX h (ENNReal.toReal_strict_mono (measure_ne_top μ _)
    (measure_lt_measure_of_ssubset hμ (measure_ne_top μ _) hss))

end preorder

section partialOrder

variable {ι : Type*} [PartialOrder ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {μ : Measure ι} [IsProbabilityMeasure μ] {X : ι → Prop}

/-- A predicate on an order with a bottom that holds somewhere and fails somewhere has degree of
monotonicity `0` exactly when it holds at the bottom. -/
theorem mon_eq_zero_iff [OrderBot ι] (hμ : ∀ i, μ {i} ≠ 0) (h₁ : ∃ i, X i) (h₀ : ∃ i, ¬ X i) :
    mon X μ = 0 ↔ X ⊥ := by
  rw [mon_Prop_eq]
  refine (uncertaintyCoeff_mem_mem_eq_zero_iff_of_subset (s := {i | X i}) hμ .of_discrete
    .of_discrete subset_upperClosure h₁ (Set.ne_univ_iff_exists_notMem _ |>.2 h₀)).trans
    ⟨fun h ↦ ?_, fun h ↦ Set.eq_univ_of_forall fun i ↦ ⟨⊥, h, bot_le⟩⟩
  obtain ⟨i, hi, hle⟩ := h.ge (Set.mem_univ ⊥)
  exact le_bot_iff.1 hle ▸ hi

theorem monDown_eq_zero_iff [OrderTop ι] (hμ : ∀ i, μ {i} ≠ 0) (h₁ : ∃ i, X i)
    (h₀ : ∃ i, ¬ X i) : monDown X μ = 0 ↔ X ⊤ := by
  rw [monDown_Prop_eq]
  refine (uncertaintyCoeff_mem_mem_eq_zero_iff_of_subset (s := {i | X i}) hμ .of_discrete
    .of_discrete subset_lowerClosure h₁ (Set.ne_univ_iff_exists_notMem _ |>.2 h₀)).trans
    ⟨fun h ↦ ?_, fun h ↦ Set.eq_univ_of_forall fun i ↦ ⟨⊤, h, le_top⟩⟩
  obtain ⟨i, hi, hle⟩ := h.ge (Set.mem_univ ⊤)
  exact top_le_iff.1 hle ▸ hi

end partialOrder

/-! ### Quantifiers over a fixed restrictor -/

section quantifier

variable {α : Type*} [Finite α] {μ : Measure (Set α)}

theorem monDown_map_compl (Q : Quantifier α) : monDown Q (μ.map compl) = mon Q.innerNeg μ :=
  monDown_map_ofDual (OrderIso.compl (Set α)) Q

theorem mon_map_compl (Q : Quantifier α) : mon Q (μ.map compl) = monDown Q.innerNeg μ :=
  mon_map_ofDual (OrderIso.compl (Set α)) Q

/-- Under a probability that complementation preserves, the degree of monotonicity of the inner
negation of a quantifier is its degree of downward monotonicity. -/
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

end quantifier

end Quantifier
