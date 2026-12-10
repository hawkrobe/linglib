/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Measure.Dirac
public import Linglib.Core.Probability.Kernel.Composition.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Irreducible

/-!
# Invariant measures of kernels

This file adds to mathlib's `Kernel.Invariant` the facts about invariant measures that a Markov
chain on a finite state space needs. An invariant measure is carried along a map that intertwines
two kernels, and it is invariant for every power of its kernel. One step of a Markov kernel leaves
the mass of a set unchanged exactly when the flow out of the set balances the flow into it.

On a finite state space with measurable singletons, every Markov kernel has an invariant
probability measure. When the kernel is irreducible with respect to the counting measure, every
state reaching every state, it has exactly one, and that measure charges every state; conversely a
Markov kernel whose invariant probability measures all charge every state is irreducible.

When every row of a Markov kernel on a finite type dominates a function `m`, one step shrinks
the total difference in mass of two probability measures by the factor `1 - ∑ b, m b`. If `m` has
positive total for some power of the kernel, the kernel has one invariant probability measure and
the chain converges to it from any start, at a geometric rate. That is the case when some state
can follow itself and is reached from every state.

## Main statements

* `ProbabilityTheory.Kernel.Invariant.map`: if `η (f a) = (κ a).map f` for all `a`, an invariant
  measure of `κ` maps along `f` to an invariant measure of `η`.
* `ProbabilityTheory.Kernel.comp_apply_eq_iff_setLIntegral_compl`: `(κ ∘ₘ μ) s = μ s` exactly
  when `∫⁻ a in s, κ a sᶜ ∂μ = ∫⁻ a in sᶜ, κ a s ∂μ`.
* `ProbabilityTheory.Kernel.isIrreducible_count_iff`: irreducibility with respect to the counting
  measure is reachability of every point from every point.
* `ProbabilityTheory.Kernel.exists_isProbabilityMeasure_invariant`: on a finite type, a Markov
  kernel has an invariant probability measure.
* `ProbabilityTheory.Kernel.Invariant.eq_of_isIrreducible`,
  `ProbabilityTheory.Kernel.Invariant.measure_singleton_ne_zero`: an irreducible kernel on a finite
  type has at most one invariant probability measure, and a nonzero invariant measure charges
  every point.
* `ProbabilityTheory.Kernel.isIrreducible_count_of_measure_singleton_ne_zero`: a Markov kernel on
  a finite type whose invariant probability measures all charge every point is irreducible.
* `ProbabilityTheory.Kernel.sum_abs_comp_real_singleton_sub_le`,
  `ProbabilityTheory.Kernel.Invariant.sum_abs_pow_comp_real_singleton_sub_le`: the contraction of
  one step under a lower bound on the rows, and the geometric bound it gives after `n` steps.
* `ProbabilityTheory.Kernel.Invariant.sum_abs_pow_comp_real_singleton_sub_le_of_pow`: the
  geometric bound when the lower bound holds for the `k`th power of the kernel.
* `ProbabilityTheory.Kernel.Invariant.eq_of_exists_pow_apply_singleton_ne_zero`,
  `ProbabilityTheory.Kernel.Invariant.tendsto_pow_comp_real_singleton_of_exists_pow`: a kernel
  with a state that can follow itself and that every state reaches has at most one invariant
  probability measure, and its chain converges to it.

## Implementation notes

The existence proof is linear algebra rather than compactness: the transition matrix `P` fixes the
constant vector, so `P - 1` is singular and has a nonzero left null vector, whose absolute value
is a nonnegative fixed vector. Uniqueness is the minimum-ratio argument: subtracting from one
invariant law the largest multiple of another that stays nonnegative leaves an invariant measure
that vanishes at a point, hence everywhere. Neither needs the Perron–Frobenius theorem.
`[UPSTREAM]` candidate for `Mathlib/Probability/Kernel/Invariance.lean`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {κ : Kernel α α}
  {μ ν : Measure α}

/-- An invariant measure of `κ` maps along `f` to an invariant measure of `η` when `η` moves the
image of a point as `κ` moves the point. -/
theorem Invariant.map {η : Kernel β β} {f : α → β} (hf : Measurable f)
    (h : ∀ a, η (f a) = (κ a).map f) (hμ : κ.Invariant μ) : η.Invariant (μ.map f) := by
  rw [Invariant, Measure.bind_map hf.aemeasurable η.measurable.aemeasurable]
  simp_rw [h]
  rw [← Measure.map_bind κ.measurable.aemeasurable hf.aemeasurable, hμ.def]

theorem Invariant.pow (hμ : κ.Invariant μ) : ∀ n, (κ ^ n).Invariant μ
  | 0 => by rw [pow_zero, one_def]; exact Measure.id_comp
  | n + 1 => by rw [pow_succ, mul_def]; exact (hμ.pow n).comp hμ

/-- One step of a Markov kernel leaves the mass of a set unchanged exactly when the flow out of the
set balances the flow into it. -/
theorem comp_apply_eq_iff_setLIntegral_compl [IsMarkovKernel κ] [IsFiniteMeasure μ] {s : Set α}
    (hs : MeasurableSet s) :
    (κ ∘ₘ μ) s = μ s ↔ ∫⁻ a in s, κ a sᶜ ∂μ = ∫⁻ a in sᶜ, κ a s ∂μ := by
  have h₁ : (κ ∘ₘ μ) s = ∫⁻ a in s, κ a s ∂μ + ∫⁻ a in sᶜ, κ a s ∂μ := by
    rw [Measure.bind_apply hs κ.aemeasurable, lintegral_add_compl _ hs]
  have h₂ : μ s = ∫⁻ a in s, κ a s ∂μ + ∫⁻ a in s, κ a sᶜ ∂μ := by
    rw [← lintegral_add_left (κ.measurable_coe hs)]
    simp_rw [prob_add_prob_compl hs]
    exact (setLIntegral_one s).symm
  have hfin : ∫⁻ a in s, κ a s ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top μ s) (h₂ ▸ le_self_add)
  rw [h₁, h₂, ENNReal.add_right_inj hfin, eq_comm]

/-- The flow of an invariant measure out of a set balances the flow into it. -/
theorem Invariant.setLIntegral_compl [IsMarkovKernel κ] [IsFiniteMeasure μ] (hμ : κ.Invariant μ)
    {s : Set α} (hs : MeasurableSet s) : ∫⁻ a in s, κ a sᶜ ∂μ = ∫⁻ a in sᶜ, κ a s ∂μ :=
  (comp_apply_eq_iff_setLIntegral_compl hs).1 (by rw [hμ.def])

/-- A path to `b` in `n` steps followed by a step from `b` to `c` reaches `c` in `n + 1` steps. -/
theorem pow_succ_apply_singleton_ne_zero [MeasurableSingletonClass α] {n : ℕ} {a b c : α}
    (hab : (κ ^ n) a {b} ≠ 0) (hbc : κ b {c} ≠ 0) : (κ ^ (n + 1)) a {c} ≠ 0 := by
  rw [pow_succ', mul_def, comp_apply]
  exact Measure.comp_apply_singleton_ne_zero κ _ hab hbc

/-- On a space with measurable singletons, `κ` is irreducible with respect to the counting measure
when every point is reached from every point. -/
theorem isIrreducible_count_iff [MeasurableSingletonClass α] :
    IsIrreducible Measure.count κ ↔ ∀ a b, ∃ n, (κ ^ n) a {b} ≠ 0 := by
  refine ⟨fun h a b ↦ ?_, fun h ↦ ⟨fun A hA hφA a ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := h.irreducible (measurableSet_singleton b) (by simp) a
    exact ⟨n, hn.ne'⟩
  · obtain ⟨b, hb⟩ : A.Nonempty := Set.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hφA
    obtain ⟨n, hn⟩ := h a b
    exact ⟨n, (pos_iff_ne_zero.2 hn).trans_le (measure_mono (Set.singleton_subset_iff.2 hb))⟩

/-- A nonzero invariant measure of an irreducible kernel charges every point. -/
theorem Invariant.measure_singleton_ne_zero [MeasurableSingletonClass α] [Countable α]
    [IsIrreducible Measure.count κ] (hμ : κ.Invariant μ) (hμ0 : μ ≠ 0) (a : α) : μ {a} ≠ 0 := by
  have : NeZero μ := ⟨hμ0⟩
  obtain ⟨b, hb⟩ := Measure.exists_measure_singleton_ne_zero μ
  obtain ⟨n, hn⟩ := isIrreducible_count_iff.1 ‹_› b a
  rw [← (hμ.pow n).def]
  exact Measure.comp_apply_singleton_ne_zero _ _ hb hn

section Finite

variable [Fintype α] [MeasurableSingletonClass α]

/-- On a finite type, invariance is the system of equations `∑ a, μ {a} κ a {b} = μ {b}`. -/
theorem invariant_iff_forall_real_singleton [IsMarkovKernel κ] [IsFiniteMeasure μ] :
    κ.Invariant μ ↔ ∀ b, ∑ a, μ.real {a} * (κ a).real {b} = μ.real {b} := by
  refine ⟨fun h b ↦ ?_, fun h ↦ Measure.ext_of_singleton fun b ↦ ?_⟩
  · rw [← Measure.comp_real_singleton, h.def]
  · rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.comp_real_singleton, h b]

/-- A Markov kernel on a finite type has an invariant probability measure. -/
theorem exists_isProbabilityMeasure_invariant [Nonempty α] (κ : Kernel α α) [IsMarkovKernel κ] :
    ∃ μ : Measure α, IsProbabilityMeasure μ ∧ κ.Invariant μ := by
  classical
  set P : Matrix α α ℝ := fun a b ↦ (κ a).real {b}
  have hP : ∀ a b, 0 ≤ P a b := fun _ _ ↦ measureReal_nonneg
  have hrow : ∀ a, ∑ b, P a b = 1 := fun a ↦ by simp [P]
  have hdet : (P - 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1
    ⟨fun _ ↦ 1, one_ne_zero, by ext a; simp [Matrix.mulVec, dotProduct, hrow, Matrix.one_apply]⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at hv
  set w : α → ℝ := fun a ↦ |v a|
  have hle : ∀ b ∈ univ, w b ≤ ∑ a, w a * P a b := fun b _ ↦ by
    calc w b = |∑ a, v a * P a b| := by
          show |v b| = _; rw [show v b = ∑ a, v a * P a b from (congrFun hv b).symm]
      _ ≤ ∑ a, |v a * P a b| := abs_sum_le_sum_abs _ _
      _ = ∑ a, w a * P a b := by simp_rw [abs_mul, abs_of_nonneg (hP _ _)]; rfl
  have hsum : ∑ b, w b = ∑ b, ∑ a, w a * P a b := by
    rw [Finset.sum_comm]; simp_rw [← mul_sum, hrow, mul_one]
  have hw : ∀ b, ∑ a, w a * P a b = w b := fun b ↦
    ((sum_eq_sum_iff_of_le hle).1 hsum b (mem_univ b)).symm
  have hS : 0 < ∑ a, w a := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hv0
    exact sum_pos' (fun a _ ↦ abs_nonneg _) ⟨a, mem_univ a, abs_pos.2 ha⟩
  set u : α → ℝ := fun a ↦ w a / ∑ a, w a
  have hu : ∀ a, 0 ≤ u a := fun a ↦ div_nonneg (abs_nonneg _) hS.le
  have hu1 : ∑ a, u a = 1 := by rw [← sum_div, div_self hS.ne']
  have : IsProbabilityMeasure (∑ a, ENNReal.ofReal (u a) • Measure.dirac a) :=
    Measure.isProbabilityMeasure_finsetSum_ofReal_smul_dirac hu hu1
  refine ⟨_, this, invariant_iff_forall_real_singleton.2 fun b ↦ ?_⟩
  simp_rw [Measure.finsetSum_ofReal_smul_dirac_real_singleton hu]
  show ∑ a, w a / (∑ a, w a) * P a b = w b / ∑ a, w a
  rw [← hw b, sum_div]
  exact sum_congr rfl fun a _ ↦ div_mul_eq_mul_div _ _ _

/-- An irreducible Markov kernel on a finite type has at most one invariant probability measure. -/
theorem Invariant.eq_of_isIrreducible [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : κ.Invariant μ) (hν : κ.Invariant ν) :
    μ = ν := by
  have := nonempty_of_isProbabilityMeasure μ
  have hp a : 0 < μ.real {a} := ENNReal.toReal_pos
    (hμ.measure_singleton_ne_zero (IsProbabilityMeasure.ne_zero μ) a) (measure_ne_top _ _)
  obtain ⟨a₀, -, ha₀⟩ := exists_min_image univ (fun a ↦ ν.real {a} / μ.real {a}) univ_nonempty
  set c := ν.real {a₀} / μ.real {a₀}
  set w : α → ℝ := fun a ↦ ν.real {a} - c * μ.real {a}
  have hw a : 0 ≤ w a := sub_nonneg.2 ((le_div_iff₀ (hp a)).1 (ha₀ a (mem_univ a)))
  have hwa₀ : w a₀ = 0 := by simp only [w, c, div_mul_cancel₀ _ (hp a₀).ne', sub_self]
  have hwinv : κ.Invariant (∑ a, ENNReal.ofReal (w a) • Measure.dirac a) :=
    invariant_iff_forall_real_singleton.2 fun b ↦ by
      simp_rw [Measure.finsetSum_ofReal_smul_dirac_real_singleton hw]
      simp only [w, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
      rw [invariant_iff_forall_real_singleton.1 hν b, invariant_iff_forall_real_singleton.1 hμ b]
  have hw0 : ∀ a, w a = 0 := by
    by_contra! ⟨a, ha⟩
    refine hwinv.measure_singleton_ne_zero (fun h0 ↦ ?_) a₀ 
      (by rw [Measure.finsetSum_smul_dirac_singleton, hwa₀, ENNReal.ofReal_zero])
    have := congrArg (· {a}) h0
    simp only [Measure.finsetSum_smul_dirac_singleton, FunLike.coe_zero,
      Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
    exact ha (le_antisymm this (hw a))
  have hc : c = 1 := by
    have := sum_congr rfl fun a (_ : a ∈ univ) ↦ hw0 a
    simp only [w, sum_sub_distrib, ← mul_sum, sum_measureReal_singleton, coe_univ,
      probReal_univ, sum_const_zero] at this
    linarith
  refine (Measure.ext_of_singleton fun a ↦ ?_).symm
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)]
  linarith [hw0 a, show c * μ.real {a} = μ.real {a} by rw [hc, one_mul]]

/-- A Markov kernel on a finite type is irreducible when each of its invariant probability
measures charges every point. -/
theorem isIrreducible_count_of_measure_singleton_ne_zero [IsMarkovKernel κ]
    (h : ∀ μ : Measure α, IsProbabilityMeasure μ → κ.Invariant μ → ∀ a, μ {a} ≠ 0) :
    IsIrreducible Measure.count κ := by
  classical
  refine isIrreducible_count_iff.2 fun a b ↦ ?_
  by_contra! hab
  set R : Set α := {x | ∃ n, (κ ^ n) a {x} ≠ 0}
  have haR : a ∈ R := ⟨0, by simp [one_def, id_apply]⟩
  have hclosed : ∀ x ∈ R, ∀ y ∉ R, κ x {y} = 0 := fun x ⟨n, hn⟩ y hy ↦ by
    by_contra hxy
    exact hy ⟨n + 1, pow_succ_apply_singleton_ne_zero hn hxy⟩
  have hRm : MeasurableSet R := R.toFinite.measurableSet
  have : Nonempty α := ⟨a⟩
  obtain ⟨μ, hμp, hμ⟩ :=
    exists_isProbabilityMeasure_invariant (piecewise hRm κ (const α (Measure.dirac a)))
  have hout : ∀ y ∉ R, μ {y} = 0 := fun y hy ↦ by
    rw [← hμ.def, Measure.comp_apply_singleton]
    refine sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ R
    · simp [piecewise_apply, hx, hclosed x hx y hy]
    · have hay : a ∉ ({y} : Set α) := fun h ↦ hy (h ▸ haR)
      simp [piecewise_apply, hx, hay]
  have hRc : μ Rᶜ = 0 := (measure_null_iff_singleton Rᶜ.to_countable).2 hout
  have hκ : κ.Invariant μ := by
    have hae : ∀ᵐ x ∂μ, κ x = piecewise hRm κ (const α (Measure.dirac a)) x := ae_iff.2 <|
      measure_mono_null (t := Rᶜ) (fun x hx hxR ↦ hx (by simp [piecewise_apply, hxR])) hRc
    exact (Measure.comp_congr hae).trans hμ.def
  exact h μ hμp hκ b (hout b fun ⟨n, hn⟩ ↦ hn (hab n))

/-- A state that can follow itself and that every state reaches is reached from every state in
one and the same number of steps. -/
theorem exists_pow_forall_apply_singleton_ne_zero {b : α} (hbb : κ b {b} ≠ 0)
    (hb : ∀ a, ∃ n, (κ ^ n) a {b} ≠ 0) : ∃ k, k ≠ 0 ∧ ∀ a, (κ ^ k) a {b} ≠ 0 := by
  choose n hn using hb
  have mono (a : α) (j : ℕ) : (κ ^ (n a + j)) a {b} ≠ 0 := by
    induction j with
    | zero => exact hn a
    | succ j ih => exact pow_succ_apply_singleton_ne_zero ih hbb
  refine ⟨∑ a, n a + 1, Nat.succ_ne_zero _, fun a ↦ ?_⟩
  have hle : n a ≤ ∑ a, n a := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ a)
  have h := mono a (∑ a, n a + 1 - n a)
  rwa [Nat.add_sub_cancel' (hle.trans (Nat.le_succ _))] at h

/-! ### Convergence -/

section Convergence

variable [IsMarkovKernel κ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m : α → ℝ}

/-- When every row of a Markov kernel on a finite type dominates `m`, one step of the kernel
shrinks the total difference in mass of two probability measures by the factor `1 - ∑ b, m b`. -/
theorem sum_abs_comp_real_singleton_sub_le (κ : Kernel α α) [IsMarkovKernel κ] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hm : ∀ a b, m b ≤ (κ a).real {b}) :
    ∑ b, |(κ ∘ₘ μ).real {b} - (κ ∘ₘ ν).real {b}| ≤
      (1 - ∑ b, m b) * ∑ a, |μ.real {a} - ν.real {a}| := by
  have h0 : ∑ a, (μ.real {a} - ν.real {a}) = 0 := by
    rw [sum_sub_distrib, sum_measureReal_singleton, sum_measureReal_singleton]; simp
  have key (b : α) : (κ ∘ₘ μ).real {b} - (κ ∘ₘ ν).real {b} =
      ∑ a, (μ.real {a} - ν.real {a}) * ((κ a).real {b} - m b) := by
    have : ∑ a, (μ.real {a} - ν.real {a}) * ((κ a).real {b} - m b) =
        ∑ a, (μ.real {a} * (κ a).real {b} - ν.real {a} * (κ a).real {b}) -
          (∑ a, (μ.real {a} - ν.real {a})) * m b := by
      rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun a _ ↦ by ring
    rw [this, h0, zero_mul, sub_zero, sum_sub_distrib, ← Measure.comp_real_singleton,
      ← Measure.comp_real_singleton]
  calc ∑ b, |(κ ∘ₘ μ).real {b} - (κ ∘ₘ ν).real {b}|
      ≤ ∑ b, ∑ a, |μ.real {a} - ν.real {a}| * ((κ a).real {b} - m b) :=
        sum_le_sum fun b _ ↦ by
          rw [key]
          exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hm a b))])
    _ = (1 - ∑ b, m b) * ∑ a, |μ.real {a} - ν.real {a}| := by
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [← mul_sum, sum_sub_distrib, sum_measureReal_singleton, coe_univ, probReal_univ,
          mul_comm]

/-- One step of a Markov kernel on a finite type does not increase the total difference in mass
of two probability measures. -/
theorem sum_abs_comp_real_singleton_sub_le_self (κ : Kernel α α) [IsMarkovKernel κ]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∑ b, |(κ ∘ₘ μ).real {b} - (κ ∘ₘ ν).real {b}| ≤ ∑ a, |μ.real {a} - ν.real {a}| := by
  simpa using sum_abs_comp_real_singleton_sub_le κ μ ν (m := 0) fun _ _ ↦ measureReal_nonneg

omit [IsProbabilityMeasure ν] in
private theorem sum_le_one_of_forall_le (μ : Measure α) [IsProbabilityMeasure μ]
    (hm : ∀ a b, m b ≤ (κ a).real {b}) : ∑ b, m b ≤ 1 := by
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  calc ∑ b, m b ≤ ∑ b, (κ a).real {b} := sum_le_sum fun b _ ↦ hm a b
    _ = 1 := by rw [sum_measureReal_singleton, coe_univ, probReal_univ]

/-- When every row of a Markov kernel on a finite type dominates `m`, the total difference in
mass between the chain after `n` steps and an invariant probability measure is at most
`(1 - ∑ b, m b) ^ n` times the difference at the start. -/
theorem Invariant.sum_abs_pow_comp_real_singleton_sub_le (hμ : κ.Invariant μ) (ν : Measure α)
    [IsProbabilityMeasure ν] (hm : ∀ a b, m b ≤ (κ a).real {b}) (n : ℕ) :
    ∑ b, |((κ ^ n : Kernel α α) ∘ₘ ν).real {b} - μ.real {b}| ≤
      (1 - ∑ b, m b) ^ n * ∑ a, |ν.real {a} - μ.real {a}| := by
  induction n with
  | zero => simp [one_def, Measure.id_comp]
  | succ n ih =>
    have h := sum_abs_comp_real_singleton_sub_le κ ((κ ^ n : Kernel α α) ∘ₘ ν) μ hm
    rw [hμ.def, Measure.comp_assoc, ← mul_def, ← pow_succ'] at h
    calc _ ≤ _ := h
      _ ≤ (1 - ∑ b, m b) * ((1 - ∑ b, m b) ^ n * ∑ a, |ν.real {a} - μ.real {a}|) :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (sum_le_one_of_forall_le μ hm))
      _ = _ := by ring

/-- A Markov kernel on a finite type whose rows dominate a function of positive total has at most
one invariant probability measure. -/
theorem Invariant.eq_of_forall_le_real_singleton (hμ : κ.Invariant μ) (hν : κ.Invariant ν)
    (hm : ∀ a b, m b ≤ (κ a).real {b}) (hpos : 0 < ∑ b, m b) : μ = ν := by
  have h := sum_abs_comp_real_singleton_sub_le κ μ ν hm
  rw [hμ.def, hν.def] at h
  have h0 : ∑ a, |μ.real {a} - ν.real {a}| = 0 :=
    le_antisymm (by nlinarith) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact Measure.ext_of_measureReal_singleton fun a ↦ sub_eq_zero.1 <| abs_eq_zero.1 <|
    (sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1 h0 a (mem_univ a)

/-- A Markov chain on a finite type whose kernel has rows dominating a function of positive total
converges, from any start, to its invariant probability measure. -/
theorem Invariant.tendsto_pow_comp_real_singleton (hμ : κ.Invariant μ) (ν : Measure α)
    [IsProbabilityMeasure ν] (hm : ∀ a b, m b ≤ (κ a).real {b}) (hpos : 0 < ∑ b, m b) (b : α) :
    Filter.Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel α α) ∘ₘ ν).real {b}) Filter.atTop
      (nhds (μ.real {b})) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.2 (sum_le_one_of_forall_le μ hm)) (by linarith)).mul_const
    (∑ a, |ν.real {a} - μ.real {a}|)
  rw [zero_mul] at hlim
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  exact (single_le_sum (f := fun b ↦ |((κ ^ n : Kernel α α) ∘ₘ ν).real {b} - μ.real {b}|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ b)).trans
    (hμ.sum_abs_pow_comp_real_singleton_sub_le ν hm n)

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem exists_forall_le_real_singleton [Nonempty α] {b : α} (hb : ∀ a, κ a {b} ≠ 0) :
    ∃ m : α → ℝ, (∀ a b, m b ≤ (κ a).real {b}) ∧ 0 < ∑ b, m b := by
  classical
  obtain ⟨a₀, -, ha₀⟩ := exists_min_image univ (fun a ↦ (κ a).real {b}) univ_nonempty
  refine ⟨Pi.single b ((κ a₀).real {b}), fun a b' ↦ ?_, ?_⟩
  · by_cases h : b' = b
    · subst h
      simpa using ha₀ a (mem_univ a)
    · simp [h]
  · simp only [sum_pi_single', mem_univ, ↓reduceIte]
    exact ENNReal.toReal_pos (hb a₀) (measure_ne_top _ _)

/-- A Markov kernel on a finite type with a state that every state reaches in one step has at
most one invariant probability measure. -/
theorem Invariant.eq_of_forall_apply_singleton_ne_zero (hμ : κ.Invariant μ) (hν : κ.Invariant ν)
    {b : α} (hb : ∀ a, κ a {b} ≠ 0) : μ = ν := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨m, hm, hpos⟩ := exists_forall_le_real_singleton hb
  exact hμ.eq_of_forall_le_real_singleton hν hm hpos

/-- A Markov chain on a finite type with a state that every state reaches in one step converges,
from any start, to its invariant probability measure. -/
theorem Invariant.tendsto_pow_comp_real_singleton_of_forall_ne_zero (hμ : κ.Invariant μ)
    (ν : Measure α) [IsProbabilityMeasure ν] {b : α} (hb : ∀ a, κ a {b} ≠ 0) (c : α) :
    Filter.Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel α α) ∘ₘ ν).real {c}) Filter.atTop
      (nhds (μ.real {c})) := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨m, hm, hpos⟩ := exists_forall_le_real_singleton hb
  exact hμ.tendsto_pow_comp_real_singleton ν hm hpos c

/-- When every row of the `k`th power of a Markov kernel on a finite type dominates `m`, the total
difference in mass between the chain after `n` steps and an invariant probability measure is at
most `(1 - ∑ b, m b) ^ (n / k)` times the difference at the start. -/
theorem Invariant.sum_abs_pow_comp_real_singleton_sub_le_of_pow (hμ : κ.Invariant μ)
    (ν : Measure α) [IsProbabilityMeasure ν] {k : ℕ} (hm : ∀ a b, m b ≤ ((κ ^ k) a).real {b})
    (n : ℕ) :
    ∑ b, |((κ ^ n : Kernel α α) ∘ₘ ν).real {b} - μ.real {b}| ≤
      (1 - ∑ b, m b) ^ (n / k) * ∑ a, |ν.real {a} - μ.real {a}| := by
  have h₂ := sum_abs_comp_real_singleton_sub_le_self (κ ^ (n % k))
    (((κ ^ k) ^ (n / k) : Kernel α α) ∘ₘ ν) μ
  have e : κ ^ (n % k) * (κ ^ k) ^ (n / k) = κ ^ n := by
    rw [← _root_.pow_mul, ← _root_.pow_add, Nat.mod_add_div]
  rw [(hμ.pow (n % k)).def, Measure.comp_assoc, ← mul_def, e] at h₂
  exact h₂.trans ((hμ.pow k).sum_abs_pow_comp_real_singleton_sub_le ν hm (n / k))

/-- A Markov chain on a finite type some power of whose kernel has rows dominating a function of
positive total converges, from any start, to its invariant probability measure. -/
theorem Invariant.tendsto_pow_comp_real_singleton_of_pow (hμ : κ.Invariant μ) (ν : Measure α)
    [IsProbabilityMeasure ν] {k : ℕ} (hk : k ≠ 0) (hm : ∀ a b, m b ≤ ((κ ^ k) a).real {b})
    (hpos : 0 < ∑ b, m b) (b : α) :
    Filter.Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel α α) ∘ₘ ν).real {b}) Filter.atTop
      (nhds (μ.real {b})) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ n / k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun j ↦
      ⟨j * k, fun n hn ↦ (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).2 hn⟩
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.2 (sum_le_one_of_forall_le μ hm)) (by linarith)).comp hdiv).mul_const
    (∑ a, |ν.real {a} - μ.real {a}|)
  rw [zero_mul] at hlim
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  exact (single_le_sum (f := fun b ↦ |((κ ^ n : Kernel α α) ∘ₘ ν).real {b} - μ.real {b}|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ b)).trans
    (hμ.sum_abs_pow_comp_real_singleton_sub_le_of_pow ν hm n)

/-- A Markov kernel on a finite type with a state that can follow itself and that every state
reaches has at most one invariant probability measure. -/
theorem Invariant.eq_of_exists_pow_apply_singleton_ne_zero (hμ : κ.Invariant μ)
    (hν : κ.Invariant ν) {b : α} (hbb : κ b {b} ≠ 0) (hb : ∀ a, ∃ n, (κ ^ n) a {b} ≠ 0) :
    μ = ν := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨k, -, hk⟩ := exists_pow_forall_apply_singleton_ne_zero hbb hb
  obtain ⟨m, hm, hpos⟩ := exists_forall_le_real_singleton hk
  exact (hμ.pow k).eq_of_forall_le_real_singleton (hν.pow k) hm hpos

/-- A Markov chain on a finite type with a state that can follow itself and that every state
reaches converges, from any start, to its invariant probability measure. -/
theorem Invariant.tendsto_pow_comp_real_singleton_of_exists_pow (hμ : κ.Invariant μ)
    (ν : Measure α) [IsProbabilityMeasure ν] {b : α} (hbb : κ b {b} ≠ 0)
    (hb : ∀ a, ∃ n, (κ ^ n) a {b} ≠ 0) (c : α) :
    Filter.Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel α α) ∘ₘ ν).real {c}) Filter.atTop
      (nhds (μ.real {c})) := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨k, hk0, hk⟩ := exists_pow_forall_apply_singleton_ne_zero hbb hb
  obtain ⟨m, hm, hpos⟩ := exists_forall_le_real_singleton hk
  exact hμ.tendsto_pow_comp_real_singleton_of_pow ν hk0 hm hpos c

end Convergence

end Finite

end ProbabilityTheory.Kernel
