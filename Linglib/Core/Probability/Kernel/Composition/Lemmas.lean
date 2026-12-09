/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Measure.Dirac
public import Linglib.Core.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Marginals of a joint pushed through a parallel composition

Pushing a product measure through `η ∥ₖ η'` pushes each factor through its kernel. Pushing a joint
measure on `α × β` through `Kernel.id ∥ₖ η` keeps the first marginal and composes the second with
`η`. The joint is disintegrated as `ρ.fst ⊗ₘ ρ.condKernel`. Conditioning a joint `μ ⊗ₘ κ` on an
event and keeping the first coordinate reweights `μ` by the mass each row of `κ` gives the event's
section, and normalizes; conditioning it on the first coordinate conditions `μ` and keeps `κ`. On
finite types, a composition, a composition-product and a joint pushed through `Kernel.id ∥ₖ η` are
computed at atoms, the composition with two terms when the input measure is carried by two points;
an atom is charged by a composition exactly when some charged atom of the input emits it, so the
support relation of a kernel, relating a point to the atoms its row charges, takes composition of
kernels to composition of relations and the identity kernel to equality; and each row of a kernel
charged by the input measure is absolutely continuous with respect to the output marginal. The
powers of a Markov kernel, in mathlib's monoid of kernels under composition, are Markov kernels.
`[UPSTREAM]` candidate for `Mathlib/Probability/Kernel/Composition/Lemmas.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace MeasureTheory.Measure

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

theorem parallelComp_comp_prod (η : Kernel α γ) [IsSFiniteKernel η] (η' : Kernel β δ)
    [IsSFiniteKernel η'] (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν] :
    (η ∥ₖ η') ∘ₘ (μ.prod ν) = (η ∘ₘ μ).prod (η' ∘ₘ ν) := by
  calc (η ∥ₖ η') ∘ₘ (μ.prod ν)
      = ((η ∥ₖ η') ∘ₖ (Kernel.const Unit μ ×ₖ Kernel.const Unit ν)) () := by
        rw [Kernel.comp_apply, Kernel.prod_apply, Kernel.const_apply, Kernel.const_apply]
    _ = (η ∘ₘ μ).prod (η' ∘ₘ ν) := by
        rw [Kernel.parallelComp_comp_prod, Kernel.prod_apply, Kernel.comp_apply,
          Kernel.comp_apply, Kernel.const_apply, Kernel.const_apply]

section Marginals

variable (η : Kernel β γ) [IsMarkovKernel η]

variable [StandardBorelSpace β] [Nonempty β] (ρ : Measure (α × β)) [IsFiniteMeasure ρ]

theorem fst_parallelComp_id_comp : ((Kernel.id ∥ₖ η) ∘ₘ ρ).fst = ρ.fst := by
  conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
  rw [parallelComp_comp_compProd, fst_compProd]

theorem snd_parallelComp_id_comp : ((Kernel.id ∥ₖ η) ∘ₘ ρ).snd = η ∘ₘ ρ.snd := by
  conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
  rw [parallelComp_comp_compProd, snd_compProd, ← comp_assoc, ← snd_compProd ρ.fst ρ.condKernel,
    ρ.disintegrate ρ.condKernel]

end Marginals

/-! ### Atoms -/

section Atoms

theorem comp_apply_singleton_ne_zero [MeasurableSingletonClass β] (κ : Kernel α β)
    (μ : Measure α) {a : α} {b : β} (hμ : μ {a} ≠ 0) (hκ : κ a {b} ≠ 0) : (κ ∘ₘ μ) {b} ≠ 0 := by
  rw [bind_apply (.singleton b) (Kernel.aemeasurable _), ← pos_iff_ne_zero,
    lintegral_pos_iff_support (Kernel.measurable_coe _ (.singleton b))]
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hμ) (measure_mono (Set.singleton_subset_iff.mpr hκ))

variable [MeasurableSingletonClass α] [MeasurableSingletonClass β]

theorem comp_apply_singleton [Fintype α] (κ : Kernel α β) (μ : Measure α) (b : β) :
    (κ ∘ₘ μ) {b} = ∑ a, μ {a} * κ a {b} := by
  rw [bind_apply (.singleton b) (Kernel.aemeasurable _), lintegral_fintype]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

theorem comp_apply_singleton_ne_zero_iff [Fintype α] (κ : Kernel α β) (μ : Measure α) {b : β} :
    (κ ∘ₘ μ) {b} ≠ 0 ↔ ∃ a, μ {a} ≠ 0 ∧ κ a {b} ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨_, ha, hb⟩ ↦ comp_apply_singleton_ne_zero κ μ ha hb⟩
  rw [comp_apply_singleton] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩

theorem comp_real_singleton [Fintype α] (κ : Kernel α β) [IsFiniteKernel κ] (μ : Measure α)
    [IsFiniteMeasure μ] (b : β) : (κ ∘ₘ μ).real {b} = ∑ a, μ.real {a} * (κ a).real {b} := by
  rw [measureReal_def, comp_apply_singleton,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, measureReal_def]

theorem comp_real_singleton_eq_integral [Fintype α] (κ : Kernel α β) [IsFiniteKernel κ]
    (μ : Measure α) [IsFiniteMeasure μ] (b : β) : (κ ∘ₘ μ).real {b} = ∫ a, (κ a).real {b} ∂μ := by
  rw [comp_real_singleton, integral_fintype .of_finite]; rfl

section Pair

variable [Fintype α] (κ : Kernel α β) (μ : Measure α) {a a' : α} (hne : a ≠ a')
  (hsupp : ∀ c, μ {c} ≠ 0 → c = a ∨ c = a')
include hne hsupp

theorem comp_real_singleton_of_pair [IsFiniteMeasure μ] [IsFiniteKernel κ] (b : β) :
    (κ ∘ₘ μ).real {b} = μ.real {a} * (κ a).real {b} + μ.real {a'} * (κ a').real {b} := by
  rw [comp_real_singleton]
  exact Fintype.sum_eq_add a a' hne fun c hc ↦ by
    rw [measureReal_def, of_not_not (mt (hsupp c) (not_or.mpr hc)), ENNReal.toReal_zero, zero_mul]

theorem comp_apply_singleton_ne_zero_of_pair [IsProbabilityMeasure μ] {b : β} (hκa : κ a {b} ≠ 0)
    (hκa' : κ a' {b} ≠ 0) : (κ ∘ₘ μ) {b} ≠ 0 := by
  obtain ha | ha := eq_or_ne (μ {a}) 0
  · refine comp_apply_singleton_ne_zero κ μ (fun ha' ↦ ?_) hκa'
    have h1 := measureReal_singleton_add_singleton_of_pair μ hne hsupp
    rw [measureReal_def, measureReal_def, ha, ha'] at h1
    simp at h1
  · exact comp_apply_singleton_ne_zero κ μ ha hκa

end Pair

theorem compProd_apply_singleton (μ : Measure α) [SFinite μ] (κ : Kernel α β)
    [IsSFiniteKernel κ] (a : α) (b : β) : (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  rw [compProd_apply (.singleton _)]
  have h : (fun a' ↦ κ a' (Prod.mk a' ⁻¹' {(a, b)})) = ({a} : Set α).indicator fun _ ↦ κ a {b} := by
    ext a'
    by_cases ha : a' = a
    · subst ha
      simp [Set.preimage]
    · simp [Set.preimage, ha]
  rw [h, lintegral_indicator (.singleton a), setLIntegral_const, mul_comm]

theorem compProd_real_singleton (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β)
    [IsFiniteKernel κ] (a : α) (b : β) : (μ ⊗ₘ κ).real {(a, b)} = μ.real {a} * (κ a).real {b} := by
  simp [measureReal_def, compProd_apply_singleton]

variable [Fintype α] [Fintype β] [MeasurableSingletonClass γ]

theorem parallelComp_id_comp_apply_singleton (ρ : Measure (α × β)) (η : Kernel β γ)
    [IsSFiniteKernel η] (a : α) (c : γ) :
    (((Kernel.id : Kernel α α) ∥ₖ η) ∘ₘ ρ) {(a, c)} = ∑ b, ρ {(a, b)} * η b {c} := by
  classical
  rw [comp_eq_sum_of_countable, Measure.sum_apply _ (.singleton _), tsum_fintype,
    Fintype.sum_prod_type]
  simp only [smul_apply, Kernel.parallelComp_apply, Kernel.id_apply,
    Measure.prod_apply_singleton, dirac_apply' _ (.singleton _), smul_eq_mul, Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem parallelComp_id_comp_real_singleton (ρ : Measure (α × β)) [IsFiniteMeasure ρ]
    (η : Kernel β γ) [IsFiniteKernel η] (a : α) (c : γ) :
    (((Kernel.id : Kernel α α) ∥ₖ η) ∘ₘ ρ).real {(a, c)}
      = ∑ b, ρ.real {(a, b)} * (η b).real {c} := by
  rw [measureReal_def, parallelComp_id_comp_apply_singleton,
    ENNReal.toReal_sum fun b _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, measureReal_def]

end Atoms

/-! ### Conditioning on an event -/

section Event

variable (μ : Measure α) [SFinite μ] {s : Set (α × β)}

theorem fst_restrict_compProd (κ : Kernel α β) [IsSFiniteKernel κ] (hs : MeasurableSet s) :
    ((μ ⊗ₘ κ).restrict s).fst = μ.withDensity fun a ↦ κ a (Prod.mk a ⁻¹' s) := by
  ext t ht
  rw [fst_apply ht, restrict_apply (measurable_fst ht), withDensity_apply _ ht,
    compProd_apply ((measurable_fst ht).inter hs), ← lintegral_indicator ht]
  congr with a
  by_cases ha : a ∈ t <;> simp [Set.preimage_inter, Set.preimage_preimage, ha]

/-- Conditioning a joint on an event and keeping the first coordinate reweights the first
marginal by the mass each row gives the event's section, and normalizes. -/
theorem fst_cond_compProd (κ : Kernel α β) [IsSFiniteKernel κ] (hs : MeasurableSet s) :
    ((μ ⊗ₘ κ)[|s]).fst = (μ.withDensity fun a ↦ κ a (Prod.mk a ⁻¹' s))[|Set.univ] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, restrict_univ, withDensity_apply _ .univ,
    restrict_univ, fst, Measure.map_smul _ measurable_fst.aemeasurable, ← fst,
    fst_restrict_compProd μ κ hs, compProd_apply hs]

theorem fst_cond_prod (ν : Measure β) [SFinite ν] (hs : MeasurableSet s) :
    ((μ.prod ν)[|s]).fst = (μ.withDensity fun a ↦ ν (Prod.mk a ⁻¹' s))[|Set.univ] := by
  rw [← compProd_const, fst_cond_compProd μ _ hs]
  rfl

theorem restrict_preimage_fst_compProd (κ : Kernel α β) [IsSFiniteKernel κ] {t : Set α}
    (ht : MeasurableSet t) : (μ ⊗ₘ κ).restrict (Prod.fst ⁻¹' t) = μ.restrict t ⊗ₘ κ := by
  ext s hs
  rw [restrict_apply hs, compProd_apply (hs.inter (measurable_fst ht)), compProd_apply hs,
    ← lintegral_indicator ht]
  congr with a
  by_cases ha : a ∈ t <;> simp [Set.preimage_inter, Set.preimage_preimage, ha]

/-- Conditioning a joint on its first coordinate conditions the first marginal and keeps the
kernel. -/
theorem cond_preimage_fst_compProd (κ : Kernel α β) [IsMarkovKernel κ] {t : Set α}
    (ht : MeasurableSet t) : (μ ⊗ₘ κ)[|Prod.fst ⁻¹' t] = μ[|t] ⊗ₘ κ := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, restrict_preimage_fst_compProd μ κ ht,
    compProd_smul_left, ← fst_apply ht, fst_compProd]

/-- Conditioning a joint on a value of its first coordinate puts the point mass there in place of
the first marginal. -/
theorem cond_preimage_fst_singleton_compProd [MeasurableSingletonClass α] (κ : Kernel α β)
    [IsMarkovKernel κ] {a : α} (h₀ : μ {a} ≠ 0) (h : μ {a} ≠ ⊤) :
    (μ ⊗ₘ κ)[|Prod.fst ⁻¹' {a}] = dirac a ⊗ₘ κ := by
  rw [cond_preimage_fst_compProd μ κ (.singleton a), ProbabilityTheory.cond, restrict_singleton,
    smul_smul, ENNReal.inv_mul_cancel h₀ h, one_smul]

end Event

section Fiber

variable [Fintype α] [MeasurableSingletonClass α] [Fintype β] [MeasurableSingletonClass β]
  (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]

theorem integral_compProd_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : α × β → E) :
    ∫ z, f z ∂(μ ⊗ₘ κ) = ∑ a, μ.real {a} • ∫ b, f (a, b) ∂(κ a) := by
  rw [integral_fintype .of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_fintype .of_finite, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [compProd_real_singleton, mul_smul]

omit [Fintype α] [Fintype β] [MeasurableSingletonClass β] in
theorem map_snd_cond_fst_compProd {a : α} (ha : μ {a} ≠ 0) :
    ((μ ⊗ₘ κ)[|Prod.fst ⁻¹' {a}]).map Prod.snd = κ a := by
  rw [cond_preimage_fst_singleton_compProd μ κ ha (measure_ne_top _ _), ← snd, snd_compProd,
    dirac_bind κ.measurable]

end Fiber


end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem one_def : (1 : Kernel α α) = Kernel.id := rfl

theorem mul_def (κ η : Kernel α α) : κ * η = κ ∘ₖ η := rfl

/-- The powers of a Markov kernel are Markov kernels. -/
instance IsMarkovKernel.pow (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (κ ^ n) := by
  induction n with
  | zero => rw [pow_zero, one_def]; infer_instance
  | succ n ih => rw [pow_succ, mul_def]; infer_instance

theorem comp_apply_singleton [Fintype β] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] (η : Kernel β γ) (κ : Kernel α β) (a : α) (c : γ) :
    (η ∘ₖ κ) a {c} = ∑ b, κ a {b} * η b {c} := by
  rw [comp_apply, Measure.comp_apply_singleton]

theorem comp_apply_singleton_ne_zero_iff [Fintype β] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] (η : Kernel β γ) (κ : Kernel α β) {a : α} {c : γ} :
    (η ∘ₖ κ) a {c} ≠ 0 ↔ ∃ b, κ a {b} ≠ 0 ∧ η b {c} ≠ 0 := by
  rw [comp_apply, Measure.comp_apply_singleton_ne_zero_iff]

/-- The support relation of a kernel relates a point to each point its row charges. -/
def supportRel (κ : Kernel α β) (a : α) (b : β) : Prop := κ a {b} ≠ 0

@[simp] theorem supportRel_iff {κ : Kernel α β} {a : α} {b : β} :
    κ.supportRel a b ↔ κ a {b} ≠ 0 := .rfl

theorem supportRel_id [MeasurableSingletonClass α] : (Kernel.id : Kernel α α).supportRel = Eq := by
  ext a b
  simp [Kernel.id_apply]

/-- The support relation of a composite of kernels is the composite of their support relations. -/
theorem supportRel_comp [Fintype β] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (η : Kernel β γ) (κ : Kernel α β) :
    (η ∘ₖ κ).supportRel = Relation.Comp κ.supportRel η.supportRel := by
  ext a c
  exact comp_apply_singleton_ne_zero_iff η κ

theorem comp_real_singleton [Fintype β] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] (η : Kernel β γ) [IsFiniteKernel η] (κ : Kernel α β)
    [IsFiniteKernel κ] (a : α) (c : γ) :
    ((η ∘ₖ κ) a).real {c} = ∑ b, (κ a).real {b} * (η b).real {c} := by
  rw [comp_apply, Measure.comp_real_singleton]

theorem absolutelyContinuous_comp [Fintype α] [MeasurableSingletonClass α] (κ : Kernel α β)
    (μ : Measure α) {a : α} (ha : μ {a} ≠ 0) : κ a ≪ κ ∘ₘ μ :=
  ae_iff_of_countable.1 Measure.absolutelyContinuous_comp_of_countable a ha

end ProbabilityTheory.Kernel
