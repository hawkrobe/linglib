module

public import Linglib.Logic.ComparativeProbability.Representability
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Scott's cancellation condition

This file defines Scott's cancellation condition. Two families of events `x₀, …, xₙ` and
`y₀, …, yₙ` are *balanced* when every state lies in as many `xᵢ` as `yᵢ`, that is, when the
indicator functions of the two families have the same sum,
`∑ i, (x i).indicator 1 = ∑ i, (y i).indicator 1`. Cancellation says that when the families are
balanced and `xᵢ ≿ yᵢ` for every `i > 0`, then `y₀ ≿ x₀`.

A relation satisfying cancellation is reflexive, transitive and qualitatively additive, so a
nontrivial total one that puts every set above `∅` satisfies de Finetti's axioms. Balanced
families of measurable sets have the same total measure, so the order a finite measure induces
on a discrete measurable space satisfies cancellation. On a finite carrier these conditions
characterize representability (`Scott.lean`).

## Main definitions

* `ComparativeProbability.Cancellation`: Scott's cancellation condition.

## Main results

* `ComparativeProbability.Cancellation.isPreorder`,
  `ComparativeProbability.Cancellation.isQualitativeAdditive`: cancellation alone gives a
  qualitatively additive preorder.
* `ComparativeProbability.Cancellation.isQualitativeProbability`: cancellation gives de Finetti's
  axioms.
* `MeasureTheory.sum_measure_eq_of_balanced`: balanced families have equal total measure.
* `MeasureTheory.Measure.cancellation`, `ComparativeProbability.Representable.cancellation`:
  soundness.
* `MeasureTheory.Measure.not_asymmRel_of_balanced`: a balanced family of comparisons is never
  satisfied with one strict.

## Implementation notes

Balance is an equation in `W → ℕ`, the form in which [scott-1964] states it for vectors of the
space of real functions on the atoms. Natural-number coefficients lose nothing, since each side
counts sets, and leave instances to `decide` and `omega`.

## References

* [scott-1964]
* [kraft-pratt-seidenberg-1959]
-/

@[expose] public section

namespace ComparativeProbability

variable {W : Type*} {r : Set W → Set W → Prop}

/-- **Scott's cancellation condition** (4_B): whenever every state lies in as many of
`x₀, …, xₙ` as of `y₀, …, yₙ`, and `xᵢ ≿ yᵢ` for every `i > 0`, then `y₀ ≿ x₀`
([scott-1964], p. 246). -/
def Cancellation (r : Set W → Set W → Prop) : Prop :=
  ∀ (n : ℕ) (x y : Fin (n + 1) → Set W),
    ∑ i, (x i).indicator 1 = ∑ i, (y i).indicator (1 : W → ℕ) →
      (∀ i : Fin n, r (x i.succ) (y i.succ)) → r (y 0) (x 0)

/-! ### De Finetti's axioms from cancellation -/

/-- A relation satisfying cancellation is a preorder. -/
theorem Cancellation.isPreorder (h : Cancellation r) : IsPreorder (Set W) r where
  refl A := h 0 ![A] ![A] rfl nofun
  trans A B C hab hbc := h 2 ![C, A, B] ![A, B, C]
    (funext fun s ↦ by
      simp only [Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; omega)
    (fun i ↦ by fin_cases i; exacts [hab, hbc])

/-- A relation satisfying cancellation is qualitatively additive. -/
theorem Cancellation.isQualitativeAdditive (h : Cancellation r) : IsQualitativeAdditive r where
  qadd A B :=
    ⟨fun hab ↦ h 1 ![B \ A, A] ![A \ B, B] (funext fun s ↦ by
        by_cases hA : s ∈ A <;> by_cases hB : s ∈ B <;> simp [Fin.sum_univ_succ, hA, hB])
        (fun i ↦ by fin_cases i; exact hab),
      fun hd ↦ h 1 ![B, A \ B] ![A, B \ A] (funext fun s ↦ by
        by_cases hA : s ∈ A <;> by_cases hB : s ∈ B <;> simp [Fin.sum_univ_succ, hA, hB])
        (fun i ↦ by fin_cases i; exact hd)⟩

/-- Cancellation gives de Finetti's axioms to a nontrivial total relation that puts every set at
least as high as `∅`. These are the conditions of Scott's theorem ([scott-1964], p. 246). -/
theorem Cancellation.isQualitativeProbability [IsNontrivial r] [Std.Total r]
    (h : Cancellation r) (hnn : ∀ A, r A ∅) : IsQualitativeProbability r :=
  have := h.isPreorder
  have := h.isQualitativeAdditive
  { rel_bot' := hnn }

/-! ### Measures satisfy cancellation -/

section

open MeasureTheory

variable [MeasurableSpace W] (μ : Measure W) {ι : Type*} [Fintype ι] {A B : ι → Set W}

/-- Balanced families of measurable sets have equal total measure. -/
theorem _root_.MeasureTheory.sum_measure_eq_of_balanced (hA : ∀ i, MeasurableSet (A i))
    (hB : ∀ i, MeasurableSet (B i))
    (hbal : ∑ i, (A i).indicator 1 = ∑ i, (B i).indicator (1 : W → ℕ)) :
    ∑ i, μ (A i) = ∑ i, μ (B i) := by
  have key {C : ι → Set W} (hC : ∀ i, MeasurableSet (C i)) :
      ∑ i, μ (C i) = ∫⁻ s, ((∑ i, (C i).indicator (1 : W → ℕ)) s : ℕ) ∂μ := by
    simp_rw [← lintegral_indicator_one (hC _)]
    rw [← lintegral_finsetSum _ fun i _ ↦ measurable_one.indicator (hC i)]
    exact lintegral_congr fun s ↦ by simp [Set.indicator]
  rw [key hA, key hB, hbal]

variable [DiscreteMeasurableSpace W] [IsFiniteMeasure μ]

private lemma sum_measureReal_eq_of_balanced
    (hbal : ∑ i, (A i).indicator 1 = ∑ i, (B i).indicator (1 : W → ℕ)) :
    ∑ i, μ.real (A i) = ∑ i, μ.real (B i) := by
  simp_rw [measureReal_def, ← ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ _,
    sum_measure_eq_of_balanced μ (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete) hbal]

/-- The order a finite measure induces satisfies cancellation, since a balanced pair of families
has equal total measure on its two sides. -/
theorem _root_.MeasureTheory.Measure.cancellation : Cancellation (μ ⁻¹'o (· ≥ ·)) := by
  intro n x y hbal hprem
  have hsum := sum_measureReal_eq_of_balanced μ hbal
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ μ.preimage_ge_iff_real.mp (hprem i)
  rw [μ.preimage_ge_iff_real]
  linarith

/-- In the order a finite measure induces, the comparisons `A i ≿ B i` of a balanced family, every
state lying in as many `A i` as `B i`, cannot all hold with one strict. -/
theorem _root_.MeasureTheory.Measure.not_asymmRel_of_balanced
    (hbal : ∑ i, (A i).indicator 1 = ∑ i, (B i).indicator (1 : W → ℕ))
    (hle : ∀ i, (μ ⁻¹'o (· ≥ ·)) (A i) (B i)) (i : ι) : ¬AsymmRel (μ ⁻¹'o (· ≥ ·)) (A i) (B i) :=
  fun h ↦ (Finset.sum_lt_sum (fun j _ ↦ μ.preimage_ge_iff_real.mp (hle j))
    ⟨i, Finset.mem_univ _, μ.asymmRel_preimage_ge_iff_real.mp h⟩).ne'
    (sum_measureReal_eq_of_balanced μ hbal)

end

/-- A representable relation satisfies cancellation, the soundness half of Scott's theorem. -/
theorem Representable.cancellation [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (h : Representable r) : Cancellation r := by
  obtain ⟨μ, _, rfl⟩ := h
  exact μ.cancellation

end ComparativeProbability
