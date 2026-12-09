module

public import Linglib.Core.Analysis.SpecialFunctions.Softmax
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Tilted measures on a finite type

On a finite type with measurable singletons, the tilt of a finite measure `μ` by `f` gives the
point `a` the mass `μ {a} * exp (f a) / ∑ b, μ {b} * exp (f b)`. For the counting measure this is
`Real.softmax f a`, which is positive, so every measure is absolutely continuous with respect to
a tilt of the counting measure.
-/

public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]

/-- On a finite type, the tilted measure at an atom is the atom's mass reweighted by the
exponential of `f` and renormalized. -/
theorem tilted_real_singleton (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (a : α) :
    (μ.tilted f).real {a} = μ.real {a} * Real.exp (f a) / ∑ b, μ.real {b} * Real.exp (f b) := by
  have hZ : 0 ≤ ∫ x, Real.exp (f x) ∂μ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [measureReal_def, tilted_apply, lintegral_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ), ← measureReal_def,
    integral_fintype .of_finite]
  simp only [smul_eq_mul]
  ring

instance [Nonempty α] (f : α → ℝ) : IsProbabilityMeasure (Measure.count.tilted f) :=
  isProbabilityMeasure_tilted .of_finite

/-- On a finite type every measure is absolutely continuous with respect to a tilt of the counting
measure, which gives every point positive mass. -/
theorem absolutelyContinuous_count_tilted (μ : Measure α) (f : α → ℝ) :
    μ ≪ Measure.count.tilted f :=
  (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [Measure.count_eq_zero_iff.1 hs, measure_empty]).trans
      (absolutelyContinuous_tilted .of_finite)

/-- On a finite type, the counting measure tilted by `f` gives each point its softmax
probability. -/
theorem count_tilted_real_singleton (f : α → ℝ) (a : α) :
    (Measure.count.tilted f).real {a} = Real.softmax f a := by
  simp [tilted_real_singleton, Real.softmax_apply]

end MeasureTheory
