module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Linglib.Core.Algebra.Order.Archimedean.Hom
public import Linglib.Logic.MeasurementTheory.Invariance

/-!
# Extensive measurement

Quantities that can be added and compared, such as lengths with their differences, form an ordered
group, and a measure of them is an additive, order-preserving, injective map into the reals. An
Archimedean ordered group has one (`Archimedean.exists_orderAddMonoidHom_real_injective`, Hölder's
theorem), which fixes a unit. The similarities are the changes of scale of extensive measurement.

## Main results

* `MeasurementTheory.exists_mem_similarity_eq_comp`: two additive measures of an ordered group
  differ by a similarity.
* `MeasurementTheory.exists_orderAddMonoidHom_eq_comp`: a similarity carries an additive measure to
  an additive measure.
* `MeasurementTheory.orderAddMonoidHom_apply_eq_mul_iff`: a ratio between two quantities is the same
  under any two additive measures.

## Implementation notes

The quantities are an ordered additive group, the case of Hölder's theorem, to which [krantz-1971]
reduce a closed extensive structure: a weakly ordered set with a concatenation that is associative
only up to equivalence and has no inverses.

## TODO

* The representation and uniqueness theorems for a closed extensive structure in that sense, by way
  of its group of differences.

## References

* [krantz-1971]
-/

@[expose] public section

open Function

namespace MeasurementTheory

variable {M : Type*} [AddCommGroup M] [LinearOrder M]

/-- A similarity carries an additive measure of an ordered group to an additive measure. -/
-- [krantz-1971] Theorem 2.5, p. 53
theorem exists_orderAddMonoidHom_eq_comp (f : M →+o ℝ) (hf : Injective f) {u : ℝ ≃o ℝ}
    (hu : u ∈ (similarity : Set (ℝ ≃o ℝ))) : ∃ g : M →+o ℝ, Injective g ∧ ⇑g = u ∘ f := by
  obtain ⟨c, hc, hu⟩ := hu
  refine ⟨⟨(AddMonoidHom.mulLeft c).comp (f : M →+ ℝ), fun x y h ↦
    mul_le_mul_of_nonneg_left (OrderHomClass.mono f h) hc.le⟩,
    fun x y h ↦ hf (mul_left_cancel₀ hc.ne' h), funext fun x ↦ (hu (f x)).symm⟩

variable [IsOrderedAddMonoid M]

/-- Two additive measures of an ordered group differ by a similarity. -/
-- [krantz-1971] Theorem 2.5, p. 53
theorem exists_mem_similarity_eq_comp (f g : M →+o ℝ) (hf : Injective f) (hg : Injective g) :
    ∃ u ∈ (similarity : Set (ℝ ≃o ℝ)), ⇑g = u ∘ f := by
  obtain ⟨c, hc, h⟩ := f.exists_pos_forall_eq_mul g hf hg
  exact ⟨OrderIso.mulLeft₀ c hc, ⟨c, hc, fun t ↦ by simp⟩, funext fun x ↦ by simp [h]⟩

/-- A ratio between two quantities is the same under any two additive measures of them, so ratios
are meaningful in extensive measurement. -/
theorem orderAddMonoidHom_apply_eq_mul_iff (f g : M →+o ℝ) (hf : Injective f) (hg : Injective g)
    (x y : M) (n : ℝ) : g x = n * g y ↔ f x = n * f y := by
  obtain ⟨c, hc, h⟩ := f.exists_pos_forall_eq_mul g hf hg
  rw [h, h, mul_left_comm, mul_right_inj' hc.ne']

end MeasurementTheory
