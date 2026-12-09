module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Uniform
public import Linglib.Core.Data.Finset.Sort
public import Linglib.Logic.MeasurementTheory.CresswellDegree
public import Linglib.Logic.MeasurementTheory.Scale

/-!
# The universal scale

The relative rank of `d` in a finite set `S` of a linear order is `#{x ∈ S | x ≤ d} / #S`, the
share of `S` at or below `d`. A member of `S` with `k` members below it has relative rank
`(k + 1) / #S`, so the members of `S` take the values `1 / #S, …, 1` in their order.

A measure `μ : E → D` orders a finite comparison class `C` by a quasi-order whose classes are the
values `C.image μ`. Bale's universal degree of `x` is the relative rank of `μ x` among those
values, the position of the class of `x`. Universal degrees record positions and nothing else:
they depend only on the order the measure induces, so they are unchanged by an order embedding of
the scale, and on a comparison class two measures give the same universal degrees exactly when
they induce the same quasi-order. Two measures whose values on their comparison classes are the
same set compare by universal degree as they compare directly.

## Main definitions

* `Finset.relativeRank`: the share of a finite set at or below a point.
* `Finset.relativeRankOrderEmbedding`: the relative rank as an order embedding of the finite set
  into `ℚ`.
* `universalDegree`: the relative rank of the value of a measure among its values on a comparison
  class.

## Main results

* `Finset.relativeRank_coe`: the relative rank of a member is its rank plus one, over the number
  of members.
* `Finset.relativeRank_eq_uniformOfFinset_real`: the relative rank is the cumulative distribution
  function of the uniform measure on the finite set.
* `universalDegree_lt_iff`: on a comparison class, universal degrees are ordered as the measure
  orders its members.
* `factorsThrough_universalDegree`, `universalDegree_comp`: universal degrees depend only on the
  order the measure induces, and are invariant under an order embedding of the scale.
* `ker_universalDegree`: on a comparison class, two measures give the same universal degrees
  exactly when they order the class alike.
* `universalDegree_eq_iff`: two members of a comparison class share a universal degree exactly
  when they are indistinguishable under the restricted quasi-order.
* `universalDegree_lt_iff_of_image_eq`: two measures with the same values on their comparison
  classes compare by universal degree as they compare directly.
* `universalDegree_of_image_eq_Icc`: when the values are the numbers `1, …, N`, the universal
  degree is the value over `N`.

## Implementation notes

A comparison class is a `Finset`, Klein's comparison class made finite so that its classes can be
counted. The primary scale, the quotient of the restricted quasi-order, is read on `C.image μ`,
the values of the measure, which are its degrees in their order.

The relative rank is defined at every point of the order and not only at the members of the set,
so that a universal degree takes no proof of membership. It is the measure of `Set.Iic d` under
the uniform measure on the set, and a universal degree is that measure under the uniform measure
on the classes of the comparison class. The count is the definition and the measure a theorem
about it, so that a universal degree is computed by counting and carries no measurable structure
on the scale. It is rational and not a nonnegative
rational, as mathlib's `Finset.dens` is, since comparisons of universal degrees subtract and
divide them.

## References

* [bale-2008]
* [cresswell-1976]
* [klein-1980]
-/

@[expose] public section

open Finset MeasurementTheory

/-! ### Positions in a finite scale -/

namespace Finset

variable {D : Type*} [LinearOrder D] {S : Finset D} {d : D}

/-- The relative rank of `d` in a finite scale `S` is the share of `S` at or below it. -/
def relativeRank (S : Finset D) (d : D) : ℚ := #{x ∈ S | x ≤ d} / #S

/-- The relative rank of a member is its rank plus one, over the number of members. -/
theorem relativeRank_coe (c : S) : relativeRank S c = (S.rank c + 1) / #S := by
  rw [relativeRank, card_filter_le_coe, Nat.cast_add, Nat.cast_one]

theorem relativeRank_nonneg : 0 ≤ relativeRank S d :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem relativeRank_le_one : relativeRank S d ≤ 1 :=
  div_le_one_of_le₀ (mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

theorem relativeRank_pos (hd : d ∈ S) : 0 < relativeRank S d :=
  div_pos (mod_cast card_pos.2 ⟨d, mem_filter.2 ⟨hd, le_rfl⟩⟩) (mod_cast card_pos.2 ⟨d, hd⟩)

theorem relativeRank_mono (S : Finset D) : Monotone (relativeRank S) := fun a _ hab ↦
  div_le_div_of_nonneg_right
    (mod_cast card_le_card (monotone_filter_right S fun x _ (hx : x ≤ a) ↦ hx.trans hab))
    (Nat.cast_nonneg _)

theorem relativeRank_strictMonoOn (S : Finset D) : StrictMonoOn (relativeRank S) S :=
  fun a ha b hb hab ↦ by
    have hS : (0 : ℚ) < #S := mod_cast card_pos.2 ⟨a, ha⟩
    rw [relativeRank_coe ⟨a, ha⟩, relativeRank_coe ⟨b, hb⟩, div_lt_div_iff_of_pos_right hS,
      add_lt_add_iff_right]
    exact_mod_cast S.rank_strictMono (show (⟨a, ha⟩ : S) < ⟨b, hb⟩ from hab)

/-- The relative rank as an order embedding of a finite scale into the rationals. -/
def relativeRankOrderEmbedding (S : Finset D) : S ↪o ℚ :=
  .ofStrictMono (fun c ↦ relativeRank S c) fun a b h ↦ S.relativeRank_strictMonoOn a.2 b.2 h

@[simp] theorem relativeRankOrderEmbedding_apply (c : S) :
    S.relativeRankOrderEmbedding c = relativeRank S c :=
  rfl

theorem relativeRank_of_forall_le (hd : d ∈ S) (h : ∀ x ∈ S, x ≤ d) : relativeRank S d = 1 := by
  rw [relativeRank, filter_true_of_mem h, div_self]
  exact_mod_cast (card_pos.2 ⟨d, hd⟩).ne'

theorem relativeRank_of_forall_ge (hd : d ∈ S) (h : ∀ x ∈ S, d ≤ x) :
    relativeRank S d = 1 / #S := by
  rw [relativeRank, show S.filter (· ≤ d) = {d} by ext x; grind, card_singleton, Nat.cast_one]

theorem relativeRank_Icc {N n : ℕ} (hn : n ∈ Icc 1 N) : relativeRank (Icc 1 N) n = n / N := by
  rw [relativeRank, show (Icc 1 N).filter (· ≤ n) = Icc 1 n by ext k; grind]
  simp

theorem relativeRank_eq_uniformOfFinset_real [MeasurableSpace D] [MeasurableSingletonClass D]
    (S : Finset D) (d : D) :
    (relativeRank S d : ℝ) = (MeasureTheory.Measure.uniformOfFinset S).real (Set.Iic d) := by
  rw [MeasureTheory.Measure.real, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, relativeRank]
  simp

end Finset

/-! ### Universal degrees -/

section Universal

variable {D D' E F : Type*} [LinearOrder D] [DecidableEq D] [LinearOrder D'] [DecidableEq D']

/-- The universal degree of `x` under the measure `μ` on the comparison class `C` is the relative
rank of its class among the classes of `C`. -/
def universalDegree (μ : E → D) (C : Finset E) (x : E) : ℚ := relativeRank (C.image μ) (μ x)

variable {μ : E → D} {C C' : Finset E} {x y : E}

theorem universalDegree_pos (hx : x ∈ C) : 0 < universalDegree μ C x :=
  relativeRank_pos (mem_image_of_mem μ hx)

theorem universalDegree_le_one : universalDegree μ C x ≤ 1 :=
  relativeRank_le_one

theorem universalDegree_lt_iff (hx : x ∈ C) (hy : y ∈ C) :
    universalDegree μ C x < universalDegree μ C y ↔ μ x < μ y :=
  (relativeRank_strictMonoOn (C.image μ)).lt_iff_lt (mem_image_of_mem μ hx) (mem_image_of_mem μ hy)

/-- Universal degrees are invariant under any order embedding of the scale. -/
@[simp] theorem universalDegree_comp (f : D ↪o D') (μ : E → D) (C : Finset E) :
    universalDegree (f ∘ μ) C = universalDegree μ C := by
  funext x
  simp only [universalDegree, relativeRank, ← image_image, filter_image, Function.comp_apply,
    f.le_iff_le, card_image_of_injective _ f.injective]

private theorem card_image_le_of_eq_imp {D₁ D₂ : Type*} [DecidableEq D₁] [DecidableEq D₂]
    [Nonempty E] {T : Finset E} (f : E → D₁) (g : E → D₂)
    (h : ∀ a ∈ T, ∀ b ∈ T, g a = g b → f a = f b) : #(T.image f) ≤ #(T.image g) := by
  refine card_le_card_of_injOn (fun d ↦ g (Function.invFunOn f T d)) ?_ ?_
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hd
    exact mem_image_of_mem g (Function.invFunOn_mem ⟨a, ha, rfl⟩)
  · intro d hd d' hd' hdd
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hd
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hd'
    rw [← Function.invFunOn_eq (f := f) ⟨a, ha, rfl⟩, ← Function.invFunOn_eq (f := f) ⟨b, hb, rfl⟩]
    exact h _ (Function.invFunOn_mem ⟨a, ha, rfl⟩) _ (Function.invFunOn_mem ⟨b, hb, rfl⟩) hdd

theorem universalDegree_eq_of_forall_le_iff {ν : E → D'}
    (h : ∀ a ∈ C, ∀ b ∈ C, μ a ≤ μ b ↔ ν a ≤ ν b) (hx : ∀ a ∈ C, μ a ≤ μ x ↔ ν a ≤ ν x) :
    universalDegree μ C x = universalDegree ν C x := by
  have : Nonempty E := ⟨x⟩
  have card_image : ∀ T ⊆ C, #(T.image μ) = #(T.image ν) := fun T hT ↦
    have heq : ∀ a ∈ T, ∀ b ∈ T, μ a = μ b ↔ ν a = ν b := fun a ha b hb ↦ by grind
    (card_image_le_of_eq_imp μ ν fun a ha b hb ↦ (heq a ha b hb).2).antisymm
      (card_image_le_of_eq_imp ν μ fun a ha b hb ↦ (heq a ha b hb).1)
  rw [universalDegree, universalDegree, relativeRank, relativeRank, filter_image, filter_image,
    card_image _ (filter_subset _ _), card_image C subset_rfl,
    filter_congr fun a ha ↦ hx a ha]

theorem universalDegree_congr {ν : E → D'} (h : ∀ a ∈ C, ∀ b ∈ C, μ a ≤ μ b ↔ ν a ≤ ν b)
    (hx : x ∈ C) : universalDegree μ C x = universalDegree ν C x :=
  universalDegree_eq_of_forall_le_iff h fun a ha ↦ h a ha x hx

/-- Universal degrees depend only on the order the measure induces. -/
theorem factorsThrough_universalDegree (C : Finset E) :
    Function.FactorsThrough (fun μ : E → D ↦ universalDegree μ C) fun μ ↦ μ ⁻¹'o (· ≤ ·) :=
  factorsThrough_preimage_le_iff.2 fun _ _ h ↦ funext fun x ↦
    universalDegree_eq_of_forall_le_iff (fun a _ b _ ↦ h a b) fun a _ ↦ h a x

/-- On a comparison class, universal degrees are a complete invariant of the quasi-order a
measure induces, so two measures give the same universal degrees exactly when they order the
class alike. -/
theorem ker_universalDegree (C : Finset E) :
    Setoid.ker (fun (μ : E → D) (x : C) ↦ universalDegree μ C x) =
      Setoid.ker fun (μ : E → D) (a b : C) ↦ μ a ≤ μ b := by
  ext μ ν
  simp only [Setoid.ker_def, funext_iff, eq_iff_iff]
  refine ⟨fun h a b ↦ ?_, fun h x ↦ universalDegree_congr (fun a ha b hb ↦ h ⟨a, ha⟩ ⟨b, hb⟩) x.2⟩
  rw [← not_lt, ← not_lt, ← universalDegree_lt_iff (μ := μ) b.2 a.2,
    ← universalDegree_lt_iff (μ := ν) b.2 a.2, h a, h b]

/-- Two members of a comparison class share a universal degree exactly when they are
equivalent in [cresswell-1976]'s sense under the restricted quasi-order. -/
theorem universalDegree_eq_iff (hx : x ∈ C) (hy : y ∈ C) :
    universalDegree μ C x = universalDegree μ C y ↔
      cresswellSetoid (fun a b : C ↦ μ b ≤ μ a) ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [universalDegree, universalDegree,
    (relativeRank_strictMonoOn _).injOn.eq_iff (mem_image_of_mem μ hx) (mem_image_of_mem μ hy),
    cresswellSetoid_eq_ker_of_le (μ := fun a : C ↦ μ a) fun _ _ ↦ .rfl]
  rfl

theorem universalDegree_lt_iff_of_image_eq {ν : F → D} {C' : Finset F} {y : F}
    (h : C.image μ = C'.image ν) (hx : x ∈ C) (hy : y ∈ C') :
    universalDegree μ C x < universalDegree ν C' y ↔ μ x < ν y := by
  rw [universalDegree, universalDegree, h]
  exact (relativeRank_strictMonoOn _).lt_iff_lt (h ▸ mem_image_of_mem μ hx)
    (mem_image_of_mem ν hy)

theorem universalDegree_eq_of_image_eq (h : C.image μ = C'.image μ) :
    universalDegree μ C = universalDegree μ C' :=
  funext fun _ ↦ by rw [universalDegree, universalDegree, h]

theorem universalDegree_of_forall_le (hx : x ∈ C) (h : ∀ y ∈ C, μ y ≤ μ x) :
    universalDegree μ C x = 1 :=
  relativeRank_of_forall_le (mem_image_of_mem μ hx) fun _ hd ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hd; exact h y hy

theorem universalDegree_of_forall_ge (hx : x ∈ C) (h : ∀ y ∈ C, μ x ≤ μ y) :
    universalDegree μ C x = 1 / #(C.image μ) :=
  relativeRank_of_forall_ge (mem_image_of_mem μ hx) fun _ hd ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hd; exact h y hy

theorem universalDegree_of_image_eq_Icc {μ : E → ℕ} {N : ℕ} (h : C.image μ = Icc 1 N)
    (hx : x ∈ C) : universalDegree μ C x = μ x / N := by
  rw [universalDegree, h, relativeRank_Icc (h ▸ mem_image_of_mem μ hx)]

end Universal
