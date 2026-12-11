module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Group.OrderIso
public import Linglib.Logic.MeasurementTheory.Invariance

/-!
# Ratios and differences under changes of scale

A factor phrase (*twice as tall*) says that one degree is another scaled by a ratio, `x = n * y`,
and a differential (*3 inches taller*) that it is another moved by a difference, `x = d + y`. A
statement about measures is meaningful on a scale when it is invariant under every change of that
scale. This file determines which changes of scale preserve a ratio or a difference between two
degrees, and so on which scales each statement is meaningful.

## Main results

* `forall_apply_eq_smul_apply_iff`: an injective change of scale carries the ratio `n` between any
  two degrees to the ratio `n'` exactly when it intertwines scaling by `n` with scaling by `n'`.
* `forall_add_eq_mul_add_iff`: a translation preserves a ratio only when the ratio fixes the
  translation.
* `forall_strictMono_exists_eq_add_iff`, `forall_strictMono_exists_eq_mul_iff`: on an ordinal scale
  only the zero difference and the ratio $1$ survive.
* `exists_pos_forall_apply_eq_add_apply_iff`: a change of scale of an interval scale rescales every
  difference by its unit.
* `invariant_positiveAffine_eq_mul_iff`: on an interval scale a ratio between the measures of two
  distinct things is meaningful only when it is $1$.
* `invariant_similarity_eq_mul`, `invariant_similarity_eq_mul_add`: on a ratio scale a ratio is
  meaningful, and so is a difference that is a multiple of the measure of a unit.

## Implementation notes

The statements are equations between degrees, with no definition of a factor phrase or a
differential, so that the lemmas of the scaling and translation actions apply to them directly.
Amounts act on degrees, ratios by `SMul` and differences by `VAdd`, so a ratio need not itself be a
degree. The characterizations concern a relation between two degrees, with no measure, since a
measure can take two distinct things to any two degrees; `MeasurementTheory.invariant_rel_iff`
carries them to statements about measures.

## References

* [stevens-1946]
* [krantz-1971]
* [sassoon-2010]
* [van-rooij-2011]
-/

@[expose] public section

open Function MeasurementTheory

variable {E M N D D' K : Type*}

/-! ### Ratios and differences of degrees -/

/-- An injective change of scale carries the ratio `n` between any two degrees to the ratio `n'`
exactly when it intertwines scaling by `n` with scaling by `n'`. -/
@[to_additive /-- An injective change of scale carries the difference `n` between any two degrees
to the difference `n'` exactly when it intertwines moving by `n` with moving by `n'`. -/]
theorem forall_apply_eq_smul_apply_iff [SMul M D] [SMul N D'] {g : D → D'} {n : M} {n' : N}
    (hg : Injective g) : (∀ x y, g x = n' • g y ↔ x = n • y) ↔ Semiconj g (n • ·) (n' • ·) :=
  ⟨fun h y ↦ (h _ y).2 rfl, fun h x y ↦ (congrArg (g x = ·) (h y).symm).to_iff.trans hg.eq_iff⟩

/-- Translating by `c` carries the ratio `n` to the ratio `n'` exactly when `n' = n` and `n` fixes
`c`, so moving the zero of a scale destroys ratios. -/
theorem forall_add_eq_mul_add_iff [Ring D] (c n n' : D) :
    (∀ x y : D, x + c = n' * (y + c) ↔ x = n * y) ↔ n' = n ∧ n * c = c := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hc⟩ x y ↦ ?_⟩
  · have h₀ : c = n' * c := by simpa using (h _ 0).2 rfl
    have h₁ : n + c = n' * (1 + c) := by simpa using (h _ 1).2 rfl
    rw [mul_add, mul_one, ← h₀, add_left_inj] at h₁
    exact ⟨h₁.symm, h₁ ▸ h₀.symm⟩
  · rw [hn, mul_add, hc, add_left_inj]

/-- Every strictly increasing change of scale carries the difference `d` to some difference exactly
when `d` is zero, so a difference needs more than an ordinal scale. -/
theorem forall_strictMono_exists_eq_add_iff [AddCommGroup D] [LinearOrder D]
    [IsOrderedAddMonoid D] {d : D} :
    (∀ g : D → D, StrictMono g → ∃ d' : D, ∀ x y, g x = d' + g y ↔ x = d + y) ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hg : StrictMono fun x : D ↦ max x (x + x) := fun x y hxy ↦
      max_lt (hxy.trans_le (le_max_left _ _))
        ((add_lt_add hxy hxy).trans_le (le_max_right _ _))
    obtain ⟨d', hd'⟩ := h _ hg
    have h₀ : max d (d + d) = d' := by simpa using (hd' _ 0).2 rfl
    have h₁ : 0 = d' + max (-d) (-d + -d) := by simpa using (hd' _ (-d)).2 rfl
    rcases le_total d 0 with hd | hd
    · rw [max_eq_left (add_le_of_nonpos_left hd)] at h₀
      rw [max_eq_right (le_add_of_nonneg_left (neg_nonneg.2 hd)), ← h₀] at h₁
      simpa using h₁
    · rw [max_eq_right (le_add_of_nonneg_left hd)] at h₀
      rw [max_eq_left (add_le_of_nonpos_left (neg_nonpos.2 hd)), ← h₀] at h₁
      simpa using h₁.symm
  · rintro rfl g hg
    exact ⟨0, fun x y ↦ by simp [hg.injective.eq_iff]⟩

/-- Every strictly increasing change of scale carries the ratio `n` to some ratio exactly when `n`
is `1`, so a ratio needs more than an ordinal scale. -/
theorem forall_strictMono_exists_eq_mul_iff [Ring D] [LinearOrder D] [IsStrictOrderedRing D]
    {n : D} :
    (∀ g : D → D, StrictMono g → ∃ n' : D, ∀ x y, g x = n' * g y ↔ x = n * y) ↔ n = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨n', hn'⟩ := h (· + 1) (strictMono_id.add_const 1)
    simpa using ((forall_add_eq_mul_add_iff 1 n n').1 hn').2
  · rintro rfl g hg
    exact ⟨1, fun x y ↦ by simp [hg.injective.eq_iff]⟩

-- [sassoon-2010] (13b)
theorem lt_iff_exists_pos_eq_add [AddGroup D] [LT D] [AddRightStrictMono D] {x y : D} :
    y < x ↔ ∃ d : D, 0 < d ∧ x = d + y := by
  simp [← sub_eq_iff_eq_add, sub_pos]

/-- Reversing a scale about a point `m` reverses every difference, so *y is d shorter than x* holds
exactly when *x is d taller than y*, whichever point a negative adjective reverses its antonym
about. -/
-- [sassoon-2010] (19)
theorem const_sub_eq_add_const_sub_iff [AddCommGroup D] (m x y d : D) :
    m - y = d + (m - x) ↔ x = d + y := by
  rw [← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add, sub_sub_sub_cancel_left]

/-- A change of scale of an interval scale carries each difference to the difference rescaled by
its unit. -/
theorem exists_pos_forall_apply_eq_add_apply_iff [Semiring K] [PartialOrder K] {u : K ↪o K}
    (hu : u ∈ positiveAffine) : ∃ c > 0, ∀ x y d : K, u x = c * d + u y ↔ x = d + y := by
  obtain ⟨c, hc, b, hu⟩ := hu
  exact ⟨c, hc, fun x y d ↦ by
    rw [← u.injective.eq_iff (a := x) (b := d + y), hu (d + y), hu y, mul_add, add_assoc]⟩

/-! ### Meaningful statements -/

/-- A ratio between the measures of two things is meaningful on a ratio scale. -/
theorem invariant_similarity_eq_mul [CommSemiring K] [PartialOrder K] [IsCancelMulZero K]
    (a b : E) (n : K) : Invariant (similarity : Set (K ↪o K)) fun μ : E → K ↦ μ a = n * μ b :=
  invariant_of_forall_rel_iff (T := fun x y ↦ x = n * y) (by
    rintro g ⟨c, hc, hg⟩ x y
    simp only [RelEmbedding.smul_def, hg, mul_left_comm n c, mul_right_inj' hc.ne']) a b

/-- A difference that is `n` times the measure of a unit `u`, as in *2 metres taller*, is
meaningful on a ratio scale. -/
-- [sassoon-2010] (13a)
theorem invariant_similarity_eq_mul_add [CommSemiring K] [PartialOrder K] [IsCancelMulZero K]
    (a b u : E) (n : K) :
    Invariant (similarity : Set (K ↪o K)) fun μ : E → K ↦ μ a = n * μ u + μ b := by
  rintro g ⟨c, hc, hg⟩ μ
  have : g • μ = fun x ↦ c * μ x := funext fun x ↦ hg (μ x)
  simp only [this, mul_left_comm n c, ← mul_add, mul_right_inj' hc.ne']

/-- A ratio between the measures of two distinct things is meaningful on an interval scale exactly
when it is `1`. -/
theorem invariant_positiveAffine_eq_mul_iff [Ring K] [PartialOrder K] [IsStrictOrderedRing K]
    {a b : E} (hab : a ≠ b) {n : K} :
    Invariant (positiveAffine : Set (K ↪o K)) (fun μ : E → K ↦ μ a = n * μ b) ↔ n = 1 := by
  refine (invariant_rel_iff (T := fun x y ↦ x = n * y) hab).trans ⟨fun h ↦ ?_, ?_⟩
  · simpa using ((forall_add_eq_mul_add_iff 1 n n).1 fun x y ↦ by
      simpa using h (OrderIso.addRight (1 : K)).toOrderEmbedding ⟨1, one_pos, 1, by simp⟩ x y).2
  · rintro rfl g - x y
    simp [g.injective.eq_iff]
