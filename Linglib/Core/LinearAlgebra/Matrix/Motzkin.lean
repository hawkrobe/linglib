module

public import Linglib.Core.LinearAlgebra.Matrix.Farkas
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer

/-!
# Motzkin's transposition theorem

`[UPSTREAM]` A finite homogeneous system of linear inequalities `0 ≤ A *ᵥ x`, some of them
strict, over a linearly ordered field either has a solution or admits a certificate of
infeasibility: a nonnegative combination `y` of the rows with `y ᵥ* A = 0` that weights a strict
row. When the matrix has integer entries the certificate can be taken with natural-number
weights, so that it is a list of rows, with repetitions, that sums to zero.

## Main statements

* `Matrix.motzkin`: Motzkin's transposition theorem for `0 ≤ A *ᵥ x` with the rows in `S` strict.
* `Matrix.motzkin_int`: for an integer matrix and rational solutions, the certificate is a
  natural-number combination of the rows.

## Implementation notes

The strict rows are a set `S` of row indices, not a second matrix, so that one family of vectors
carries both kinds of constraint. The integer form is a separate statement because it clears the
denominators of a rational certificate, which needs the localization of `ℤ` at its nonzero
elements and no order on a general field of fractions.
-/

@[expose] public section

namespace Matrix

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- **Motzkin's transposition theorem.** A homogeneous system `0 ≤ A *ᵥ x` whose rows in `S` are
strict has a solution, or a nonnegative combination `y` of its rows has `y ᵥ* A = 0` and weights
a row in `S`. -/
theorem motzkin {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix ι σ K)
    (S : Set ι) :
    (∃ x, 0 ≤ A *ᵥ x ∧ ∀ i ∈ S, 0 < (A *ᵥ x) i) ∨
      ∃ y, 0 ≤ y ∧ y ᵥ* A = 0 ∧ ∃ i ∈ S, 0 < y i := by
  classical
  rcases farkas (-A) fun i ↦ if i ∈ S then -1 else 0 with ⟨x, hx⟩ | ⟨y, hy, hyA, hyb⟩
  · have h (i : ι) : (if i ∈ S then 1 else 0) ≤ (A *ᵥ x) i := by
      have := hx i
      simp only [neg_mulVec, Pi.neg_apply] at this
      split_ifs at this ⊢ <;> linarith
    exact .inl ⟨x, fun i ↦ (by split_ifs <;> simp : (0 : K) ≤ if i ∈ S then 1 else 0).trans (h i),
      fun i hi ↦ lt_of_lt_of_le (by simp [hi]) (h i)⟩
  · refine .inr ⟨y, hy, by simpa [vecMul_neg] using hyA, ?_⟩
    by_contra! hS
    refine hyb.not_ge (Finset.sum_nonneg fun i _ ↦ ?_)
    by_cases hi : i ∈ S
    · simp [hi, le_antisymm (hS i hi) (hy i)]
    · simp [hi]

private theorem exists_nat_mul (w : ι → ℚ) (hw : 0 ≤ w) :
    ∃ (D : ℕ) (m : ι → ℕ), 0 < D ∧ ∀ i, (m i : ℚ) = D * w i := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ w
  choose z hz using fun i ↦ hb i (Finset.mem_univ i)
  refine ⟨(b : ℤ).natAbs, fun i ↦ (z i).natAbs,
    Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero b), fun i ↦ ?_⟩
  have : ((z i : ℤ) : ℚ) = (b : ℤ) * w i := by simpa [zsmul_eq_mul] using hz i
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, this, abs_mul,
    abs_of_nonneg (hw i)]

/-- **Motzkin's transposition theorem** for an integer matrix. A homogeneous system
`0 ≤ A *ᵥ x` whose rows in `S` are strict has a rational solution, or a combination of its rows
with natural-number weights vanishes and weights a row in `S`. -/
theorem motzkin_int (A : Matrix ι σ ℤ) (S : Set ι) :
    (∃ x : σ → ℚ, 0 ≤ A.map (↑) *ᵥ x ∧ ∀ i ∈ S, 0 < (A.map (↑) *ᵥ x) i) ∨
      ∃ m : ι → ℕ, (fun i ↦ (m i : ℤ)) ᵥ* A = 0 ∧ ∃ i ∈ S, 0 < m i := by
  refine (motzkin (A.map ((↑) : ℤ → ℚ)) S).imp_right fun ⟨y, hy, hyA, i, hi, hyi⟩ ↦ ?_
  obtain ⟨D, m, hD, hm⟩ := exists_nat_mul y hy
  refine ⟨m, funext fun j ↦ ?_, i, hi, ?_⟩
  · have h := congrFun hyA j
    simp only [vecMul, dotProduct, map_apply, Pi.zero_apply] at h ⊢
    have : ((∑ i, (m i : ℤ) * A i j : ℤ) : ℚ) = D * ∑ i, y i * (A i j : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hm]; ring
    rw [h, mul_zero] at this
    exact_mod_cast this
  · have : (0 : ℚ) < m i := by rw [hm]; positivity
    exact_mod_cast this

end Matrix
