/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotonicity of a quotient

For differentiable `f` and `g` with `g` positive, the quotient `f / g` has derivative
`(f' * g - f * g') / g ^ 2`, so it is antitone on a convex set where `f' * g ≤ f * g'`: where the
logarithmic derivative of `f` is at most that of `g`.
-/

@[expose] public section

/-- A quotient with positive denominator is antitone on a convex set where `f' * g ≤ f * g'`. -/
theorem antitoneOn_div_of_deriv_mul_le {D : Set ℝ} (hD : Convex ℝ D) {f g f' g' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hg : ∀ x ∈ D, HasDerivAt g (g' x) x)
    (hg0 : ∀ x ∈ D, 0 < g x) (h : ∀ x ∈ interior D, f' x * g x ≤ f x * g' x) :
    AntitoneOn (fun x ↦ f x / g x) D := by
  have hder (x : ℝ) (hx : x ∈ D) := (hf x hx).fun_div (hg x hx) (hg0 x hx).ne'
  exact antitoneOn_of_hasDerivWithinAt_nonpos hD
    (f' := fun x ↦ (f' x * g x - f x * g' x) / g x ^ 2)
    (fun x hx ↦ (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hder x (interior_subset hx)).hasDerivWithinAt)
    fun x hx ↦ div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h x hx)) (sq_nonneg _)
