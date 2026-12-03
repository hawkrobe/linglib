module

public import Mathlib.Data.Set.Function
public import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Fixed points reached by iteration

A map that lowers a natural-number measure `φ` at every point of an invariant set that it moves
reaches a fixed point from `x` within `φ x` iterations.

## Main results

* `Function.isFixedPt_iterate_of_forall_lt`: iterating from `x` at least `φ x` times gives a fixed
  point.
-/

public section

namespace Function

variable {α : Type*} {f : α → α} {s : Set α} {φ : α → ℕ} {x : α} {n : ℕ}

/-- If `f` maps `s` to itself and lowers `φ` at every point of `s` that it moves, then iterating
`f` from a point `x` of `s` at least `φ x` times gives a fixed point. -/
theorem isFixedPt_iterate_of_forall_lt (hs : Set.MapsTo f s s)
    (h : ∀ x ∈ s, ¬ IsFixedPt f x → φ (f x) < φ x) (hx : x ∈ s) (hn : φ x ≤ n) :
    IsFixedPt f (f^[n] x) := by
  induction n generalizing x with
  | zero => exact by_contra fun hfix ↦ absurd (h x hx hfix) (by omega)
  | succ n ih =>
    by_cases hfix : IsFixedPt f x
    · rwa [iterate_fixed hfix]
    · exact ih (hs hx) (by have := h x hx hfix; omega)

end Function
