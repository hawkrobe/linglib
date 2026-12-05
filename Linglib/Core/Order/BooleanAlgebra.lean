module

public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Functions on a Boolean algebra below the identity

A function from a Boolean algebra to itself is the meet with a fixed element exactly when it lies
below the identity and preserves binary joins. The fixed element is then its value at `⊤`.
-/

public section

variable {α : Type*} [BooleanAlgebra α] {f : α → α}

/-- A function on a Boolean algebra is the meet with its value at `⊤` exactly when it lies below
the identity and preserves binary joins. -/
theorem forall_eq_map_top_inf_iff :
    (∀ x, f x = f ⊤ ⊓ x) ↔ f ≤ id ∧ ∀ x y, f (x ⊔ y) = f x ⊔ f y := by
  refine ⟨fun h ↦ ⟨fun x ↦ (h x).trans_le inf_le_right, fun x y ↦ ?_⟩, fun ⟨hs, hm⟩ x ↦ ?_⟩
  · rw [h (x ⊔ y), h x, h y, inf_sup_left]
  · have hs : ∀ x, f x ≤ x := hs
    rw [← sup_compl_eq_top (x := x), hm, inf_sup_right, inf_eq_left.2 (hs x),
      (disjoint_compl_left.mono_left (hs xᶜ)).eq_bot, sup_bot_eq]
