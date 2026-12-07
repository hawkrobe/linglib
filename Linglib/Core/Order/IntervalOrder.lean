/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.Interval.Basic
public import Mathlib.Order.Antisymmetrization

/-!
# Interval orders

An interval order is an irreflexive relation `r` in which `r a b` and `r c d` imply `r a d` or
`r c b`: no two `r`-related pairs are incomparable crosswise, so the order contains no copy of
`2 + 2`. Transitivity follows. Interval orders are the orders of precedence among intervals of a
linear order: precedence of nonempty intervals is an interval order, and every interval order is
the precedence of the intervals that some map into a linear order assigns to its elements.
Fishburn represents an interval order on a countable set by intervals of real numbers.

The linear order of the representation consists of a start and an end for each element. The
start of `a` is at or before the start of `b` when everything that precedes `a` precedes `b`, the
end of `a` is at or before the end of `b` when `a` precedes everything that `b` precedes, and the
end of `a` is before the start of `b` when `a` precedes `b`. Starts and ends that are each at or
before the other are identified.

`[UPSTREAM]` candidate for mathlib's order theory.

## Main definitions

* `IsIntervalOrder α r`: `r` is an interval order on `α`.
* `IsIntervalOrder.Endpoint r`: the starts and ends of the elements, a total preorder.
* `IsIntervalOrder.toInterval r`: the interval from the start of an element to its end.

## Main results

* `IsIntervalOrder.toIsStrictOrder`: an interval order is a strict order.
* `IsIntervalOrder.invImage`: interval orders pull back along maps.
* `NonemptyInterval.isIntervalOrder_precedes`: precedence of intervals in a linear order.
* `isIntervalOrder_iff_exists_precedes`: the interval orders are the precedences of intervals
  along a map into a linear order.

## References

* [fishburn-1970]
-/

@[expose] public section

universe u

/-- An interval order: an irreflexive relation in which `r a b` and `r c d` imply `r a d` or
`r c b`. -/
class IsIntervalOrder (α : Sort*) (r : α → α → Prop) : Prop extends Std.Irrefl r where
  /-- Two related pairs are related crosswise in one direction. -/
  two_plus_two : ∀ ⦃a b c d⦄, r a b → r c d → r a d ∨ r c b

namespace IsIntervalOrder

variable {α β : Sort*} {r : α → α → Prop}

instance (priority := 100) toIsStrictOrder [IsIntervalOrder α r] : IsStrictOrder α r where
  irrefl := Std.Irrefl.irrefl
  trans _ b _ hab hbc := (two_plus_two hab hbc).resolve_right (Std.Irrefl.irrefl b)

/-- An interval order pulls back along any map. -/
theorem invImage (h : IsIntervalOrder α r) (f : β → α) : IsIntervalOrder β (InvImage r f) where
  irrefl a := h.irrefl (f a)
  two_plus_two _ _ _ _ hab hcd := h.two_plus_two hab hcd

end IsIntervalOrder

namespace NonemptyInterval

variable {α : Type*} [LinearOrder α]

/-- Precedence of intervals in a linear order is an interval order. -/
instance isIntervalOrder_precedes : IsIntervalOrder (NonemptyInterval α) Precedes where
  irrefl := precedes_irrefl
  two_plus_two a b c d hab hcd := by
    rcases lt_or_ge a.snd d.fst with h | h
    exacts [.inl h, .inr ((hcd.trans_le h).trans hab)]

end NonemptyInterval

/-! ### Representation by intervals -/

namespace IsIntervalOrder

variable {α : Type*} {r : α → α → Prop} {a b : α}

/-- The endpoints of the elements of an interval order: a start `fst a` and an end `snd a` for
each element `a`. -/
inductive Endpoint (r : α → α → Prop) : Type _
  /-- The start of an element. -/
  | fst (a : α)
  /-- The end of an element. -/
  | snd (a : α)

/-- The order of the endpoints: starts by what precedes their elements, ends by what their
elements precede, and the end of `a` before the start of `b` exactly when `a` precedes `b`. -/
protected def Endpoint.le : Endpoint r → Endpoint r → Prop
  | .fst a, .fst b => ∀ x, r x a → r x b
  | .snd a, .snd b => ∀ y, r b y → r a y
  | .snd a, .fst b => r a b
  | .fst b, .snd a => ¬ r a b

variable [IsIntervalOrder α r]

instance : Preorder (Endpoint r) where
  le := Endpoint.le
  le_refl p := by rcases p with a | a <;> exact fun _ h ↦ h
  le_trans p q s := by
    rcases p with a | a <;> rcases q with b | b <;> rcases s with c | c <;> intro h₁ h₂
    · exact fun x hx ↦ h₂ x (h₁ x hx)
    · exact fun h ↦ h₂ (h₁ c h)
    · exact fun x hx ↦ (two_plus_two hx (show r b c from h₂)).resolve_right h₁
    · exact fun h ↦ h₁ (h₂ a h)
    · exact h₂ a h₁
    · exact fun y hy ↦ (two_plus_two (show r a b from h₁) hy).resolve_right h₂
    · exact h₁ c h₂
    · exact fun y hy ↦ h₁ y (h₂ y hy)

instance : @Std.Total (Endpoint r) (· ≤ ·) where
  total p q := by
    rcases p with a | a <;> rcases q with b | b
    · refine or_iff_not_imp_left.2 fun h x hxb ↦ ?_
      obtain ⟨y, hya, hyb⟩ := not_forall₂.1 h
      exact (two_plus_two hya hxb).resolve_left hyb
    · exact (em (r b a)).symm
    · exact em (r a b)
    · refine or_iff_not_imp_left.2 fun h y hay ↦ ?_
      obtain ⟨x, hbx, hax⟩ := not_forall₂.1 h
      exact (two_plus_two hay hbx).resolve_left hax

open Classical in
noncomputable instance : LinearOrder (Antisymmetrization (Endpoint r) (· ≤ ·)) := inferInstance

variable (r) in
/-- The interval from the start of an element of an interval order to its end. -/
def toInterval (a : α) : NonemptyInterval (Antisymmetrization (Endpoint r) (· ≤ ·)) :=
  ⟨(toAntisymmetrization _ (.fst a), toAntisymmetrization _ (.snd a)),
    show ¬ r a a from Std.Irrefl.irrefl a⟩

theorem fst_toInterval_le_iff :
    (toInterval r a).fst ≤ (toInterval r b).fst ↔ ∀ x, r x a → r x b := .rfl

theorem snd_toInterval_le_iff :
    (toInterval r a).snd ≤ (toInterval r b).snd ↔ ∀ y, r b y → r a y := .rfl

/-- An element of an interval order precedes another exactly when its interval does. -/
@[simp]
theorem precedes_toInterval_iff : (toInterval r a).Precedes (toInterval r b) ↔ r a b :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ h' h⟩⟩

end IsIntervalOrder

/-- The interval orders are the precedences of intervals along a map into a linear order. -/
theorem isIntervalOrder_iff_exists_precedes {α : Type u} {r : α → α → Prop} :
    IsIntervalOrder α r ↔ ∃ (T : Type u) (_ : LinearOrder T) (f : α → NonemptyInterval T),
      r = InvImage NonemptyInterval.Precedes f :=
  ⟨fun _ ↦ ⟨_, inferInstance, IsIntervalOrder.toInterval r, funext₂ fun a b ↦
      propext (IsIntervalOrder.precedes_toInterval_iff (r := r) (a := a) (b := b)).symm⟩,
    fun ⟨_, _, f, h⟩ ↦ h ▸ NonemptyInterval.isIntervalOrder_precedes.invImage f⟩
