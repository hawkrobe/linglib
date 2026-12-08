/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.IntervalOrder.Basic
public import Mathlib.Order.Antisymmetrization

/-!
# Representation of interval orders by intervals

Every interval order is the precedence of the intervals that some map into a linear order
assigns to its elements. Fishburn represents an interval order on a countable set by intervals
of real numbers; the linear order here is built from the relation and needs no countability.

The line of an interval order `r` consists of a start and an end for each element. The start of
`a` is at or before the start of `b` when everything that precedes `a` precedes `b`, the end of
`a` is at or before the end of `b` when `a` precedes everything that `b` precedes, and the end
of `a` is before the start of `b` when `a` precedes `b`. Starts and ends that are each at or
before the other are identified.

`[UPSTREAM]` candidate for mathlib's order theory.

## Main definitions

* `IsIntervalOrder.Line r`: the linear order of the starts and ends of the elements.
* `IsIntervalOrder.toInterval r`: the interval from the start of an element to its end.

## Main results

* `IsIntervalOrder.precedes_toInterval_iff`: an element precedes another exactly when its
  interval does.
* `isIntervalOrder_iff_exists_precedes`: the interval orders are the precedences of intervals
  along a map into a linear order.

## References

* [fishburn-1970]
-/

@[expose] public section

universe u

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

variable (r) in
/-- Of two elements of an interval order, what precedes one precedes the other. -/
theorem forall_imp_or_forall_imp (a b : α) : (∀ x, r x a → r x b) ∨ ∀ x, r x b → r x a := by
  refine or_iff_not_imp_left.2 fun h x hxb ↦ ?_
  obtain ⟨y, hya, hyb⟩ := not_forall₂.1 h
  exact (two_plus_two hya hxb).resolve_left hyb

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
    · exact forall_imp_or_forall_imp r a b
    · exact (em (r b a)).symm
    · exact em (r a b)
    · exact forall_imp_or_forall_imp (Function.swap r) b a

variable (r) in
/-- The line of an interval order: its endpoints, with those that are each at or before the
other identified. -/
def Line : Type _ := Antisymmetrization (Endpoint r) (· ≤ ·)

open Classical in
noncomputable instance Line.instLinearOrder : LinearOrder (Line r) :=
  inferInstanceAs (LinearOrder (Antisymmetrization (Endpoint r) (· ≤ ·)))

namespace Line

variable (r) in
/-- The start of an element in the line of an interval order. -/
def fst (a : α) : Line r := toAntisymmetrization _ (.fst a)

variable (r) in
/-- The end of an element in the line of an interval order. -/
def snd (a : α) : Line r := toAntisymmetrization _ (.snd a)

/-- Every point of the line of an interval order is the start or the end of an element. -/
@[elab_as_elim]
protected theorem ind {p : Line r → Prop} (fst : ∀ a, p (fst r a)) (snd : ∀ a, p (snd r a))
    (c : Line r) : p c :=
  Quotient.ind (fun e ↦ by rcases e with a | a; exacts [fst a, snd a]) c

theorem fst_le_fst : fst r a ≤ fst r b ↔ ∀ x, r x a → r x b := .rfl

theorem snd_le_snd : snd r a ≤ snd r b ↔ ∀ y, r b y → r a y := .rfl

theorem snd_le_fst : snd r a ≤ fst r b ↔ r a b := .rfl

theorem fst_le_snd : fst r b ≤ snd r a ↔ ¬ r a b := .rfl

theorem snd_lt_fst : snd r a < fst r b ↔ r a b := by
  rw [← not_le, fst_le_snd, not_not]

end Line

variable (r) in
/-- The interval from the start of an element of an interval order to its end. -/
def toInterval (a : α) : NonemptyInterval (Line r) :=
  ⟨(Line.fst r a, Line.snd r a), Line.fst_le_snd.2 (Std.Irrefl.irrefl a)⟩

@[simp] theorem fst_toInterval (a : α) : (toInterval r a).fst = Line.fst r a := rfl

@[simp] theorem snd_toInterval (a : α) : (toInterval r a).snd = Line.snd r a := rfl

/-- An element of an interval order precedes another exactly when its interval does. -/
@[simp]
theorem precedes_toInterval_iff : (toInterval r a).Precedes (toInterval r b) ↔ r a b :=
  Line.snd_lt_fst

end IsIntervalOrder

/-- The interval orders are the precedences of intervals along a map into a linear order. -/
theorem isIntervalOrder_iff_exists_precedes {α : Type u} {r : α → α → Prop} :
    IsIntervalOrder α r ↔ ∃ (T : Type u) (_ : LinearOrder T) (f : α → NonemptyInterval T),
      r = InvImage NonemptyInterval.Precedes f :=
  ⟨fun _ ↦ ⟨_, inferInstance, IsIntervalOrder.toInterval r, funext₂ fun a b ↦
      propext (IsIntervalOrder.precedes_toInterval_iff (r := r) (a := a) (b := b)).symm⟩,
    fun ⟨_, _, f, h⟩ ↦ h ▸ NonemptyInterval.isIntervalOrder_precedes.invImage f⟩
