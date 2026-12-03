module

public import Mathlib.Tactic.DeriveFintype
public import Linglib.Semantics.Polarity.Basic

/-!
# Scale boundedness

`Boundedness` classifies a scale by the endpoints it has, a classification for which Kennedy and
McNally and, independently, Rotstein and Winter gave evidence from degree modifiers. The negative
member of an antonym pair measures on the same degrees in the reverse order, which exchanges the
endpoints, and an endpoint modifier such as *completely* is licensed by the endpoint it picks out.

## Main definitions

* `Boundedness`: which of a minimum and a maximum a scale has.
* `Boundedness.dual`: the boundedness with its ends exchanged, by which the negative polarity acts.
* `Boundedness.withMin`, `Boundedness.withMax`: a boundedness with an endpoint adjoined.
* `Boundedness.Licenses`: the scale has the endpoint an endpoint modifier picks out.

## Implementation notes

A lexical entry stores the tag, since a record field cannot hold an `OrderTop` instance. The file
has only what a lexical entry needs; `Linglib/Semantics/Degree/Boundedness/Order.lean` reads the
tag off an order.

## References

* [kennedy-mcnally-2005]
* [rotstein-winter-2004]
* [kennedy-2007]
-/

@[expose] public section

/-- Which endpoints a scale has ([kennedy-mcnally-2005] (23), [kennedy-2007] (59)). Open
scales may further approach a value without reaching it or be unbounded ([kennedy-2007]
fn. 28); the tag does not record that. -/
inductive Boundedness where
  | open_        -- neither endpoint: *tall*
  | lowerClosed -- a minimum, no maximum: *wet*
  | upperClosed -- a maximum, no minimum: *dry*
  | closed       -- both: *full*
  deriving DecidableEq, Repr, Fintype

namespace Boundedness

/-! ### Endpoints -/

/-- The scale has a minimum. -/
def HasMin : Boundedness → Prop
  | .lowerClosed | .closed => True
  | .open_ | .upperClosed => False

/-- The scale has a maximum. -/
def HasMax : Boundedness → Prop
  | .upperClosed | .closed => True
  | .open_ | .lowerClosed => False

instance : DecidablePred HasMin
  | .open_ | .upperClosed => isFalse id
  | .lowerClosed | .closed => isTrue trivial

instance : DecidablePred HasMax
  | .open_ | .lowerClosed => isFalse id
  | .upperClosed | .closed => isTrue trivial

@[ext] theorem ext {b c : Boundedness} (hmin : b.HasMin ↔ c.HasMin) (hmax : b.HasMax ↔ c.HasMax) :
    b = c := by
  revert hmin hmax; cases b <;> cases c <;> decide

theorem eq_upperClosed_iff {b : Boundedness} : b = .upperClosed ↔ b.HasMax ∧ ¬ b.HasMin := by
  cases b <;> decide

/-! ### The ends exchanged -/

/-- The dual of a boundedness exchanges its ends, giving the scale of the antonym
([kennedy-2007] (60)). -/
def dual : Boundedness → Boundedness
  | .open_ => .open_
  | .lowerClosed => .upperClosed
  | .upperClosed => .lowerClosed
  | .closed => .closed

@[simp] theorem hasMin_dual {b : Boundedness} : b.dual.HasMin ↔ b.HasMax := by
  cases b <;> exact Iff.rfl

@[simp] theorem hasMax_dual {b : Boundedness} : b.dual.HasMax ↔ b.HasMin := by
  cases b <;> exact Iff.rfl

theorem dual_involutive : Function.Involutive dual := fun b ↦ by cases b <;> rfl

@[simp] theorem dual_dual (b : Boundedness) : b.dual.dual = b := dual_involutive b

/-- The negative member of an antonym pair measures on the dual scale; two inversions restore the
ordering, so the antonym of *short* is *tall*. Markedness is a separate matter, since equipollent
pairs like *hot* and *cold* have no unmarked member. -/
instance : MulAction Polarity Boundedness :=
  .ofEndHom (Polarity.lift ⟨dual, dual_involutive.comp_self⟩)

@[simp] theorem negative_smul (b : Boundedness) : Polarity.negative • b = b.dual := rfl

/-! ### An endpoint adjoined -/

/-- `b.withMin` is `b` with a least degree adjoined, the shape of a ray `Set.Ici a`. -/
def withMin : Boundedness → Boundedness
  | .open_ | .lowerClosed => .lowerClosed
  | .upperClosed | .closed => .closed

/-- `b.withMax` is `b` with a greatest degree adjoined, the shape of a ray `Set.Iic a`. -/
def withMax : Boundedness → Boundedness
  | .open_ | .upperClosed => .upperClosed
  | .lowerClosed | .closed => .closed

@[simp] theorem hasMin_withMin (b : Boundedness) : b.withMin.HasMin := by cases b <;> trivial

@[simp] theorem hasMax_withMin {b : Boundedness} : b.withMin.HasMax ↔ b.HasMax := by
  cases b <;> exact Iff.rfl

@[simp] theorem hasMax_withMax (b : Boundedness) : b.withMax.HasMax := by cases b <;> trivial

@[simp] theorem hasMin_withMax {b : Boundedness} : b.withMax.HasMin ↔ b.HasMin := by
  cases b <;> exact Iff.rfl

@[simp] theorem dual_withMin (b : Boundedness) : b.withMin.dual = b.dual.withMax := by
  cases b <;> rfl

@[simp] theorem dual_withMax (b : Boundedness) : b.withMax.dual = b.dual.withMin := by
  cases b <;> rfl

end Boundedness

/-! ### Endpoint modifiers -/

/-- An endpoint modifier is a degree modifier that refers to an endpoint of the scale, a maximizer
such as *completely* or *fully*, or a minimizer such as *slightly* or *partially*
([kennedy-mcnally-2005], [kennedy-2007] (61)). -/
inductive EndpointModifier where
  | maximizer
  | minimizer
  deriving DecidableEq, Repr

/-- A scale licenses an endpoint modifier when it has the endpoint the modifier picks out. -/
def Boundedness.Licenses (b : Boundedness) : EndpointModifier → Prop
  | .maximizer => b.HasMax
  | .minimizer => b.HasMin

instance (b : Boundedness) : DecidablePred b.Licenses
  | .maximizer => inferInstanceAs (Decidable b.HasMax)
  | .minimizer => inferInstanceAs (Decidable b.HasMin)

@[simp] theorem Boundedness.licenses_maximizer {b : Boundedness} :
    b.Licenses .maximizer ↔ b.HasMax := Iff.rfl

@[simp] theorem Boundedness.licenses_minimizer {b : Boundedness} :
    b.Licenses .minimizer ↔ b.HasMin := Iff.rfl
