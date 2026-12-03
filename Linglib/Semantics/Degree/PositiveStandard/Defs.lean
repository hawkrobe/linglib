module

public import Linglib.Semantics.Degree.Boundedness.Defs

/-!
# Kinds of positive standard

The positive form of a gradable predicate compares a degree with a standard. A `PositiveStandard`
is the kind of that standard: the norm of a comparison class, an endpoint of the scale, or a
threshold the lexicon fixes. A scale takes the contextual standard by default when it is open and
an endpoint standard when it has an endpoint, the maximum when it has both.

## Main definitions

* `PositiveStandard`: the kinds of standard.
* `PositiveStandard.dual`: the kind with the minimum and the maximum exchanged, by which the
  negative polarity acts.
* `Boundedness.defaultStandard`: the kind of standard a scale takes by default.

## Main results

* `Boundedness.defaultStandard_dual_iff`: the default standard commutes with reversing the scale
  except on a totally closed scale.

## Implementation notes

The file has only what a lexical entry needs. The standards of each kind on a scale, and
Interpretive Economy, which the default is the outcome of, are in
`Linglib/Semantics/Degree/PositiveStandard/Basic.lean`.

## References

* [kennedy-2007]
* [kennedy-levin-2008]
* [beltrama-2025]
* [morzycki-2012]
-/

@[expose] public section

/-- A positive standard is a kind of standard for the positive form: the contextual norm of a
relative adjective, an endpoint of the scale for an absolute one ([kennedy-2007]), or a threshold
an adjective fixes lexically. -/
inductive PositiveStandard where
  /-- The norm of a comparison class, as for *tall*. -/
  | contextual
  /-- The minimum of the scale, as for *bent* and *wet*. -/
  | minEndpoint
  /-- The maximum of the scale, as for *full* and *dry*. -/
  | maxEndpoint
  /-- The minimum degree for pursuit ([beltrama-2025]). -/
  | necessity
  /-- A standard beyond that of the weak adjective on the same pole, as for *gigantic* and
  *pristine* ([morzycki-2012]). -/
  | extreme
  deriving DecidableEq, Repr

namespace PositiveStandard

/-- The dual of a kind of standard exchanges the minimum and the maximum and fixes the kinds of
threshold. -/
def dual : PositiveStandard → PositiveStandard
  | .minEndpoint => .maxEndpoint
  | .maxEndpoint => .minEndpoint
  | s => s

theorem dual_involutive : Function.Involutive dual := fun s ↦ by cases s <;> rfl

@[simp] theorem dual_dual (s : PositiveStandard) : s.dual.dual = s := dual_involutive s

/-- The negative polarity acts on the kinds of standard by `dual`. -/
instance : MulAction Polarity PositiveStandard :=
  .ofEndHom (Polarity.lift ⟨dual, dual_involutive.comp_self⟩)

@[simp] theorem negative_smul (s : PositiveStandard) : Polarity.negative • s = s.dual := rfl

end PositiveStandard

namespace Boundedness

variable {b : Boundedness}

/-- The default standard of a scale is the kind Interpretive Economy admits where it admits one,
and the maximum on a totally closed scale. -/
def defaultStandard : Boundedness → PositiveStandard
  | .open_        => .contextual
  | .lowerClosed => .minEndpoint
  | .upperClosed => .maxEndpoint
  | .closed       => .maxEndpoint

/-- The default standard is the maximum exactly when the scale has one. -/
theorem defaultStandard_eq_maxEndpoint_iff :
    b.defaultStandard = .maxEndpoint ↔ b.HasMax := by
  cases b <;> decide

/-- The default standard of the dual scale is the dual of the default standard except on a totally
closed scale, where both poles default to the maximum. -/
theorem defaultStandard_dual_iff :
    b.dual.defaultStandard = b.defaultStandard.dual ↔ b ≠ .closed := by
  cases b <;> decide

theorem defaultStandard_withMin (b : Boundedness) :
    b.withMin.defaultStandard = if b.HasMax then .maxEndpoint else .minEndpoint := by
  cases b <;> rfl

end Boundedness
