module

public import Linglib.Semantics.Aspect.AspectualClass
public import Linglib.Semantics.Degree.Boundedness.Order
public import Linglib.Semantics.Degree.PositiveStandard.Defs
public import Linglib.Semantics.Degree.ScalarDimension.Defs

/-!
# The degrees of a scalar dimension

The degrees of a dimension are the canonical linear order of its scale's shape. A degree
achievement measures change along a dimension, and it is telic by default exactly when the degrees
of the dimension have a greatest element.

## Main definitions

* `ScalarDimension.Scale`: the degrees of a dimension.
* `ScalarDimension.defaultAspectualClass`: the default aspectual class of a degree achievement on
  a dimension.

## Main results

* `ScalarDimension.defaultTelicity_telic_iff_hasGreatest`: a degree achievement is telic by
  default exactly when the degrees of its scale have a greatest element.

## Implementation notes

Degrees are the integers with the endpoints of the scale adjoined (`Boundedness.DegreeShape`),
where Kennedy and McNally take the reals between 0 and 1; nothing here or in
`Linglib/Semantics/Degree/PositiveStandard/Basic.lean` depends on density, which Fox and Hackl's
Universal Density of Measurement asserts of every scale.

## References

* [kennedy-mcnally-2005]
* [kennedy-levin-2008]
* [fox-hackl-2006]
-/

@[expose] public section

open Aspect

/-! ### Degrees -/

/-- The degrees of a dimension are the canonical linear order of its scale's shape. -/
abbrev ScalarDimension.Scale (d : ScalarDimension) : Type := d.boundedness.DegreeShape
instance instLinearOrderScale (d : ScalarDimension) : LinearOrder d.Scale :=
  inferInstance

theorem ScalarDimension.hasGreatest_scale_iff (d : ScalarDimension) :
    (∃ m : d.Scale, IsTop m) ↔ d.boundedness.HasMax :=
  Boundedness.exists_isTop_degreeShape d.boundedness

/-! ### Degree achievements -/

/-- A degree achievement on a scale of shape `b` is by default an accomplishment when Interpretive
    Economy prefers the maximum standard on `b` with a least degree adjoined, the scale of its
    measure of change, and an activity otherwise ([kennedy-levin-2008]). -/
def Boundedness.defaultAspectualClass (b : Boundedness) : AspectualClass :=
  if b.withMin.defaultStandard = .maxEndpoint then .accomplishment else .activity

theorem Boundedness.defaultAspectualClass_eq_accomplishment_iff {b : Boundedness} :
    b.defaultAspectualClass = .accomplishment ↔ b.HasMax := by
  cases b <;> decide

theorem Boundedness.telicity_defaultAspectualClass_eq_telic_iff {b : Boundedness} :
    b.defaultAspectualClass.telicity = .telic ↔ b.HasMax := by
  cases b <;> decide

/-- The default aspectual class of a degree achievement towards the positive pole of a dimension is
    that of the dimension's scale. -/
def ScalarDimension.defaultAspectualClass (d : ScalarDimension) : AspectualClass :=
  d.boundedness.defaultAspectualClass

/-- The default telicity of a degree achievement on a dimension is that of its default situation
    type. -/
def ScalarDimension.defaultTelicity (d : ScalarDimension) : Telicity :=
  d.defaultAspectualClass.telicity

/-- A degree achievement is telic by default exactly when the degrees of its scale have a
    greatest element ([kennedy-levin-2008]). -/
theorem ScalarDimension.defaultTelicity_telic_iff_hasGreatest (d : ScalarDimension) :
    d.defaultTelicity = .telic ↔ ∃ m : d.Scale, IsTop m :=
  Boundedness.telicity_defaultAspectualClass_eq_telic_iff.trans
    (ScalarDimension.hasGreatest_scale_iff d).symm

@[simp] theorem ScalarDimension.telicity_defaultAspectualClass (d : ScalarDimension) :
    d.defaultAspectualClass.telicity = d.defaultTelicity := rfl

@[simp] theorem ScalarDimension.duration_defaultAspectualClass (d : ScalarDimension) :
    d.defaultAspectualClass.duration = .durative := by
  unfold defaultAspectualClass Boundedness.defaultAspectualClass; cases d.boundedness <;> rfl

@[simp] theorem ScalarDimension.dynamicity_defaultAspectualClass (d : ScalarDimension) :
    d.defaultAspectualClass.dynamicity = .dynamic := by
  unfold defaultAspectualClass Boundedness.defaultAspectualClass; cases d.boundedness <;> rfl

