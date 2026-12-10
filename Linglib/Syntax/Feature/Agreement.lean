/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Tactic.DeriveFintype
public import Linglib.Core.Data.Part
public import Linglib.Core.Order.BoundedComplete
public import Linglib.Data.UD.Features
public import Linglib.Syntax.Feature.Case.Basic
public import Linglib.Syntax.Feature.Number.Basic
public import Linglib.Syntax.Feature.Person.Defs

/-!
# Agreement features

The agreement features of an element are a partial function on six features, a feature bundle:
person, clusivity, number, gender, case and definiteness. The features fall under the five
dimensions in which the form of one element may covary with another, person, number, gender,
case and definiteness, clusivity being a feature of the person dimension, and the first three
dimensions are the φ-features. Bundles are ordered by extension, the order of partial values at
each feature, so that the wholly unspecified bundle is least and a first person form with no
clusivity is less specific than an inclusive or an exclusive one. Two bundles have a meet, the
bundle of the values on which they agree. Two bundles are compatible
when no feature has a different value in each. The index of a bundle is its restriction to the
features of the φ-dimensions, and two elements agree in φ-features when the indices of their
bundles are compatible.

## Main definitions

* `Dimension`: person, number, gender, case or definiteness.
* `Feature`: a feature of a bundle, with its dimension `Feature.dimension`.
* `Features`: the agreement features of an element, a value or none for each feature.
* `Features.index x`: the restriction of `x` to the φ-features.
* `Features.of`: the bundle specifying the named values and nothing else.
* `Features.personNumber p n`: the bundle valued `p` in person and `n` in number alone.

## Main results

* `Features.le_iff`: one bundle extends another when it has every value the other has.
* `Features.inf_apply`: the meet of two bundles has the values on which they agree.
* `Features.compat_iff`: two bundles are compatible when they differ at no feature both value.

## Implementation notes

A bundle holds labels and nothing about what a label refers to. It may pair any person with any
clusivity, the second person with the exclusive among them: which pairs some referent satisfies
is a fact about participant sets, stated where a person and a clusivity are read as the
participant sets they cover (`Syntax/Feature/Person/Specification.lean`), and no rule of
agreement consults it.

Clusivity is a feature of the person dimension and not a sixth dimension, as the inclusive and
the exclusive are values of person in the classification the dimensions follow. It is a feature
of its own in the bundle so that a bundle is one partial function.

A bundle stores an option at each feature, so that bundles are compared and printed, and its
order is that of the partial values the options name.

Bundles are borne by pronouns and nominals as well as by agreement targets, and are spelled out
by morphology, so the file stands with the feature inventories, below the agreement and the
morphology directories. Its declarations keep the namespace `Agreement`.

The features hold cross-linguistic values, so that bundles of different languages compare: the
person, number and case values of the comparative inventories, and for gender and definiteness
the Universal Dependencies tags. A language-particular system, such as a set of noun classes, is
not among them; `Syntax/Feature/Gender/AgreementClasses.lean` treats those over an arbitrary
feature type. The bundle of a token's features is the matter of `Morphology/Word/Features.lean`.

## References

* [corbett-1998]
* [corbett-2006]
* [norris-2019]
-/

@[expose] public section

namespace Agreement

/-- A dimension is a feature in which a target's form may covary with another element, one of the
three indisputable agreement features or the two contested ones ([corbett-1998]). -/
inductive Dimension where
  | person | number | gender | case | definiteness
  deriving DecidableEq, Repr, Fintype

/-- The φ-features are the three indisputable agreement features, person, number and gender
([corbett-2006]). -/
def Dimension.phi : Finset Dimension := {.person, .number, .gender}

/-- A feature of a bundle: one for each dimension, and clusivity beside person. -/
inductive Feature where
  | person | clusivity | number | gender | case | definiteness
  deriving DecidableEq, Repr, Fintype

/-- The dimension of a feature, person for clusivity. -/
def Feature.dimension : Feature → Dimension
  | .person | .clusivity => .person
  | .number => .number
  | .gender => .gender
  | .case => .case
  | .definiteness => .definiteness

/-- The values of a feature: the comparative inventories of person, clusivity, number and case,
and the Universal Dependencies tags of gender and definiteness. -/
abbrev Feature.Value : Feature → Type
  | .person => Person
  | .clusivity => Clusivity
  | .number => Number
  | .gender => UD.Gender
  | .case => Case
  | .definiteness => UD.Definite

instance (f : Feature) : DecidableEq f.Value := by cases f <;> exact inferInstance

/-- A feature bundle gives each feature a value or none. -/
def Features := (f : Feature) → Option f.Value

namespace Features

variable {x y : Features}

instance : DecidableEq Features := inferInstanceAs (DecidableEq ((f : Feature) → Option f.Value))

/-- Bundles are ordered by extension: `x ≤ y` when `y` has every value that `x` has. -/
instance : LE Features := ⟨fun x y ↦ ∀ f a, x f = some a → y f = some a⟩

/-- One bundle extends another when it has every value the other has. -/
theorem le_iff : x ≤ y ↔ ∀ f a, x f = some a → y f = some a := Iff.rfl

theorem le_iff_forall_eq_none_or : x ≤ y ↔ ∀ f, x f = none ∨ x f = y f :=
  forall_congr' fun f ↦ by cases x f <;> simp [eq_comm]

instance : DecidableLE Features := fun _ _ ↦ decidable_of_iff _ le_iff_forall_eq_none_or.symm

instance : PartialOrder Features where
  le_refl _ _ _ := id
  le_trans _ _ _ h h' f a ha := h' f a (h f a ha)
  le_antisymm x y h h' := funext fun f ↦ by
    rcases le_iff_forall_eq_none_or.1 h f with hx | hx
    · rcases le_iff_forall_eq_none_or.1 h' f with hy | hy
      exacts [hx.trans hy.symm, hy.symm]
    · exact hx

instance : DecidableLT Features := decidableLTOfDecidableLE

instance : OrderBot Features where
  bot := fun _ ↦ none
  bot_le _ := le_iff.2 fun _ _ h ↦ nomatch h

@[simp] theorem bot_apply (f : Feature) : (⊥ : Features) f = none := rfl

/-- The meet of two bundles has the values on which they agree. -/
instance : SemilatticeInf Features where
  inf x y := fun f ↦ if x f = y f then x f else none
  inf_le_left x y := le_iff.2 fun f a h ↦ by
    change (if x f = y f then x f else none) = some a at h
    split at h <;> simp_all
  inf_le_right x y := le_iff.2 fun f a h ↦ by
    change (if x f = y f then x f else none) = some a at h
    split at h <;> simp_all
  le_inf x y z hxy hxz := le_iff.2 fun f a h ↦
    show (if y f = z f then y f else none) = some a by
      simp [le_iff.1 hxy f a h, le_iff.1 hxz f a h]

theorem inf_apply (x y : Features) (f : Feature) :
    (x ⊓ y) f = if x f = y f then x f else none := rfl

/-- Bundles under extension are the families of partial values. -/
noncomputable def toPartOrderIso : Features ≃o ∀ f : Feature, Part f.Value where
  toEquiv := Equiv.piCongrRight fun _ ↦ Part.equivOption.symm
  map_rel_iff' {x y} :=
    show (∀ f, ∀ a ∈ (x f : Part f.Value), a ∈ (y f : Part f.Value)) ↔ _ by
      simp only [Part.mem_coe, Option.mem_def]; rfl

@[simp] theorem toPartOrderIso_apply (x : Features) (f : Feature) :
    toPartOrderIso x f = ↑(x f) := rfl

/-- Two bundles are compatible when they differ at no feature both value. -/
theorem compat_iff : Compat x y ↔ ∀ f, x f = none ∨ y f = none ∨ x f = y f := by
  rw [Compat, ← toPartOrderIso.bddAbove_image, Set.image_pair, bddAbove_pi]
  simp only [Set.image_pair]
  exact forall_congr' fun _ ↦ Part.bddAbove_pair_coe_iff

instance (x y : Features) : Decidable (Compat x y) := decidable_of_iff _ compat_iff.symm

/-- The index of a bundle, its φ-features: the restriction to the features of the φ-dimensions. -/
def index (x : Features) : Features := fun f ↦ if f.dimension ∈ Dimension.phi then x f else none

/-- The person of a bundle, a value or none. -/
def person (x : Features) : Option Person := x .person

/-- The clusivity of a bundle, a value or none. -/
def clusivity (x : Features) : Option Clusivity := x .clusivity

/-- The bundle with the feature `f` set to the value `v`. -/
def set (f : Feature) (v : f.Value) (b : Features) : Features := Function.update b f (some v)

/-- The bundle specifying the named values and nothing else. -/
def of (person : Option Person := none) (clusivity : Option Clusivity := none)
    (number : Option Number := none) (gender : Option UD.Gender := none)
    (case : Option Case := none) (definiteness : Option UD.Definite := none) : Features
  | .person => person
  | .clusivity => clusivity
  | .number => number
  | .gender => gender
  | .case => case
  | .definiteness => definiteness

/-- The bundle valued in person and number alone. -/
def personNumber (p : Person) (n : Number) : Features := set .person p (set .number n ⊥)

/-- A bundle is plural when its number is. -/
def IsPlural (b : Features) : Prop := b .number = some Number.plural

instance (b : Features) : Decidable b.IsPlural := inferInstanceAs (Decidable (_ = _))

/-- The six bundles of the first, second and third persons in the singular and the plural, the
cells of a paradigm without clusivity or a dual. -/
def personNumberCells : List Features :=
  [Number.singular, .plural].flatMap fun n ↦
    [Person.first, .second, .third].map (personNumber · n)

end Features

instance : Repr Features where
  reprPrec b _ := repr (b .person, b .clusivity, b .number, b .gender, b .case, b .definiteness)

end Agreement
