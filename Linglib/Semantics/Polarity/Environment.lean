/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Natural.Environment
public import Linglib.Semantics.Negation.Strength.ProjectivitySignature
public import Linglib.Semantics.Alternatives.WithAlternatives
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Action.Defs

/-!
# Environments of a polarity item

A *domain* of a polarity item is a constituent in which its acceptability is evaluated. The
environment of the item in a domain is the meaning of the domain as a function of the meaning of
the item, with a signature whose function class contains that function. The *path* of an item
consists of the environment of its minimal domain and the layers between successive domains.

Along the chain of domains from the item to the sentence, each environment is the environment
below it under a layer, and its sign is the product of the signs below it. A property of
environments can therefore hold of one domain, fail of the next and hold again of the one after.
An environment has every strength of negation that its signature realizes.

## Main definitions

* `PolarityItem.Path`: the environment of the minimal domain of an item and the layers above it.
* `PolarityItem.Path.Licenses`: some domain of the path has a given property.

## Main results

* `PolarityItem.Path.environment_cons`: the environment of each domain is the environment of the
  domain below it under a layer.
* `NaturalLogic.Environment.hasStrength_of_le_negationStrength`: an environment has every strength
  of negation that its signature realizes.

## Implementation notes

* A signature whose class contains an environment can understate the strength of the
  environment. A proof that a domain does not carry a strength therefore requires meanings of the
  item at which the environment fails that strength.
* The layers of a path are maps of one lattice to itself, so every domain of a path has the same
  type of meaning.

## References

* [gajewski-2005]
* [homer-2021]
* [icard-2012]
* [zwarts-1998]
-/

@[expose] public section

namespace NaturalLogic.Environment

variable {σ P : Type*} [BooleanAlgebra σ] [BooleanAlgebra P] (e : Environment σ P)
  {s : Negation.Strength}

/-- An environment has every strength of negation that its signature realizes. -/
theorem hasStrength_of_le_negationStrength
    (hs : (s : WithBot Negation.Strength) ≤ e.signature.negationStrength) :
    Negation.HasStrength e s :=
  .of_toProjectivitySignature <|
    e.holdsFor.of_le (ProjectivitySignature.coe_le_negationStrength_iff.1 hs)

end NaturalLogic.Environment

namespace PolarityItem

open NaturalLogic


/-! ### Paths -/

/-- The path of a polarity item from its minimal domain to the sentence. It consists of the
environment of the minimal domain and the layers between successive domains, outermost first. -/
structure Path (σ P : Type*) [Lattice σ] [BoundedOrder σ] [Lattice P] [BoundedOrder P] where
  /-- The environment of the minimal domain. -/
  minimal : Environment σ P
  /-- The layers between successive domains, outermost first. -/
  layers : List (Environment P P)

namespace Path

variable {σ P : Type*} [Lattice σ] [BoundedOrder σ] [Lattice P] [BoundedOrder P] (p : Path σ P)

/-- The environment of the domain reached through the layers `t`, which act together on the
minimal environment. -/
def environment (t : List (Environment P P)) : Environment σ P :=
  t.prod • p.minimal

@[simp]
theorem environment_nil : p.environment [] = p.minimal :=
  one_smul _ _

/-- The environment of each domain is the environment of the domain below it under a layer. -/
@[simp]
theorem environment_cons (l : Environment P P)
    (t : List (Environment P P)) :
    p.environment (l :: t) = l • p.environment t := by
  rw [environment, environment, List.prod_cons, mul_smul]

section WithAlternatives

/-- The meaning of the domain reached through the layers `t`, together with its alternatives, when
`A` gives the alternatives of the minimal domain. The layers apply to each alternative. -/
def withAlternatives (A : σ → Set P) (t : List (Environment P P)) (x : σ) :
    WithAlternatives P :=
  ⇑t.prod <$> ⟨p.minimal x, A x⟩

@[simp]
theorem ordinary_withAlternatives (A : σ → Set P)
    (t : List (Environment P P)) (x : σ) :
    (p.withAlternatives A t x).ordinary = p.environment t x :=
  rfl

@[simp]
theorem withAlternatives_nil (A : σ → Set P) (x : σ) :
    p.withAlternatives A [] x = ⟨p.minimal x, A x⟩ :=
  id_map _

@[simp]
theorem withAlternatives_cons (A : σ → Set P) (l : Environment P P)
    (t : List (Environment P P)) (x : σ) :
    p.withAlternatives A (l :: t) x = ⇑l <$> p.withAlternatives A t x := by
  simp only [withAlternatives, List.prod_cons, Environment.coe_mul]
  exact comp_map _ _ _

end WithAlternatives

end Path

/-! ### Licensing -/

namespace Path

variable {σ P : Type*} [Lattice σ] [BoundedOrder σ] [Lattice P] [BoundedOrder P] (p : Path σ P)

/-- Some domain of the path has the property `A` with respect to the position of the item, as a
licensing condition requires of a property of environments in which the item is acceptable. -/
def Licenses (A : (σ → P) → Prop) : Prop :=
  ∃ t ∈ p.layers.tails, A (p.environment t)

end Path

end PolarityItem
