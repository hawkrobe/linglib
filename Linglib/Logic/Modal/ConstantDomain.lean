module

public import Mathlib.ModelTheory.Basic

/-!
# Constant-domain Kripke models

A *constant-domain* Kripke model for quantified modal logic has a set of worlds, an accessibility
relation between them, and at each world a first-order structure on one shared domain of
individuals. A symbol of the signature denotes a relation or a function on that domain at each
world, and the domain does not vary with the world.

## Main definitions

* `FirstOrder.Language.ModalStructure`: a constant-domain Kripke model.

## Implementation notes

Accessibility is `Finset`-valued, for computation, as the team-semantics consumers require; it
can be generalized to a `Prop`-valued relation when a consumer needs infinite branching.

## References

* [fitting-mendelsohn-2023]
-/

@[expose] public section

namespace FirstOrder.Language

variable {L : Language} {W M : Type*}

/-- A constant-domain Kripke model: an accessibility relation on the worlds `W` and, at each
world, an `L`-structure on the domain `M`. -/
structure ModalStructure (L : Language) (W M : Type*) where
  /-- The worlds accessible from each world. -/
  access : W → Finset W
  /-- The structure at each world. -/
  interp : W → L.Structure M

namespace ModalStructure

variable (K : ModalStructure L W M)

/-- The predicate a unary relation symbol denotes at a world. -/
def relInterp₁ (R : L.Relations 1) (w : W) (d : M) : Prop :=
  (K.interp w).RelMap R fun _ ↦ d

/-- The element a constant denotes at a world. -/
def constInterp (c : L.Constants) (w : W) : M :=
  (K.interp w).funMap c default

end ModalStructure

end FirstOrder.Language
