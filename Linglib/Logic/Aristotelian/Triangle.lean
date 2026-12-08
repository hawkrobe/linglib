module

public import Linglib.Logic.Aristotelian.Square
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Tactic.DeriveFintype

/-!
# The triangle of opposition

This file defines the vertices of the triangle of opposition and the square of opposition they
carry. The vertices are Jespersen's tripartition *all*, *some* and *none*, whose middle term is
*some but not all*, the conjunction `I ⊓ O` of the two particular corners of the square; modally
they are the necessary, the contingent and the impossible. The elements of a square at its
vertices, those other than `⊥`, are the cells of the partition of logical space that its two
universal corners induce, which Demey and Smessaert call the anchor formulas of the square.

Each corner is the set of vertices at which it holds: `A = {all}`, `E = {none}`,
`I = {someNotAll, all}` and `O = {none, someNotAll}`. These sets satisfy the relations of the
square in `Finset Triangle`, and the square they form is the generic one: every square with the
relations in a Boolean algebra is its image under a bounded lattice homomorphism, which is proved
in `Logic/Aristotelian/Square/Hom.lean`.

## Main definitions

* `Triangle`: the vertices *none*, *some but not all* and *all*.
* `Triangle.corners`: the square whose corners are the sets of vertices at which they hold.

## References

* [horn-2001]
* [demey-smessaert-2018]
-/

@[expose] public section

namespace Aristotelian

/-- The vertices of the triangle of opposition. -/
inductive Triangle where
  /-- *None*, the universal negative `E`. -/
  | none
  /-- *Some but not all*, the conjunction of the two particulars `I` and `O`. -/
  | someNotAll
  /-- *All*, the universal affirmative `A`. -/
  | all
  deriving DecidableEq, Repr, Fintype

namespace Triangle

theorem univ_eq : (Finset.univ : Finset Triangle) = {.none, .someNotAll, .all} := rfl

/-- The square whose corners are the sets of vertices at which they hold. -/
def corners : Square (Finset Triangle) :=
  ⟨{.all}, {.none}, {.someNotAll, .all}, {.none, .someNotAll}⟩

/-- The sets of vertices at which the corners hold satisfy the relations of the square. -/
theorem squareRelations_corners : SquareRelations corners :=
  .of_disjoint (by decide) (by decide) (by decide)

end Triangle

end Aristotelian
