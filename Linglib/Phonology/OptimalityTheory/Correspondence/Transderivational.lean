/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Correspondence.Coindexation
public import Linglib.Phonology.OptimalityTheory.Filtration

/-!
# Transderivational correspondence

This file defines the candidates and constraints of Benua's transderivational correspondence
theory, in which a derived word and its base stand in an output–output correspondence whose
identity constraints are ranked with markedness and with the faithfulness of each word to its own
input. A candidate is a subparadigm, the two words with their inputs and the three relations.
Every constraint of the hierarchy is read at both words. Recursive evaluation is evaluation by
the recursions of the hierarchy at the base and then the derived word, and summed evaluation is
evaluation by its summation over the two.

## Main definitions

* `Transderivational.paradigm`: a subparadigm, its OO relation induced by the two IO relations.
* `Transderivational.ParadigmConstraint`: a constraint read at the base and at the derived word,
  with `markedness`, `ioFaith` and `ooIdentity`.

## Main statements

* `Transderivational.evalOn_map_base_ooIdentity`: an OO-Identity constraint never chooses among
  the candidates for a simplex word.

## Implementation notes

* OO-Identity is vacuous at the base, a simplex word that bears no OO relation of its own.

## References

* [benua-1997]
-/

@[expose] public section

namespace OptimalityTheory.Transderivational

variable {α L : Type*}

/-- The four positions of a subparadigm, each word with its own input. -/
inductive Role
  | baseInput | base | derivInput | derivative
  deriving DecidableEq

/-- The indices a position `j` of an output bears on the OO relation, given the index pairs
`io` of the output with an input of length `n`: the input positions it realises, or, when it
realises none, an index for its site, the last input position realised at or before it. -/
def ooIndices (n : ℕ) (io : List (ℕ × ℕ)) (j : ℕ) : List ℕ :=
  match ((io.filter fun p ↦ p.1 < n ∧ p.2 = j).map (·.1)) with
  | [] => [n + 1 + (((io.filter fun p ↦ p.1 < n ∧ p.2 ≤ j).map (·.1)).max?.getD n)]
  | l => l

/-- The subparadigm whose OO relation runs through the derived word's input: the base's input
stands in the derived word's at `offset`, so that the OO relation links the realisations of
each segment of the base's input, and the epenthetic segments at a common site. -/
def paradigm (bIn b dIn d : List α) (ioB ioD : List (ℕ × ℕ)) (offset : ℕ := 0) :
    Correspondence.Coindexation Role α where
  form
    | .baseInput => bIn.zipIdx.map fun x ↦ (x.1, fun | .base => [x.2] | _ => [])
    | .base => b.zipIdx.map fun x ↦ (x.1, fun
      | .baseInput => (ioB.filter (·.2 = x.2)).map (·.1)
      | .derivative => ooIndices dIn.length (ioB.map fun rp ↦ (rp.1 + offset, rp.2)) x.2
      | _ => [])
    | .derivInput => dIn.zipIdx.map fun x ↦ (x.1, fun | .derivative => [x.2] | _ => [])
    | .derivative => d.zipIdx.map fun x ↦ (x.1, fun
      | .derivInput => (ioD.filter (·.2 = x.2)).map (·.1)
      | .base => ooIndices dIn.length ioD x.2
      | _ => [])

/-- The two words of a subparadigm, the base first. -/
inductive Word
  | base | derived
  deriving DecidableEq

/-- The position of a word's input. -/
def Word.input : Word → Role
  | .base => .baseInput
  | .derived => .derivInput

/-- The position of a word's output. -/
def Word.output : Word → Role
  | .base => .base
  | .derived => .derivative

/-- A constraint of the hierarchy, read at each word of the subparadigm. -/
abbrev ParadigmConstraint (α : Type*) := Word → Constraint (Correspondence.Coindexation Role α)

/-- A markedness constraint, read off each output. -/
def markedness (m : List α → ℕ) : ParadigmConstraint α :=
  fun w c ↦ m (c.string w.output)

/-- An IO-Faith constraint, read off each word's IO relation. -/
def ioFaith (f : Correspondence.Coindexation Role α → Role → Role → ℕ) : ParadigmConstraint α :=
  fun w c ↦ f c w.input w.output

/-- An OO-Identity constraint is read off the OO relation at the derived word, and is vacuous at
the base. -/
def ooIdentity (f : Correspondence.Coindexation Role α → Role → Role → ℕ) : ParadigmConstraint α
  | .base => fun _ ↦ 0
  | .derived => fun c ↦ f c .base .derivative

/-- A simplex word bears no OO relation, so an OO-Identity constraint never chooses among the
candidates for a base: the base's copy of a hierarchy selects what it selects without the
constraint. -/
theorem evalOn_map_base_ooIdentity {cand : L → Correspondence.Coindexation Role α}
    {labels : Finset L} {top rest : List (ParadigmConstraint α)}
    (f : Correspondence.Coindexation Role α → Role → Role → ℕ) :
    Constraint.evalOn cand labels ((top ++ ooIdentity f :: rest).map (· .base)) =
      Constraint.evalOn cand labels ((top ++ rest).map (· .base)) := by
  simp only [Constraint.evalOn, List.map_append, List.map_cons, Constraint.eval_append]
  exact Constraint.eval_cons_of_forall_eq fun _ _ _ _ ↦ rfl

end OptimalityTheory.Transderivational
