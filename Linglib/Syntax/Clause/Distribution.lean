/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Relation.SetRel
public import Linglib.Syntax.Clause.Basic
public import Linglib.Syntax.Obligatoriness

/-!
# Distributions over sentence types and embedding contexts

A distribution records, for each sentence type in each embedding context, whether some element or
process is obligatory, optional or excluded there, as Bhatt and Dayal chart the polar question
particle of Hindi-Urdu across root, subordinated and quoted clauses.

## Main definitions

* `Clause.Distribution`: the `Obligatoriness` recorded in each cell.
* `Clause.Distribution.recorded`, `possible`, `required`: the relations a distribution
  determines.
* `Clause.Distribution.types`, `contexts`: the sentence types and the embedding contexts in which
  the element may occur.

## References

* [bhatt-dayal-2020]
-/

@[expose] public section

namespace Clause

/-! The licensing of a particle is a distribution. A distribution determines two relations on
cells, where the element or process is possible and where it is required. -/

/-- A distribution records how far an element or process is required in each cell; `none` means
that the source records nothing for the cell, not that it is excluded. It is a `def`, as `Set` is,
so that it does not inherit the instances of functions into `Option`, whose `⊔` would keep a cell
only one of two distributions records. -/
def Distribution := Cell → Option Obligatoriness

namespace Distribution

instance : DecidableEq Distribution :=
  inferInstanceAs (DecidableEq (Cell → Option Obligatoriness))

/-- A distribution is shown as its recorded cells. -/
instance : Repr Distribution :=
  ⟨fun d _ ↦ repr <|
    (SentenceType.enumList.flatMap fun t ↦ EmbeddingContext.enumList.map (t, ·)).filterMap
      fun c ↦ (d c).map (c, ·)⟩

variable (d : Distribution)

/-- The distribution recording no cell. -/
def empty : Distribution := fun _ ↦ none

/-- The cells the source records. -/
def recorded : SetRel SentenceType EmbeddingContext := {c | (d c).isSome}

/-- The cells where the element or process is required, the zone `Obligatoriness.required` of
`d` with an unrecorded cell read as excluded, which puts it in neither zone. -/
def required : SetRel SentenceType EmbeddingContext :=
  Obligatoriness.required fun c ↦ (d c).getD ⊥

/-- The cells where the element or process may occur, the zone `Obligatoriness.possible`. -/
def possible : SetRel SentenceType EmbeddingContext :=
  Obligatoriness.possible fun c ↦ (d c).getD ⊥

variable {d} {c : Cell}

@[simp]
theorem mem_recorded : c ∈ d.recorded ↔ d c ≠ none := by
  simp [recorded, Option.isSome_iff_ne_none]

@[simp]
theorem mem_required : c ∈ d.required ↔ d c = some .obligatory := by
  simp only [required, Obligatoriness.mem_required]; cases d c <;> simp

@[simp]
theorem mem_possible : c ∈ d.possible ↔ ∃ o ∈ d c, o ≠ .excluded := by
  simp only [possible, Obligatoriness.mem_possible]; cases d c <;> simp

instance : DecidablePred (· ∈ d.recorded) := fun _ ↦ inferInstanceAs (Decidable (_ = true))

instance : DecidablePred (· ∈ d.required) :=
  inferInstanceAs (DecidablePred (· ∈ Obligatoriness.required _))

instance : DecidablePred (· ∈ d.possible) :=
  inferInstanceAs (DecidablePred (· ∈ Obligatoriness.possible _))

/-- The sentence types in which the element may occur in some embedding context. -/
def types (d : Distribution) : Finset SentenceType := {t | t ∈ d.possible.dom}

/-- The embedding contexts in which the element may occur with some sentence type. -/
def contexts (d : Distribution) : Finset EmbeddingContext := {e | e ∈ d.possible.cod}

@[simp] theorem mem_types {t : SentenceType} : t ∈ d.types ↔ ∃ e, (t, e) ∈ d.possible := by
  simp [types, SetRel.mem_dom]

@[simp] theorem mem_contexts {e : EmbeddingContext} :
    e ∈ d.contexts ↔ ∃ t, (t, e) ∈ d.possible := by
  simp [contexts, SetRel.mem_cod]

@[simp, norm_cast] theorem coe_types : (d.types : Set SentenceType) = d.possible.dom := by
  ext; simp [types]

@[simp, norm_cast] theorem coe_contexts : (d.contexts : Set EmbeddingContext) = d.possible.cod := by
  ext; simp [contexts]

end Distribution

end Clause
