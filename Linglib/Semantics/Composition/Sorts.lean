module

public import Linglib.Semantics.Composition.Effect

/-!
# The base sorts and their domains

The semantic types of the library are the types over five sorts of things: the entities and
indices of two-sorted type theory, and the times, degrees and eventualities of its extensions.
Truth values are a type of their own, which every type grammar has. An intension is a function
from worlds.

A model gives each sort a domain, and the domain of a type is its domain in the standard frame
based on them: the domain of `⟨a,b⟩` is every function from the domain of `a` to that of `b`.

## Main definitions

* `Interpreter.Base`: the base sorts.
* `Interpreter.Ty.intens`: intensions, the functions from worlds.
* `Interpreter.Domains`: the domains of the base sorts.
* `Interpreter.Domains.Dom`: the domain of each base sort.
* `Interpreter.Denotation`: a type with a value in its domain.

## Implementation notes

The sorts are one closed set, so that a lexical item has the same type in every study that uses
it, and a theory with fewer sorts leaves the others unused. A sort a model does not name has a
single element, so the domains are those of a frame, which are not empty, and a model that names
no worlds is extensional. Cardinalities are degrees: a numeral denotes on the scale `ℕ` in a
model whose degrees are the natural numbers.

## References

* [montague-1973]
* [gallin-1975]
* [heim-2001]
* [davidson-1967]
-/

@[expose] public section

namespace Interpreter

/-- The base sorts: entities, worlds, the indices of evaluation ([gallin-1975]), times, degrees
([heim-2001]), and eventualities ([davidson-1967]), events and states alike. -/
inductive Base where
  /-- Entities. -/
  | e
  /-- Worlds, or situations. -/
  | s
  /-- Times, or intervals. -/
  | i
  /-- Degrees. -/
  | d
  /-- Eventualities. -/
  | v
  deriving DecidableEq, Repr

namespace Ty

/-- Entities. -/
@[match_pattern] abbrev e : Ty Base := .base .e
/-- Worlds. -/
@[match_pattern] abbrev s : Ty Base := .base .s
/-- Times. -/
@[match_pattern] abbrev i : Ty Base := .base .i
/-- Degrees. -/
@[match_pattern] abbrev d : Ty Base := .base .d
/-- Eventualities. -/
@[match_pattern] abbrev v : Ty Base := .base .v

/-- Intensions `⟨s,a⟩`, the functions from worlds. -/
@[match_pattern] abbrev intens (a : Ty Base) : Ty Base := .fn .s a

/-- `⟨e,t⟩`, properties of individuals. -/
abbrev et : Ty Base := .fn .e .t
/-- `⟨e,⟨e,t⟩⟩`, relations between individuals. -/
abbrev eet : Ty Base := .fn .e (.fn .e .t)
/-- `⟨v,t⟩`, predicates of eventualities. -/
abbrev vt : Ty Base := .fn .v .t
/-- `⟨e,⟨v,t⟩⟩`, relations of individuals to eventualities, as thematic roles are. -/
abbrev evt : Ty Base := .fn .e (.fn .v .t)
/-- `⟨⟨e,t⟩,t⟩`, generalized quantifiers. -/
abbrev ett : Ty Base := .fn (.fn .e .t) .t
/-- `⟨⟨e,t⟩,⟨⟨e,t⟩,t⟩⟩`, determiners. -/
abbrev det : Ty Base := .fn (.fn .e .t) (.fn (.fn .e .t) .t)

end Ty

/-- The domains of the base sorts. A sort that a model does not name has a single element. -/
structure Domains where
  /-- The entities. -/
  entity : Type
  /-- The worlds. -/
  world : Type := Unit
  /-- The times. -/
  time : Type := Unit
  /-- The scale of degrees. -/
  degree : Type := Unit
  /-- The eventualities. -/
  eventuality : Type := Unit

/-- The domain of each base sort. -/
abbrev Domains.Dom (M : Domains) : Base → Type
  | .e => M.entity
  | .s => M.world
  | .i => M.time
  | .d => M.degree
  | .v => M.eventuality

/-- A denotation: a semantic type with a value in its domain. -/
abbrev Denotation (M : Domains) : Type := (a : Ty Base) × a.Dom M.Dom

end Interpreter
