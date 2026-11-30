/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Feature.Case.Function
public import Linglib.Morphology.Morph.Basic
public import Mathlib.Data.Finset.Image

/-!
# Adpositions

An adposition is a grammatical word that forms a phrase with a term it governs and, like a case
affix, relates that term to another unit, mostly a verb, noun or adjective, by marking the
grammatical and semantic link between them (Hagège's definition, p. 8). Case markers and
adpositions cannot be told apart consistently across languages (Haspelmath p. 97), so an entry
records the relations it marks as the functions that case markers mark (`Case.Function`), a set
because adpositions are polysemous, beside its exponent as morphs, the positions it takes
relative to its term, and the complements it takes. An adposition may occur without its term:
*in* is transitive in *She stayed in the house* and intransitive in *She stayed in* (Huddleston
and Pullum p. 635), the entity the term would refer to being given by the context (Hagège
p. 54).

## Main definitions

* `Adposition`: the entry.
* `Adposition.Linearization`, `Adposition.Complement`: positions and complement kinds.
* `Adposition.IsPreposition`, `IsPostposition`, `IsCircumposition`, `IsAmbiposition`: the
  position classes.
* `Adposition.Takes`, `IsIntransitive`, `IsTransitive`, `IsParticle`: valence.
* `Adposition.IsSimple`, `form`: the exponent.
* `Adposition.IsSpatial`: an adposition marking a spatial value.

## Main results

* `Adposition.isParticle_iff`: a particle takes no complement.

## Implementation notes

* The positions are Dryer's prepositions, postpositions and inpositions (WALS chapter 85) and
  the circumpositions, whose two parts stand at the beginning and the end of the phrase (Hagège
  p. 115). They are a set, since an ambiposition is one adposition that can be preposed or
  postposed to its term (Hagège p. 114), as Dutch *op* is; two adpositions that share a form,
  each restricted to its own position, are homonyms rather than one ambiposition (p. 115), and
  two entries. A circumposition lists its pieces in surface order, the first before the term.
* The transitive and intransitive uses of one preposition are one entry, as in Huddleston and
  Pullum (p. 635). A particle, which governs no term and so falls outside Hagège's definition,
  is an entry as well, so that a circumposition such as Dutch *over … heen* is made of entries.
* Haspelmath's *flag*, his term for case markers and adpositions together, is a bound form, and
  an adposition that can occur in isolation is not one (pp. 96, 99); the entries are
  adpositions bound or free, the attachment of each piece recorded in its morph.
* `IsSimple` is Hagège's simple adposition; his complex adposition is an adposition with a case
  affix (§2.2.3), which he keeps apart from a compound one (p. 129).
* `functions` is `∅` where no function fits, as for *despite*.
* The case an adposition governs on its complement (Corbett) is a fact about a language's own
  case values and is left to the language files.

## References

* [hagege-2010]
* [haspelmath-2019]
* [huddleston-pullum-2002]
* [blake-2001]
* [corbett-2026]
* [dryer-2013-wals]
-/

@[expose] public section

open Morphology (Morph)

namespace Adposition

/-- The positions an adposition can take relative to the term it governs. -/
inductive Linearization where
  /-- A preposition precedes the term. -/
  | pre
  /-- A postposition follows the term. -/
  | post
  /-- A circumposition brackets the term, one piece on each side. -/
  | circum
  /-- An inposition occurs inside the term. -/
  | inposition
  deriving DecidableEq, Repr, Fintype

/-- The kinds of term an adposition governs. -/
inductive Complement where
  /-- A noun phrase, *in the garden*. -/
  | np
  /-- An adpositional phrase, Dutch *van boven de kast* 'from above the cupboard'. -/
  | pp
  /-- A clause, *after he had arrived*. -/
  | clause
  /-- An adjective phrase, Dutch *sinds kort* 'since recently'. -/
  | ap
  /-- A measure phrase, *for three hours*, *three days ago*. -/
  | measure
  /-- A subject with its predicate, the absolute construction, Dutch *met Jan ziek* 'with Jan
  ill'. -/
  | smallClause
  deriving DecidableEq, Repr, Fintype

end Adposition

/-- An adposition is its exponent, the positions it takes relative to the term it governs, the
functions it marks, and the complements it takes, `none` for its use without
one. -/
structure Adposition where
  /-- The exponent, in surface order. -/
  morphs : List Morph
  /-- The positions relative to the governed term. -/
  linearization : Finset Adposition.Linearization
  /-- The functions marked. -/
  functions : Finset Case.Function
  /-- The complements taken; `none` is the use without a complement. -/
  complements : Finset (Option Adposition.Complement)
  deriving DecidableEq

namespace Adposition

variable (a : Adposition)

/-! ### The exponent -/

/-- The surface form of the exponent in boundary notation. -/
def form : String := Morph.surface a.morphs

instance : Repr Adposition := ⟨fun a _ ↦ a.form⟩

/-- A simple adposition cannot be analysed into component parts, so it is a single morph; *van …
af* is not simple. -/
def IsSimple : Prop := a.morphs.length = 1

instance : Decidable a.IsSimple := inferInstanceAs (Decidable (_ = _))

/-! ### Position -/

/-- The adposition precedes its term. -/
def IsPreposition : Prop := .pre ∈ a.linearization

/-- The adposition follows its term. -/
def IsPostposition : Prop := .post ∈ a.linearization

/-- The adposition brackets its term. -/
def IsCircumposition : Prop := .circum ∈ a.linearization

/-- An ambiposition is preposed or postposed to its term. -/
def IsAmbiposition : Prop := a.IsPreposition ∧ a.IsPostposition

instance : Decidable a.IsPreposition := inferInstanceAs (Decidable (_ ∈ _))
instance : Decidable a.IsPostposition := inferInstanceAs (Decidable (_ ∈ _))
instance : Decidable a.IsCircumposition := inferInstanceAs (Decidable (_ ∈ _))
instance : Decidable a.IsAmbiposition := inferInstanceAs (Decidable (_ ∧ _))

/-! ### Valence -/

/-- The adposition takes a complement of kind `c`. -/
def Takes (c : Complement) : Prop := some c ∈ a.complements

/-- The adposition occurs without a complement. -/
def IsIntransitive : Prop := none ∈ a.complements

/-- The adposition takes some complement. -/
def IsTransitive : Prop := ∃ c, a.Takes c

/-- A particle occurs only without a complement. -/
def IsParticle : Prop := ∀ c ∈ a.complements, c = none

instance (c : Complement) : Decidable (a.Takes c) := inferInstanceAs (Decidable (_ ∈ _))
instance : Decidable a.IsIntransitive := inferInstanceAs (Decidable (_ ∈ _))
instance : Decidable a.IsTransitive := inferInstanceAs (Decidable (∃ c, a.Takes c))
instance : Decidable a.IsParticle := inferInstanceAs (Decidable (∀ c ∈ a.complements, c = none))

theorem isParticle_iff : a.IsParticle ↔ ¬ a.IsTransitive := by
  simp [IsParticle, IsTransitive, Takes, Option.forall]

/-! ### The values marked -/

/-- A spatial adposition marks a spatial function. -/
def IsSpatial : Prop := ∃ f ∈ a.functions, f.kind = .spatial

instance : Decidable a.IsSpatial := inferInstanceAs (Decidable (∃ f ∈ a.functions, _))

end Adposition
