/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Space.Defs
public import Linglib.Syntax.Category.Pronoun.Basic

/-!
# Proforms

The pronouns divide into the personal pronouns, which denote speech roles, and the proforms: the
demonstratives, interrogatives, indefinites and relatives [bhat-2004]. A proform is made of two
elements. Its general term names the ontological category it ranges over, a person (*who*,
*someone*), a thing (*what*, *something*) or a place (*where*, *somewhere*), and its pronominal
element gives its function. The proforms of a language therefore line up in a table of
correlatives, with a row for each general term and a column for each pronominal element
[haspelmath-1997].

This file defines the ontological categories and the proform with its categories. The function is
given by the kind of the proform, interrogative, indefinite or demonstrative, each defined in its
own file, and a proform of no kind is an indeterminate, such as Japanese *dare*, whose particle or
clause gives it its function. A place proform may distinguish a direction, as Hungarian *hol*
'where', *hova* 'whither' and *honnan* 'whence' do. Proforms cut across the word classes
[diessel-2003], and the categories of a proform give it its word classes by default: a pronoun, a
determiner or an adverb.

## Main definitions

* `ProForm.OntologicalCategory`: the general terms of proforms.
* `ProForm.OntologicalCategory.upos c`: the word class a proform of category `c` has by default.
* `ProForm`: a pronoun with its ontological categories and its word classes.

## Implementation notes

The directions within the place category are the values of `Locative.Direction`, place, goal,
source and route, rather than further categories, so that a directional proform and a spatial
case are classified alike. The direction is optional, and a place proform whose entry records
none has no direction.

A form that stands in more than one row of the table is one proform with those categories, as
Latvian *kas* is 'who' and 'what', and Italian *nessuno* is 'nobody' alone and 'no' before a noun.
The categories and the word classes are two sets, which the record does not pair: where the word
classes are the default, the class at each category is the one that category gives.

A form that is pronominal in one use and adnominal in another, as *this* is [bhat-2004], is one
proform with both word classes. The word classes are those of Universal Dependencies, which tags
a token by its use, so that a proform with the determiner class is one that occurs with a noun;
whether such a form is a determiner or a pronoun adjoined to the noun is not decided by the
record.

## TODO

* A proform used as a determiner has no general term of its own, the noun it occurs with
  supplying one [bhat-2004]. The determiner category stays because it is a row of Haspelmath's
  series tables, which also holds the forms that stand alone, as Japanese *dore* 'which one'; the
  attributive and nominal rows of other tables of correlatives are this category at the
  determiner and the pronoun word class.
* English *which* and *what* occur with a noun and alone, and only one word class is recorded for
  each.
* The word class of an amount proform differs across languages; the default is a pronoun's.

## References

* [bhat-2004]
* [haspelmath-1997]
* [diessel-2003]
-/

@[expose] public section

/-- The ontological categories of proforms. Person, thing, property, place, time, manner and
amount are the seven Haspelmath finds most often expressed by simple means, the cut between
person and thing (*somebody* against *something*) being made nearly everywhere. The commonest
addition is a distinction of direction within the place category, as *whither* and *whence*. Many
languages add a determiner (*which*) distinct from the substantival *who* and *what* and the
adjectival *what kind*, and some a reason (*why*), which English and German have as an
interrogative but not as an indefinite. -/
inductive ProForm.OntologicalCategory where
  /-- Person is the category of *somebody*, *someone* and interrogative *who*. -/
  | person
  /-- Thing is the category of *something* and interrogative *what*. -/
  | thing
  /-- Property or kind is the category of *some kind of* and interrogative *what kind*. -/
  | property
  /-- Place is the category of *somewhere* and interrogative *where*, with the direction the
  proform distinguishes, if any: static place for Hungarian *hol* 'where', goal for *hova*
  'whither', source for *honnan* 'whence' and route for Polish *tędy* 'this way'. -/
  | place (direction : Option Locative.Direction := none)
  /-- Time is the category of *sometime* and interrogative *when*. -/
  | time
  /-- Manner is the category of *somehow* and interrogative *how*. -/
  | manner
  /-- Amount is the category of *some amount* and interrogative *how much*. -/
  | amount
  /-- Determiner is the category of *some* N and interrogative *which*. -/
  | determiner
  /-- Reason is the category of *for some reason* and interrogative *why*. -/
  | reason
  deriving DecidableEq, Repr

namespace ProForm.OntologicalCategory

/-- The word class a category gives a proform by default: a pronoun where it stands for a person,
a thing or an amount, a determiner where it stands for a property or selects among the referents
of a noun, and an adverb where it stands for a place, a time, a manner or a reason. -/
def upos : OntologicalCategory → UD.UPOS
  | .person | .thing | .amount => .PRON
  | .property | .determiner => .DET
  | .place _ | .time | .manner | .reason => .ADV

end ProForm.OntologicalCategory

/-- A proform is a `Pronoun` with the ontological categories it stands for and the word classes
it is used in, which are those its categories fix unless the entry says otherwise. -/
@[ext]
structure ProForm extends Pronoun where
  /-- The ontological categories the form stands for, its general term: one for most forms, and
  several for a form that does not distinguish them, as Latvian *kas* is 'who' and 'what'. -/
  ontology : Finset ProForm.OntologicalCategory
  /-- The word classes the form is used in: those its categories give unless the entry says
  otherwise, and several for a form with several uses, as English *this* is a determiner before a
  noun and a pronoun alone. A class that is absent is unrecorded. -/
  cats : Finset UD.UPOS := ontology.image ProForm.OntologicalCategory.upos

instance : DecidableEq ProForm := fun _ _ ↦ decidable_of_iff _ ProForm.ext_iff.symm
