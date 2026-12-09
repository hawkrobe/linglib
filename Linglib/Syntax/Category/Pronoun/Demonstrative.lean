/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Feature.Person.Valued
public import Linglib.Syntax.Category.Pronoun.ProForm

/-!
# Demonstrative pronouns

A demonstrative pronoun is a proform with deictic content: the person feature value of the
referents in whose vicinity it locates its referent. English *this* is [+speaker] and *that*
[−speaker]; Catalan *aquest* is [+participant] and *aquell* [−participant]; Latin *hic*, *iste*
and *ille* are [+speaker], [+addressee] and [−participant]; and French *celui*, which enters no
deictic opposition without a locative, has no deictic content. A degree of distance, as the
medial term of a distance-oriented system has, is not recorded. German *der*, *die* and *das*,
traditionally called demonstrative pronouns, encode no deixis on Patel-Grosz and Grosz's analysis
and are personal pronouns here.

As a proform a demonstrative has a general term and a word class. The demonstrative determiner,
*this* in *this book*, has the determiner category, the noun supplying its general term
[bhat-2004], and so has the pronominal *this* 'this one', which is a pronoun; *here*, *then* and
*thus* have the place, time and manner categories. The demonstrative columns of a language's table
of correlatives are its demonstrative pronouns: Japanese *kore*, *kono* and *koko* stand beside
the interrogatives *dore*, *dono* and *doko*.

## Implementation notes

A form is recorded once for each word class, so that English *this* has a determiner record and a
pronoun record. The two share their deictic content, which the language file states once.

## References

* [harbour-2016]
* [terenghi-2023]
* [patel-grosz-grosz-2017]
* [bhat-2004]
* [tsujimura-2014]
-/

@[expose] public section

/-- A demonstrative pronoun is a `ProForm` with its deictic content, the person feature value of
the referents in whose vicinity it locates its referent. -/
@[ext]
structure DemonstrativePronoun extends ProForm where
  /-- The deictic content, none for a form that enters no deictic contrast. -/
  deixis : Option Person.ValuedFeature

instance : DecidableEq DemonstrativePronoun :=
  fun _ _ ↦ decidable_of_iff _ DemonstrativePronoun.ext_iff.symm
