/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Feature.Flat
public import Linglib.Data.UD.Features
public import Linglib.Syntax.Feature.Case.Basic
public import Linglib.Syntax.Feature.Number.Basic
public import Linglib.Syntax.Feature.Person.Defs

/-!
# Token features

The morphosyntactic features a word token carries: person, number and case, valued in the
analytical inventories `Person`, `Number` and `Case`, and gender, animacy, definiteness, degree,
pronoun type, numeral type, possessivity, reflexivity, verb form, tense, aspect, mood, voice,
evidentiality, polarity and politeness, valued in the Universal Dependencies tags. Gender has no
analytical inventory, a language's genders being its own; the other tag-valued features keep the
tags until an analytical inventory exists. Clusivity is a feature beside person, valued in
`Clusivity`, and the foreign-word, abbreviation and typo flags describe the written token rather
than its morphosyntax and stay in the annotation record. A token's features give each feature a
value or `⊥`, a slot of the flat order, so subsumption, unification and generalization are the
pointwise order, partial join and meet; the Universal Dependencies annotation of a token is the
matter of `Morphology/Word/UD.lean`.

## Main declarations

* `Morphology.Feature`, `Morphology.Feature.Value`: the features and their value types.
* `Morphology.Features`: the bundle, with the constructor `Features.of` naming the values it
  specifies.
* `Morphology.Features.IsWh`: an interrogative or relative pro-form.

## References

* [de-marneffe-zeman-2021]
* [shieber-1986]
-/

@[expose] public section

namespace Morphology

/-- The morphosyntactic features of a token. -/
inductive Feature where
  | person | clusivity | number | gender | animacy | case | definiteness | degree | pronType
  | numType
  | poss | reflex | verbForm | tense | aspect | mood | voice | evident | polarity | polite
  deriving DecidableEq, Repr, Fintype

/-- A feature takes its values in the analytical inventory for person, number and case and in
the Universal Dependencies tags otherwise, possessivity and reflexivity being privative. -/
abbrev Feature.Value : Feature → Type
  | .person => Person
  | .clusivity => Clusivity
  | .number => Number
  | .gender => UD.Gender
  | .animacy => UD.Animacy
  | .case => Case
  | .definiteness => UD.Definite
  | .degree => UD.Degree
  | .pronType => UD.PronType
  | .numType => UD.NumType
  | .poss => Unit
  | .reflex => Unit
  | .verbForm => UD.VerbForm
  | .tense => UD.Tense
  | .aspect => UD.Aspect
  | .mood => UD.Mood
  | .voice => UD.Voice
  | .evident => UD.Evident
  | .polarity => UD.Polarity
  | .polite => UD.Polite

instance (t : Feature) : DecidableEq t.Value := by cases t <;> exact inferInstance

instance (t : Feature) : Repr t.Value := by cases t <;> exact inferInstance

/-- A token's features give each feature a value or `⊥`. -/
abbrev Features := (f : Feature) → Flat f.Value

instance : DecidableLT Features := decidableLTOfDecidableLE

namespace Features

/-- The bundle specifying the named values and nothing else. -/
def of (person : Option Person := none) (number : Option Number := none)
    (gender : Option UD.Gender := none) (animacy : Option UD.Animacy := none)
    (case : Option Case := none) (definiteness : Option UD.Definite := none)
    (degree : Option UD.Degree := none) (pronType : Option UD.PronType := none)
    (numType : Option UD.NumType := none) (poss : Option Unit := none)
    (reflex : Option Unit := none) (verbForm : Option UD.VerbForm := none)
    (tense : Option UD.Tense := none) (aspect : Option UD.Aspect := none)
    (mood : Option UD.Mood := none) (voice : Option UD.Voice := none)
    (evident : Option UD.Evident := none) (polarity : Option UD.Polarity := none)
    (polite : Option UD.Polite := none) (clusivity : Option Clusivity := none) : Features
  | .person => person
  | .clusivity => clusivity
  | .number => number
  | .gender => gender
  | .animacy => animacy
  | .case => case
  | .definiteness => definiteness
  | .degree => degree
  | .pronType => pronType
  | .numType => numType
  | .poss => poss
  | .reflex => reflex
  | .verbForm => verbForm
  | .tense => tense
  | .aspect => aspect
  | .mood => mood
  | .voice => voice
  | .evident => evident
  | .polarity => polarity
  | .polite => polite

instance : Repr Features where
  reprPrec f _ :=
    repr (f .person, f .clusivity, f .number, f .gender, f .animacy, f .case, f .definiteness,
      f .degree, f .pronType, f .numType, f .poss, f .reflex, f .verbForm, f .tense, f .aspect, f .mood,
      f .voice, f .evident, f .polarity, f .polite)

/-- The token is an interrogative or relative pro-form. -/
def IsWh (f : Features) : Prop := f .pronType = some .Int ∨ f .pronType = some .Rel

instance (f : Features) : Decidable f.IsWh := inferInstanceAs (Decidable (_ ∨ _))

end Features

end Morphology
