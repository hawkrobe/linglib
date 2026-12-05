module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Grano2026` — typed example data

Auto-generated from `Linglib/Data/Examples/Grano2026.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Grano2026.Examples`.
-/

@[expose] public section

namespace Grano2026.Examples

def ex_1 : Datum :=
  { id := "grano2026_1"
    source := ⟨"grano-2026", "(1)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "There is a book for you to read on the table."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .acceptable), ("weakNecessity", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "a"), ("frame", "there")] }

def ex_2_the : Datum :=
  { id := "grano2026_2_the"
    source := ⟨"grano-2026", "(2)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "The book for you to read is on the table."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .unacceptable), ("weakNecessity", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "the"), ("frame", "stage-level")] }

def ex_2_each : Datum :=
  { id := "grano2026_2_each"
    source := ⟨"grano-2026", "(2)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Each book for you to read is on the table."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .unacceptable), ("weakNecessity", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "each"), ("frame", "stage-level")] }

def ex_2_every : Datum :=
  { id := "grano2026_2_every"
    source := ⟨"grano-2026", "(2)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Every book for you to read is on the table."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .unacceptable), ("weakNecessity", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "every"), ("frame", "stage-level")] }

def ex_8a : Datum :=
  { id := "grano2026_8a"
    source := ⟨"grano-2026", "(8a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Cats that you could adopt are in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "could"), ("determiner", "bare plural"), ("frame", "stage-level")] }

def ex_8b : Datum :=
  { id := "grano2026_8b"
    source := ⟨"grano-2026", "(8b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... There are several cats that you could adopt in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "could"), ("determiner", "several"), ("frame", "there")] }

def ex_8c : Datum :=
  { id := "grano2026_8c"
    source := ⟨"grano-2026", "(8c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Several cats that you could adopt are in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "could"), ("determiner", "several"), ("frame", "stage-level")] }

def ex_8d : Datum :=
  { id := "grano2026_8d"
    source := ⟨"grano-2026", "(8d)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Several of the cats that you could adopt are in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "could"), ("determiner", "several of the"), ("frame", "stage-level")] }

def ex_8e : Datum :=
  { id := "grano2026_8e"
    source := ⟨"grano-2026", "(8e)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Every cat that you could adopt is in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "could"), ("determiner", "every"), ("frame", "stage-level")] }

def ex_9a : Datum :=
  { id := "grano2026_9a"
    source := ⟨"grano-2026", "(9a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Cats that you should adopt are in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .questionable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "should"), ("determiner", "bare plural"), ("frame", "stage-level")] }

def ex_9b : Datum :=
  { id := "grano2026_9b"
    source := ⟨"grano-2026", "(9b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... There are several cats that you should adopt in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .questionable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "should"), ("determiner", "several"), ("frame", "there")] }

def ex_9c : Datum :=
  { id := "grano2026_9c"
    source := ⟨"grano-2026", "(9c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Several cats that you should adopt are in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .questionable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "should"), ("determiner", "several"), ("frame", "stage-level")] }

def ex_9d : Datum :=
  { id := "grano2026_9d"
    source := ⟨"grano-2026", "(9d)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Several of the cats that you should adopt are in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .questionable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "should"), ("determiner", "several of the"), ("frame", "stage-level")] }

def ex_9e : Datum :=
  { id := "grano2026_9e"
    source := ⟨"grano-2026", "(9e)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Every cat that you should adopt is in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .questionable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "should"), ("determiner", "every"), ("frame", "stage-level")] }

def ex_10a : Datum :=
  { id := "grano2026_10a"
    source := ⟨"grano-2026", "(10a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Cats for you to adopt are in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "for"), ("determiner", "bare plural"), ("frame", "stage-level")] }

def ex_10b : Datum :=
  { id := "grano2026_10b"
    source := ⟨"grano-2026", "(10b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... There are several cats for you to adopt in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "for"), ("determiner", "several"), ("frame", "there")] }

def ex_10c : Datum :=
  { id := "grano2026_10c"
    source := ⟨"grano-2026", "(10c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Several cats for you to adopt are in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .variable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "for"), ("determiner", "several"), ("frame", "stage-level")] }

def ex_10d : Datum :=
  { id := "grano2026_10d"
    source := ⟨"grano-2026", "(10d)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Several of the cats for you to adopt are in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .questionable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "for"), ("determiner", "several of the"), ("frame", "stage-level")] }

def ex_10e : Datum :=
  { id := "grano2026_10e"
    source := ⟨"grano-2026", "(10e)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You may adopt at most one cat... Every cat for you to adopt is in the next room."
    glossedTokens := []
    context := "At an animal shelter whose policy allows only one cat adoption per family, the speaker says the preamble and one of the continuations."
    judgment := .questionable
    contrasts := []
    readings := []
    paperFeatures := [("modal", "for"), ("determiner", "every"), ("frame", "stage-level")] }

def ex_61a : Datum :=
  { id := "grano2026_61a"
    source := ⟨"grano-2026", "(61a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Books for my first grader to read are not heavy."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "bare plural"), ("frame", "individual-level")] }

def ex_61b : Datum :=
  { id := "grano2026_61b"
    source := ⟨"grano-2026", "(61b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Snacks for you to eat before dinner are low in calories."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "bare plural"), ("frame", "individual-level")] }

def ex_66_1 : Datum :=
  { id := "grano2026_66_1"
    source := ⟨"grano-2026", "(66)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Always, books for my first grader to read are not heavy."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "bare plural"), ("frame", "adverb")] }

def ex_66_2 : Datum :=
  { id := "grano2026_66_2"
    source := ⟨"grano-2026", "(66)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "In general, books for my first grader to read are not heavy."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "bare plural"), ("frame", "adverb")] }

def ex_66_3 : Datum :=
  { id := "grano2026_66_3"
    source := ⟨"grano-2026", "(66)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "For the most part, books for my first grader to read are not heavy."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "bare plural"), ("frame", "adverb")] }

def ex_66_4 : Datum :=
  { id := "grano2026_66_4"
    source := ⟨"grano-2026", "(66)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Sometimes, books for my first grader to read are not heavy."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "bare plural"), ("frame", "adverb")] }

def ex_67_the : Datum :=
  { id := "grano2026_67_the"
    source := ⟨"grano-2026", "(67)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "The book for my first grader to read is not heavy."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .unacceptable), ("weakNecessity", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "the"), ("frame", "individual-level")] }

def ex_67_each : Datum :=
  { id := "grano2026_67_each"
    source := ⟨"grano-2026", "(67)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Each book for my first grader to read is not heavy."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .unacceptable), ("weakNecessity", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "each"), ("frame", "individual-level")] }

def ex_67_every : Datum :=
  { id := "grano2026_67_every"
    source := ⟨"grano-2026", "(67)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Every book for my first grader to read is not heavy."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("possibility", .unacceptable), ("weakNecessity", .acceptable)]
    paperFeatures := [("modal", "for"), ("determiner", "every"), ("frame", "individual-level")] }

def all : List Datum := [ex_1, ex_2_the, ex_2_each, ex_2_every, ex_8a, ex_8b, ex_8c, ex_8d, ex_8e, ex_9a, ex_9b, ex_9c, ex_9d, ex_9e, ex_10a, ex_10b, ex_10c, ex_10d, ex_10e, ex_61a, ex_61b, ex_66_1, ex_66_2, ex_66_3, ex_66_4, ex_67_the, ex_67_each, ex_67_every]

/-- The modals of the relative clauses. -/
inductive Modal where
  /-- could: overt *could* in a finite relative -/
  | could
  /-- should: overt *should* in a finite relative -/
  | should
  /-- for: the silent modal of an infinitival relative -/
  | silent
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `modal`. -/
def modal (e : Datum) : Option Modal :=
  e.parse? "modal" [("could", .could), ("should", .should), ("for", .silent)]

/-- The determiners of the nominals holding the relatives. -/
inductive Determiner where
  /-- a: the indefinite article -/
  | a
  /-- bare plural: no determiner, with a plural noun -/
  | barePlural
  /-- several: *several* -/
  | several
  /-- several of the: the partitive *several of the* -/
  | severalOfThe
  /-- the: the definite article -/
  | the
  /-- each: *each* -/
  | each
  /-- every: *every* -/
  | every
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `determiner`. -/
def determiner (e : Datum) : Option Determiner :=
  e.parse? "determiner" [("a", .a), ("bare plural", .barePlural), ("several", .several),
    ("several of the", .severalOfThe), ("the", .the), ("each", .each), ("every", .every)]

/-- The frames the nominal holding the relative occurs in. -/
inductive Frame where
  /-- there: the pivot of a *there*-construction -/
  | there
  /-- stage-level: the subject of a stage-level predicate, as *is on the table* -/
  | stageLevel
  /-- individual-level: the subject of an individual-level predicate, as *are not heavy* -/
  | individualLevel
  /-- adverb: the subject of an individual-level predicate under an adverb of quantification -/
  | adverb
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `frame`. -/
def frame (e : Datum) : Option Frame :=
  e.parse? "frame" [("there", .there), ("stage-level", .stageLevel), ("individual-level", .individualLevel),
    ("adverb", .adverb)]

/-- The readings of the relative's modal. -/
inductive Reading where
  /-- possibility: the modal is read as *could* -/
  | possibility
  /-- weakNecessity: the modal is read as *should* -/
  | weakNecessity
  deriving DecidableEq, Repr, Fintype

/-- The name the rows give the reading. -/
def Reading.label : Reading → String
  | .possibility => "possibility"
  | .weakNecessity => "weakNecessity"

/-- The judgment a row records for the reading, if it records one. -/
def reading (e : Datum) (r : Reading) : Option Judgment :=
  e.readings.lookup r.label

end Grano2026.Examples
