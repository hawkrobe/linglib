module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Inference
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `BuccolaCrnic2021` — typed example data

Auto-generated from `Linglib/Data/Examples/BuccolaCrnic2021.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace BuccolaCrnic2021.Examples`.
-/

@[expose] public section

namespace BuccolaCrnic2021.Examples

def ex2a : Datum :=
  { id := "buccolacrnic2021_ex2a"
    source := ⟨"buccola-crnic-2021", "(2a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I doubt that Mary and any boy have blue eyes"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "and"), ("predicate", "distributive"), ("number", "singular")] }

def ex2b : Datum :=
  { id := "buccolacrnic2021_ex2b"
    source := ⟨"buccola-crnic-2021", "(2b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "John didn't drink any whisky and the soda"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "and"), ("predicate", "distributive"), ("number", "mass")] }

def ex4a : Datum :=
  { id := "buccolacrnic2021_ex4a"
    source := ⟨"buccola-crnic-2021", "(4a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I doubt that Mary or any boy has blue eyes"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "or"), ("predicate", "distributive"), ("number", "singular")] }

def ex4b : Datum :=
  { id := "buccolacrnic2021_ex4b"
    source := ⟨"buccola-crnic-2021", "(4b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "John didn't drink any whisky or the soda"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "or"), ("predicate", "distributive"), ("number", "mass")] }

def ex7a : Datum :=
  { id := "buccolacrnic2021_ex7a"
    source := ⟨"buccola-crnic-2021", "(7a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I don't think that Mary and any boy here have ever laughed at my jokes"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "and"), ("predicate", "distributive"), ("number", "singular")] }

def ex7b : Datum :=
  { id := "buccolacrnic2021_ex7b"
    source := ⟨"buccola-crnic-2021", "(7b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I don't think that Mary and any boy here have ever collaborated"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "and"), ("predicate", "collective"), ("number", "singular")] }

def ex8a : Datum :=
  { id := "buccolacrnic2021_ex8a"
    source := ⟨"buccola-crnic-2021", "(8a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "John didn't drink the soda and any whisky"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "and"), ("predicate", "distributive"), ("number", "mass")] }

def ex8b : Datum :=
  { id := "buccolacrnic2021_ex8b"
    source := ⟨"buccola-crnic-2021", "(8b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "John didn't mix the soda and any whisky"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "and"), ("predicate", "collective"), ("number", "mass")] }

def ex10a : Datum :=
  { id := "buccolacrnic2021_ex10a"
    source := ⟨"buccola-crnic-2021", "(10a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I don't think that Mary and any boy here have ever laughed at each other's jokes"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "and"), ("predicate", "collective"), ("number", "singular")] }

def ex10b : Datum :=
  { id := "buccolacrnic2021_ex10b"
    source := ⟨"buccola-crnic-2021", "(10b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "The zookeeper didn't put any monkey and the lion into the same cage"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "and"), ("predicate", "collective"), ("number", "singular")] }

def ex10c : Datum :=
  { id := "buccolacrnic2021_ex10c"
    source := ⟨"buccola-crnic-2021", "(10c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "John denies that Mary and any student of hers have ever written a paper together"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "and"), ("predicate", "collective"), ("number", "singular")] }

def ex26 : Datum :=
  { id := "buccolacrnic2021_ex26"
    source := ⟨"buccola-crnic-2021", "(26)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I don't think that the girls and any boys have blue eyes"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "and"), ("predicate", "distributive"), ("number", "plural")] }

def ex29 : Datum :=
  { id := "buccolacrnic2021_ex29"
    source := ⟨"buccola-crnic-2021", "(29)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I don't think that the girls and any boys have ever written a paper together"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("coordination", "and"), ("predicate", "collective"), ("number", "plural")] }

def ex32a : Datum :=
  { id := "buccolacrnic2021_ex32a"
    source := ⟨"buccola-crnic-2021", "(32a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I don't have one colleague who has read any paper of mine"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("numeral", "one"), ("predicate", "distributive")] }

def ex32b : Datum :=
  { id := "buccolacrnic2021_ex32b"
    source := ⟨"buccola-crnic-2021", "(32b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I don't have four colleagues who have read any paper of mine"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("numeral", "four"), ("predicate", "distributive")] }

def ex32c : Datum :=
  { id := "buccolacrnic2021_ex32c"
    source := ⟨"buccola-crnic-2021", "(32c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I don't have four colleagues who have written any paper together"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("numeral", "four"), ("predicate", "collective")] }

def ex37a : Datum :=
  { id := "buccolacrnic2021_ex37a"
    source := ⟨"buccola-crnic-2021", "(37a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Not all students did any homework"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("quantifier", "all")] }

def ex37b : Datum :=
  { id := "buccolacrnic2021_ex37b"
    source := ⟨"buccola-crnic-2021", "(37b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary doesn't always read any books"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("quantifier", "always")] }

def all : List Datum := [ex2a, ex2b, ex4a, ex4b, ex7a, ex7b, ex8a, ex8b, ex10a, ex10b, ex10c, ex26, ex29, ex32a, ex32b, ex32c, ex37a, ex37b]

/-- The coordinator that joins the noun phrase of *any* with another noun phrase. -/
inductive Coordination where
  /-- and: conjunction -/
  | and
  /-- or: disjunction -/
  | or
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `coordination`. -/
def coordination (e : Datum) : Option Coordination :=
  e.parse? "coordination" [("and", .and), ("or", .or)]

/-- The number of the coordinated noun phrases. -/
inductive Number where
  /-- singular: singular count noun phrases -/
  | singular
  /-- mass: mass noun phrases -/
  | mass
  /-- plural: plural noun phrases -/
  | plural
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `number`. -/
def number (e : Datum) : Option Number :=
  e.parse? "number" [("singular", .singular), ("mass", .mass), ("plural", .plural)]

/-- The class of the predicate that applies to the coordination or to the numeral phrase. -/
inductive Predicate where
  /-- distributive: a predicate that holds of a plurality only if it holds of its parts -/
  | distributive
  /-- collective: a predicate that can hold of a plurality without holding of its parts -/
  | collective
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `predicate`. -/
def predicate (e : Datum) : Option Predicate :=
  e.parse? "predicate" [("distributive", .distributive), ("collective", .collective)]

/-- The numeral above *any*. -/
inductive Numeral where
  /-- one: *one* -/
  | one
  /-- four: *four* -/
  | four
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `numeral`. -/
def numeral (e : Datum) : Option Numeral :=
  e.parse? "numeral" [("one", .one), ("four", .four)]

/-- The universal quantifier above *any*. -/
inductive Quantifier where
  /-- all: *all* -/
  | all
  /-- always: *always* -/
  | always
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `quantifier`. -/
def quantifier (e : Datum) : Option Quantifier :=
  e.parse? "quantifier" [("all", .all), ("always", .always)]

/-- The examples of the file. -/
inductive Example where
  | ex2a
  | ex2b
  | ex4a
  | ex4b
  | ex7a
  | ex7b
  | ex8a
  | ex8b
  | ex10a
  | ex10b
  | ex10c
  | ex26
  | ex29
  | ex32a
  | ex32b
  | ex32c
  | ex37a
  | ex37b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex2a, .ex2b, .ex4a, .ex4b, .ex7a, .ex7b, .ex8a, .ex8b, .ex10a, .ex10b, .ex10c, .ex26, .ex29,
    .ex32a, .ex32b, .ex32c, .ex37a, .ex37b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex2a => _root_.BuccolaCrnic2021.Examples.ex2a
  | .ex2b => _root_.BuccolaCrnic2021.Examples.ex2b
  | .ex4a => _root_.BuccolaCrnic2021.Examples.ex4a
  | .ex4b => _root_.BuccolaCrnic2021.Examples.ex4b
  | .ex7a => _root_.BuccolaCrnic2021.Examples.ex7a
  | .ex7b => _root_.BuccolaCrnic2021.Examples.ex7b
  | .ex8a => _root_.BuccolaCrnic2021.Examples.ex8a
  | .ex8b => _root_.BuccolaCrnic2021.Examples.ex8b
  | .ex10a => _root_.BuccolaCrnic2021.Examples.ex10a
  | .ex10b => _root_.BuccolaCrnic2021.Examples.ex10b
  | .ex10c => _root_.BuccolaCrnic2021.Examples.ex10c
  | .ex26 => _root_.BuccolaCrnic2021.Examples.ex26
  | .ex29 => _root_.BuccolaCrnic2021.Examples.ex29
  | .ex32a => _root_.BuccolaCrnic2021.Examples.ex32a
  | .ex32b => _root_.BuccolaCrnic2021.Examples.ex32b
  | .ex32c => _root_.BuccolaCrnic2021.Examples.ex32c
  | .ex37a => _root_.BuccolaCrnic2021.Examples.ex37a
  | .ex37b => _root_.BuccolaCrnic2021.Examples.ex37b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.BuccolaCrnic2021.Examples.all := rfl

/-- The value the example records under `coordination`. -/
def Example.coordination : Example → Option Coordination
  | .ex2a => some .and
  | .ex2b => some .and
  | .ex4a => some .or
  | .ex4b => some .or
  | .ex7a => some .and
  | .ex7b => some .and
  | .ex8a => some .and
  | .ex8b => some .and
  | .ex10a => some .and
  | .ex10b => some .and
  | .ex10c => some .and
  | .ex26 => some .and
  | .ex29 => some .and
  | .ex32a => none
  | .ex32b => none
  | .ex32c => none
  | .ex37a => none
  | .ex37b => none

theorem Example.coordination_datum :
    ∀ x : Example, _root_.BuccolaCrnic2021.Examples.coordination x.datum = x.coordination := by
  decide +kernel

/-- The value the example records under `number`. -/
def Example.number : Example → Option Number
  | .ex2a => some .singular
  | .ex2b => some .mass
  | .ex4a => some .singular
  | .ex4b => some .mass
  | .ex7a => some .singular
  | .ex7b => some .singular
  | .ex8a => some .mass
  | .ex8b => some .mass
  | .ex10a => some .singular
  | .ex10b => some .singular
  | .ex10c => some .singular
  | .ex26 => some .plural
  | .ex29 => some .plural
  | .ex32a => none
  | .ex32b => none
  | .ex32c => none
  | .ex37a => none
  | .ex37b => none

theorem Example.number_datum :
    ∀ x : Example, _root_.BuccolaCrnic2021.Examples.number x.datum = x.number := by
  decide +kernel

/-- The value the example records under `predicate`. -/
def Example.predicate : Example → Option Predicate
  | .ex2a => some .distributive
  | .ex2b => some .distributive
  | .ex4a => some .distributive
  | .ex4b => some .distributive
  | .ex7a => some .distributive
  | .ex7b => some .collective
  | .ex8a => some .distributive
  | .ex8b => some .collective
  | .ex10a => some .collective
  | .ex10b => some .collective
  | .ex10c => some .collective
  | .ex26 => some .distributive
  | .ex29 => some .collective
  | .ex32a => some .distributive
  | .ex32b => some .distributive
  | .ex32c => some .collective
  | .ex37a => none
  | .ex37b => none

theorem Example.predicate_datum :
    ∀ x : Example, _root_.BuccolaCrnic2021.Examples.predicate x.datum = x.predicate := by
  decide +kernel

/-- The value the example records under `numeral`. -/
def Example.numeral : Example → Option Numeral
  | .ex2a => none
  | .ex2b => none
  | .ex4a => none
  | .ex4b => none
  | .ex7a => none
  | .ex7b => none
  | .ex8a => none
  | .ex8b => none
  | .ex10a => none
  | .ex10b => none
  | .ex10c => none
  | .ex26 => none
  | .ex29 => none
  | .ex32a => some .one
  | .ex32b => some .four
  | .ex32c => some .four
  | .ex37a => none
  | .ex37b => none

theorem Example.numeral_datum :
    ∀ x : Example, _root_.BuccolaCrnic2021.Examples.numeral x.datum = x.numeral := by
  decide +kernel

/-- The value the example records under `quantifier`. -/
def Example.quantifier : Example → Option Quantifier
  | .ex2a => none
  | .ex2b => none
  | .ex4a => none
  | .ex4b => none
  | .ex7a => none
  | .ex7b => none
  | .ex8a => none
  | .ex8b => none
  | .ex10a => none
  | .ex10b => none
  | .ex10c => none
  | .ex26 => none
  | .ex29 => none
  | .ex32a => none
  | .ex32b => none
  | .ex32c => none
  | .ex37a => some .all
  | .ex37b => some .always

theorem Example.quantifier_datum :
    ∀ x : Example, _root_.BuccolaCrnic2021.Examples.quantifier x.datum = x.quantifier := by
  decide +kernel

def inf23 : InferenceJudgment :=
  { id := "buccolacrnic2021_inf23"
    source := ⟨"buccola-crnic-2021", "(23)"⟩
    language := "stan1293"
    premises := ["It's not the case that the girls or the boys have blue eyes."]
    hypothesis := "It's not the case that the girls and the boys have blue eyes."
    label := .entailment }

def inf24 : InferenceJudgment :=
  { id := "buccolacrnic2021_inf24"
    source := ⟨"buccola-crnic-2021", "(24)"⟩
    language := "stan1293"
    premises := ["It's not the case that the girls or the boys wrote a paper together."]
    hypothesis := "It's not the case that the girls and the boys wrote a paper together."
    label := .nonEntailment }

def inf27 : InferenceJudgment :=
  { id := "buccolacrnic2021_inf27"
    source := ⟨"buccola-crnic-2021", "(27)"⟩
    language := "stan1293"
    premises := ["I don't think that the girls and some boys have blue eyes."]
    hypothesis := "I don't think that the girls and some tall boys have blue eyes."
    label := .entailment }

def inf28 : InferenceJudgment :=
  { id := "buccolacrnic2021_inf28"
    source := ⟨"buccola-crnic-2021", "(28)"⟩
    language := "stan1293"
    premises := ["I don't think that the girls or some boys have blue eyes."]
    hypothesis := "I don't think that the girls and some boys have blue eyes."
    label := .entailment }

def inf30 : InferenceJudgment :=
  { id := "buccolacrnic2021_inf30"
    source := ⟨"buccola-crnic-2021", "(30)"⟩
    language := "stan1293"
    premises := ["I don't think that the girls and some boys have written a paper together."]
    hypothesis := "I don't think that the girls and some tall boys have written a paper together."
    label := .entailment }

def inf31 : InferenceJudgment :=
  { id := "buccolacrnic2021_inf31"
    source := ⟨"buccola-crnic-2021", "(31)"⟩
    language := "stan1293"
    premises := ["I don't think that the girls or some boys have written a paper together."]
    hypothesis := "I don't think that the girls and some boys have written a paper together."
    label := .nonEntailment }

def inf33 : InferenceJudgment :=
  { id := "buccolacrnic2021_inf33"
    source := ⟨"buccola-crnic-2021", "(33)"⟩
    language := "stan1293"
    premises := ["I don't have four colleagues who have read a paper of mine."]
    hypothesis := "I don't have four colleagues who have read a long paper of mine."
    label := .entailment }

def inf34 : InferenceJudgment :=
  { id := "buccolacrnic2021_inf34"
    source := ⟨"buccola-crnic-2021", "(34)"⟩
    language := "stan1293"
    premises := ["I don't have three colleagues who have read a paper of mine."]
    hypothesis := "I don't have four colleagues who have read a paper of mine."
    label := .entailment }

def inf35 : InferenceJudgment :=
  { id := "buccolacrnic2021_inf35"
    source := ⟨"buccola-crnic-2021", "(35)"⟩
    language := "stan1293"
    premises := ["I don't have four colleagues who have written a paper together."]
    hypothesis := "I don't have four colleagues who have written a long paper together."
    label := .entailment }

def inf36 : InferenceJudgment :=
  { id := "buccolacrnic2021_inf36"
    source := ⟨"buccola-crnic-2021", "(36)"⟩
    language := "stan1293"
    premises := ["I don't have three colleagues who have written a paper together."]
    hypothesis := "I don't have four colleagues who have written a paper together."
    label := .nonEntailment }

def inf38met : InferenceJudgment :=
  { id := "buccolacrnic2021_inf38met"
    source := ⟨"buccola-crnic-2021", "(38)"⟩
    language := "stan1293"
    premises := ["No students met."]
    hypothesis := "Not all students met."
    label := .entailment }

def inf38collaborated : InferenceJudgment :=
  { id := "buccolacrnic2021_inf38collaborated"
    source := ⟨"buccola-crnic-2021", "(38)"⟩
    language := "stan1293"
    premises := ["No students collaborated."]
    hypothesis := "Not all students collaborated."
    label := .entailment }

/-- The inference judgments of the paper. -/
def inferences : List InferenceJudgment := [inf23, inf24, inf27, inf28, inf30, inf31, inf33, inf34, inf35, inf36, inf38met, inf38collaborated]

/-- The inference judgments of the paper, by name. -/
inductive Inference where
  | inf23
  | inf24
  | inf27
  | inf28
  | inf30
  | inf31
  | inf33
  | inf34
  | inf35
  | inf36
  | inf38met
  | inf38collaborated
  deriving DecidableEq, Repr, Fintype

/-- Every inference judgment of the file, in its order. -/
def Inference.all : List Inference :=
  [.inf23, .inf24, .inf27, .inf28, .inf30, .inf31, .inf33, .inf34, .inf35, .inf36, .inf38met, .inf38collaborated]

/-- The row of an inference judgment. -/
def Inference.row : Inference → InferenceJudgment
  | .inf23 => _root_.BuccolaCrnic2021.Examples.inf23
  | .inf24 => _root_.BuccolaCrnic2021.Examples.inf24
  | .inf27 => _root_.BuccolaCrnic2021.Examples.inf27
  | .inf28 => _root_.BuccolaCrnic2021.Examples.inf28
  | .inf30 => _root_.BuccolaCrnic2021.Examples.inf30
  | .inf31 => _root_.BuccolaCrnic2021.Examples.inf31
  | .inf33 => _root_.BuccolaCrnic2021.Examples.inf33
  | .inf34 => _root_.BuccolaCrnic2021.Examples.inf34
  | .inf35 => _root_.BuccolaCrnic2021.Examples.inf35
  | .inf36 => _root_.BuccolaCrnic2021.Examples.inf36
  | .inf38met => _root_.BuccolaCrnic2021.Examples.inf38met
  | .inf38collaborated => _root_.BuccolaCrnic2021.Examples.inf38collaborated

theorem Inference.map_row_all :
    Inference.all.map Inference.row = _root_.BuccolaCrnic2021.Examples.inferences := rfl

end BuccolaCrnic2021.Examples
