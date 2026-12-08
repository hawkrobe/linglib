module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Chierchia1984` — typed example data

Auto-generated from `Linglib/Data/Examples/Chierchia1984.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Chierchia1984.Examples`.
-/

@[expose] public section

namespace Chierchia1984.Examples

def ex_10a : Datum :=
  { id := "chierchia1984_10a"
    source := ⟨"chierchia-1984", "(10a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "It was tried to leave."
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "try"), ("construction", "passive"), ("control", "obligatory")] }

def ex_10b : Datum :=
  { id := "chierchia1984_10b"
    source := ⟨"chierchia-1984", "(10b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "John considered stupid"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "consider"), ("construction", "omitted"), ("control", "obligatory")] }

def ex_10c : Datum :=
  { id := "chierchia1984_10c"
    source := ⟨"chierchia-1984", "(10c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Bill accuses of being a communist"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "accuse"), ("construction", "omitted"), ("control", "obligatory")] }

def ex_11a : Datum :=
  { id := "chierchia1984_11a"
    source := ⟨"chierchia-1984", "(11a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary was struck as pompous (by John)"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "strike"), ("construction", "passive"), ("control", "obligatory")] }

def ex_11b : Datum :=
  { id := "chierchia1984_11b"
    source := ⟨"chierchia-1984", "(11b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary was promised to come (by John)"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "promise"), ("construction", "passive"), ("control", "obligatory")] }

def ex_12 : Datum :=
  { id := "chierchia1984_12"
    source := ⟨"chierchia-1984", "(12)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary was promised that she would get the job"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "promise"), ("construction", "passive"), ("control", "none")] }

def ex_13a : Datum :=
  { id := "chierchia1984_13a"
    source := ⟨"chierchia-1984", "(13a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary promised Bill to come"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "promise"), ("construction", "full"), ("control", "obligatory")] }

def ex_13b : Datum :=
  { id := "chierchia1984_13b"
    source := ⟨"chierchia-1984", "(13b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary promised to come"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "promise"), ("construction", "omitted"), ("control", "obligatory")] }

def ex_14a : Datum :=
  { id := "chierchia1984_14a"
    source := ⟨"chierchia-1984", "(14a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary persuaded Bill to come"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "persuade"), ("construction", "full"), ("control", "obligatory")] }

def ex_14b : Datum :=
  { id := "chierchia1984_14b"
    source := ⟨"chierchia-1984", "(14b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary persuaded to come"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "persuade"), ("construction", "omitted"), ("control", "obligatory")] }

def ex_15a : Datum :=
  { id := "chierchia1984_15a"
    source := ⟨"bresnan-1982", ""⟩
    reportedIn := some ⟨"chierchia-1984", "(15a)"⟩
    language := "stan1293"
    primaryText := "John painted something"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "paint"), ("construction", "full"), ("control", "none")] }

def ex_15b : Datum :=
  { id := "chierchia1984_15b"
    source := ⟨"bresnan-1982", ""⟩
    reportedIn := some ⟨"chierchia-1984", "(15b)"⟩
    language := "stan1293"
    primaryText := "John painted"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "paint"), ("construction", "omitted"), ("control", "none")] }

def ex_15c : Datum :=
  { id := "chierchia1984_15c"
    source := ⟨"bresnan-1982", ""⟩
    reportedIn := some ⟨"chierchia-1984", "(15c)"⟩
    language := "stan1293"
    primaryText := "John painted it red"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "paint"), ("construction", "full"), ("control", "obligatory")] }

def ex_15d : Datum :=
  { id := "chierchia1984_15d"
    source := ⟨"bresnan-1982", ""⟩
    reportedIn := some ⟨"chierchia-1984", "(15d)"⟩
    language := "stan1293"
    primaryText := "John painted red"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "paint"), ("construction", "omitted"), ("control", "obligatory")] }

def ex_16a : Datum :=
  { id := "chierchia1984_16a"
    source := ⟨"chierchia-1984", "(16a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I taught them that the earth is round"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "teach"), ("construction", "full"), ("control", "none")] }

def ex_16b : Datum :=
  { id := "chierchia1984_16b"
    source := ⟨"chierchia-1984", "(16b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I taught that the earth is round"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "teach"), ("construction", "omitted"), ("control", "none")] }

def ex_16c : Datum :=
  { id := "chierchia1984_16c"
    source := ⟨"chierchia-1984", "(16c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I taught them to speak German"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "teach"), ("construction", "full"), ("control", "obligatory")] }

def ex_16d : Datum :=
  { id := "chierchia1984_16d"
    source := ⟨"chierchia-1984", "(16d)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I taught to speak German"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "teach"), ("construction", "omitted"), ("control", "obligatory")] }

def ex_22a : Datum :=
  { id := "chierchia1984_22a"
    source := ⟨"chierchia-1984", "(22a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "It was decided to leave"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "decide"), ("construction", "passive"), ("control", "semi-obligatory")] }

def ex_22b : Datum :=
  { id := "chierchia1984_22b"
    source := ⟨"chierchia-1984", "(22b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary signalled to cross the road"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "signal"), ("construction", "omitted"), ("control", "semi-obligatory")] }

def ex_22c : Datum :=
  { id := "chierchia1984_22c"
    source := ⟨"chierchia-1984", "(22c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "to have dinner late is tough"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "tough"), ("construction", "omitted"), ("control", "semi-obligatory")] }

def ex_22d : Datum :=
  { id := "chierchia1984_22d"
    source := ⟨"chierchia-1984", "(22d)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary recommended reading War and Peace"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("predicate", "recommend"), ("construction", "omitted"), ("control", "semi-obligatory")] }

def all : List Datum := [ex_10a, ex_10b, ex_10c, ex_11a, ex_11b, ex_12, ex_13a, ex_13b, ex_14a, ex_14b, ex_15a, ex_15b, ex_15c, ex_15d, ex_16a, ex_16b, ex_16c, ex_16d, ex_22a, ex_22b, ex_22c, ex_22d]

/-- What the example does to the arguments of its predicate. -/
inductive Construction where
  /-- full: every argument of the predicate expressed -/
  | full
  /-- passive: the passive, its subject unexpressed or in a by-phrase -/
  | passive
  /-- omitted: a nonsubject argument left unexpressed, for a transitive verb the source's detransitivization -/
  | omitted
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `construction`. -/
def construction (e : Datum) : Option Construction :=
  e.parse? "construction" [("full", .full), ("passive", .passive), ("omitted", .omitted)]

/-- The kind of control the source assigns to the construction. -/
inductive Control where
  /-- obligatory: obligatory control, whose controller must be present -/
  | obligatory
  /-- semi-obligatory: semi-obligatory control, whose controller may be absent -/
  | semiObligatory
  /-- none: no control: the complement is finite, or there is none -/
  | none
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `control`. -/
def control (e : Datum) : Option Control :=
  e.parse? "control" [("obligatory", .obligatory), ("semi-obligatory", .semiObligatory), ("none", .none)]

end Chierchia1984.Examples
