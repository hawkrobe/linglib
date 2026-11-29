module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Chierchia2004` — typed example data

Auto-generated from `Linglib/Data/Examples/Chierchia2004.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Chierchia2004.Examples`.
-/

@[expose] public section

namespace Chierchia2004.Examples

def ex128a : Datum :=
  { id := "chierchia2004_ex128a"
    source := ⟨"chierchia-2004", "(128a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I doubt that John ate the cake and drank any coffee"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("connective", "and"), ("position", "second")] }

def ex130a : Datum :=
  { id := "chierchia2004_ex130a"
    source := ⟨"chierchia-2004", "(130a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I doubt that John ate the cake or drank any coffee"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("connective", "or"), ("position", "second")] }

def ex130b : Datum :=
  { id := "chierchia2004_ex130b"
    source := ⟨"chierchia-2004", "(130b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "I doubt that John ate any cake or drank some coffee"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("connective", "or"), ("position", "first")] }

def all : List Datum := [ex128a, ex130a, ex130b]

/-- The connective under *doubt* that joins the clause of *any* with another clause. -/
inductive Connective where
  /-- and: conjunction -/
  | and
  /-- or: disjunction -/
  | or
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `connective`. -/
def connective (e : Datum) : Option Connective :=
  e.parse? "connective" [("and", .and), ("or", .or)]

/-- The clause of the coordination that holds *any*. -/
inductive Position where
  /-- first: the first clause -/
  | first
  /-- second: the second clause -/
  | second
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `position`. -/
def position (e : Datum) : Option Position :=
  e.parse? "position" [("first", .first), ("second", .second)]

/-- The examples of the file. -/
inductive Example where
  | ex128a
  | ex130a
  | ex130b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex128a, .ex130a, .ex130b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex128a => _root_.Chierchia2004.Examples.ex128a
  | .ex130a => _root_.Chierchia2004.Examples.ex130a
  | .ex130b => _root_.Chierchia2004.Examples.ex130b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Chierchia2004.Examples.all := rfl

/-- The value the example records under `connective`. -/
def Example.connective : Example → Option Connective
  | .ex128a => some .and
  | .ex130a => some .or
  | .ex130b => some .or

theorem Example.connective_datum :
    ∀ x : Example, _root_.Chierchia2004.Examples.connective x.datum = x.connective := by
  decide +kernel

/-- The value the example records under `position`. -/
def Example.position : Example → Option Position
  | .ex128a => some .second
  | .ex130a => some .second
  | .ex130b => some .first

theorem Example.position_datum :
    ∀ x : Example, _root_.Chierchia2004.Examples.position x.datum = x.position := by
  decide +kernel

end Chierchia2004.Examples
