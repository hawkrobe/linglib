module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `MartinezParicioKager2015` — typed example data

Auto-generated from `Linglib/Data/Examples/MartinezParicioKager2015.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace MartinezParicioKager2015.Examples`.
-/

@[expose] public section

namespace MartinezParicioKager2015.Examples

def ex_1a_3n : Datum :=
  { id := "martinezpariciokager2015_1a_3n"
    source := ⟨"martinez-paricio-kager-2015", "(1a)"⟩
    reportedIn := none
    method := some .description
    language := "cayu1262"
    primaryText := "ˌpo.po.he.ˈce.βa.ka"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("syllables", "6"), ("stress", "1"), ("stress", "4")] }

def ex_1a_3n1 : Datum :=
  { id := "martinezpariciokager2015_1a_3n1"
    source := ⟨"martinez-paricio-kager-2015", "(1a)"⟩
    reportedIn := none
    method := some .description
    language := "cayu1262"
    primaryText := "ma.ˌra.ha.ha.ˈe.i.ki"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("syllables", "7"), ("stress", "2"), ("stress", "5")] }

def ex_1a_3n2 : Datum :=
  { id := "martinezpariciokager2015_1a_3n2"
    source := ⟨"martinez-paricio-kager-2015", "(1a)"⟩
    reportedIn := none
    method := some .description
    language := "cayu1262"
    primaryText := "i.ki.ˌta.pa.re.ˈre.pe.ha"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("syllables", "8"), ("stress", "3"), ("stress", "6")] }

def ex_1b_3n : Datum :=
  { id := "martinezpariciokager2015_1b_3n"
    source := ⟨"martinez-paricio-kager-2015", "(1b)"⟩
    reportedIn := none
    method := some .description
    language := "chug1254"
    primaryText := "a.ˈku.tar.tu.ˈnir.tuq"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("syllables", "6"), ("stress", "2"), ("stress", "5")] }

def ex_1b_3n1 : Datum :=
  { id := "martinezpariciokager2015_1b_3n1"
    source := ⟨"martinez-paricio-kager-2015", "(1b)"⟩
    reportedIn := none
    method := some .description
    language := "chug1254"
    primaryText := "ma.ˈŋar.su.qu.ˈta.qu.ˈni"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("syllables", "7"), ("stress", "2"), ("stress", "5"), ("stress", "7")] }

def ex_1b_3n2 : Datum :=
  { id := "martinezpariciokager2015_1b_3n2"
    source := ⟨"martinez-paricio-kager-2015", "(1b)"⟩
    reportedIn := none
    method := some .description
    language := "chug1254"
    primaryText := "ta.ˈqa.ma.lu.ˈni"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("syllables", "5"), ("stress", "2"), ("stress", "5")] }

def all : List Datum := [ex_1a_3n, ex_1a_3n1, ex_1a_3n2, ex_1b_3n, ex_1b_3n1, ex_1b_3n2]

/-- The number of syllables of the word. -/
inductive Length where
  /-- 5: 5 syllables -/
  | five
  /-- 6: 6 syllables -/
  | six
  /-- 7: 7 syllables -/
  | seven
  /-- 8: 8 syllables -/
  | eight
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `syllables`. -/
def syllables (e : Datum) : Option Length :=
  e.parse? "syllables" [("5", .five), ("6", .six), ("7", .seven), ("8", .eight)]

/-- The stressed syllables of the word, primary or secondary, counted from its left edge. -/
inductive Position where
  /-- 1: the first syllable -/
  | first
  /-- 2: the second syllable -/
  | second
  /-- 3: the third syllable -/
  | third
  /-- 4: the fourth syllable -/
  | fourth
  /-- 5: the fifth syllable -/
  | fifth
  /-- 6: the sixth syllable -/
  | sixth
  /-- 7: the seventh syllable -/
  | seventh
  deriving DecidableEq, Repr, Fintype

/-- The values a row records under `stress`. -/
def stress (e : Datum) : List Position :=
  (e.features "stress").filterMap (List.lookup · [("1", .first), ("2", .second), ("3", .third), ("4", .fourth), ("5", .fifth), ("6", .sixth),
    ("7", .seventh)])

/-- The words of the paper's first example, three of each language by the number of syllables modulo three. -/
inductive Example where
  | ex_1a_3n
  | ex_1a_3n1
  | ex_1a_3n2
  | ex_1b_3n
  | ex_1b_3n1
  | ex_1b_3n2
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_1a_3n, .ex_1a_3n1, .ex_1a_3n2, .ex_1b_3n, .ex_1b_3n1, .ex_1b_3n2]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_1a_3n => _root_.MartinezParicioKager2015.Examples.ex_1a_3n
  | .ex_1a_3n1 => _root_.MartinezParicioKager2015.Examples.ex_1a_3n1
  | .ex_1a_3n2 => _root_.MartinezParicioKager2015.Examples.ex_1a_3n2
  | .ex_1b_3n => _root_.MartinezParicioKager2015.Examples.ex_1b_3n
  | .ex_1b_3n1 => _root_.MartinezParicioKager2015.Examples.ex_1b_3n1
  | .ex_1b_3n2 => _root_.MartinezParicioKager2015.Examples.ex_1b_3n2

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.MartinezParicioKager2015.Examples.all := rfl

/-- The value the example records under `syllables`. -/
def Example.syllables : Example → Option Length
  | .ex_1a_3n => some .six
  | .ex_1a_3n1 => some .seven
  | .ex_1a_3n2 => some .eight
  | .ex_1b_3n => some .six
  | .ex_1b_3n1 => some .seven
  | .ex_1b_3n2 => some .five

theorem Example.syllables_datum :
    ∀ x : Example, _root_.MartinezParicioKager2015.Examples.syllables x.datum = x.syllables := by
  decide +kernel

/-- The values the example records under `stress`. -/
def Example.stress : Example → List Position
  | .ex_1a_3n => [.first, .fourth]
  | .ex_1a_3n1 => [.second, .fifth]
  | .ex_1a_3n2 => [.third, .sixth]
  | .ex_1b_3n => [.second, .fifth]
  | .ex_1b_3n1 => [.second, .fifth, .seventh]
  | .ex_1b_3n2 => [.second, .fifth]

theorem Example.stress_datum :
    ∀ x : Example, _root_.MartinezParicioKager2015.Examples.stress x.datum = x.stress := by
  decide +kernel

end MartinezParicioKager2015.Examples
