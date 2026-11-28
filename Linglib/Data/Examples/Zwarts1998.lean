module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Zwarts1998` — typed example data

Auto-generated from `Linglib/Data/Examples/Zwarts1998.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Zwarts1998.Examples`.
-/

@[expose] public section

namespace Zwarts1998.Examples

def ex_1a : Datum :=
  { id := "zwarts1998_1a"
    source := ⟨"zwarts-1998", "(1a)"⟩
    reportedIn := none
    language := "dutc1256"
    primaryText := "Hoogstens één kind zal zich hoeven te verantwoorden."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "atMost"), ("item", "hoeven")] }

def ex_1b : Datum :=
  { id := "zwarts1998_1b"
    source := ⟨"zwarts-1998", "(1b)"⟩
    reportedIn := none
    language := "dutc1256"
    primaryText := "Niemand zal zulk een beproeving hoeven te doorstaan."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "noOne"), ("item", "hoeven")] }

def ex_1c : Datum :=
  { id := "zwarts1998_1c"
    source := ⟨"zwarts-1998", "(1c)"⟩
    reportedIn := none
    language := "dutc1256"
    primaryText := "Weinig handelsreizigers blijken hem te kunnen velen."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "few"), ("item", "kunnenVelen")] }

def ex_1d : Datum :=
  { id := "zwarts1998_1d"
    source := ⟨"zwarts-1998", "(1d)"⟩
    reportedIn := none
    language := "dutc1256"
    primaryText := "Geen van de leerlingen schijnt haar te kunnen velen."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "noneOf"), ("item", "kunnenVelen")] }

def ex_2a : Datum :=
  { id := "zwarts1998_2a"
    source := ⟨"zwarts-1998", "(2a)"⟩
    reportedIn := none
    language := "dutc1256"
    primaryText := "Hoogstens zes kinderen hebben ook maar iets bemerkt."
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("subject", "atMost"), ("item", "ookMaarIets")] }

def ex_2b : Datum :=
  { id := "zwarts1998_2b"
    source := ⟨"zwarts-1998", "(2b)"⟩
    reportedIn := none
    language := "dutc1256"
    primaryText := "Niemand heeft van de regenbui ook maar iets bemerkt."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "noOne"), ("item", "ookMaarIets")] }

def ex_2c : Datum :=
  { id := "zwarts1998_2c"
    source := ⟨"zwarts-1998", "(2c)"⟩
    reportedIn := none
    language := "dutc1256"
    primaryText := "Weinig ouders hebben bijster veel brieven ontvangen."
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("subject", "few"), ("item", "bijster")] }

def ex_2d : Datum :=
  { id := "zwarts1998_2d"
    source := ⟨"zwarts-1998", "(2d)"⟩
    reportedIn := none
    language := "dutc1256"
    primaryText := "Geen van de kooplieden toonde zich bijster tevreden."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "noneOf"), ("item", "bijster")] }

def ex_3a : Datum :=
  { id := "zwarts1998_3a"
    source := ⟨"zwarts-1998", "(3a)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Höchstens eine Frau wird sich zu verantworten brauchen."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "atMost"), ("item", "brauchen")] }

def ex_3b : Datum :=
  { id := "zwarts1998_3b"
    source := ⟨"zwarts-1998", "(3b)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Keiner wird solch eine Prüfung durchzustehen brauchen."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "noOne"), ("item", "brauchen")] }

def ex_3c : Datum :=
  { id := "zwarts1998_3c"
    source := ⟨"zwarts-1998", "(3c)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Nur wenige Kaufleute scheinen dich ausstehen zu können."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "few"), ("item", "ausstehenKoennen")] }

def ex_3d : Datum :=
  { id := "zwarts1998_3d"
    source := ⟨"zwarts-1998", "(3d)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Keine der Abgeordneten scheint sie ausstehen zu können."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "noneOf"), ("item", "ausstehenKoennen")] }

def ex_4a : Datum :=
  { id := "zwarts1998_4a"
    source := ⟨"zwarts-1998", "(4a)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Höchstens zehn Kinder haben auch nur irgendetwas bemerkt."
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("subject", "atMost"), ("item", "auchNurIrgendetwas")] }

def ex_4b : Datum :=
  { id := "zwarts1998_4b"
    source := ⟨"zwarts-1998", "(4b)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Keiner von diesen Leuten hat auch nur irgendetwas bemerkt."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "noOne"), ("item", "auchNurIrgendetwas")] }

def ex_4c : Datum :=
  { id := "zwarts1998_4c"
    source := ⟨"zwarts-1998", "(4c)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Nur wenige Kaufleute sind sonderlich zufrieden gewesen."
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("subject", "few"), ("item", "sonderlich")] }

def ex_4d : Datum :=
  { id := "zwarts1998_4d"
    source := ⟨"zwarts-1998", "(4d)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Kein einziger Lehrer ist sonderlich freundlich gewesen."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("subject", "noneOf"), ("item", "sonderlich")] }

def all : List Datum := [ex_1a, ex_1b, ex_1c, ex_1d, ex_2a, ex_2b, ex_2c, ex_2d, ex_3a, ex_3b, ex_3c, ex_3d, ex_4a, ex_4b, ex_4c, ex_4d]

/-- The quantified subject over the item. -/
inductive Subject where
  /-- atMost: *hoogstens n*, *höchstens n* 'at most n' -/
  | atMost
  /-- noOne: *niemand*, *keiner* 'no one' -/
  | noOne
  /-- few: *weinig*, *nur wenige* 'few' -/
  | few
  /-- noneOf: *geen van*, *keine der* 'none of' -/
  | noneOf
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `subject`. -/
def subject (e : Datum) : Option Subject :=
  e.parse? "subject" [("atMost", .atMost), ("noOne", .noOne), ("few", .few), ("noneOf", .noneOf)]

/-- The polarity item of the example. -/
inductive Item where
  /-- hoeven: Dutch *hoeven* 'need' -/
  | hoeven
  /-- kunnenVelen: Dutch *kunnen velen* 'can abide' -/
  | kunnenVelen
  /-- ookMaarIets: Dutch *ook maar iets* 'anything at all' -/
  | ookMaarIets
  /-- bijster: Dutch *bijster* 'very' -/
  | bijster
  /-- brauchen: German *brauchen* 'need' -/
  | brauchen
  /-- ausstehenKoennen: German *ausstehen können* 'can stand' -/
  | ausstehenKoennen
  /-- auchNurIrgendetwas: German *auch nur irgendetwas* 'anything at all' -/
  | auchNurIrgendetwas
  /-- sonderlich: German *sonderlich* 'very' -/
  | sonderlich
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `item`. -/
def item (e : Datum) : Option Item :=
  e.parse? "item" [("hoeven", .hoeven), ("kunnenVelen", .kunnenVelen), ("ookMaarIets", .ookMaarIets),
    ("bijster", .bijster), ("brauchen", .brauchen), ("ausstehenKoennen", .ausstehenKoennen),
    ("auchNurIrgendetwas", .auchNurIrgendetwas), ("sonderlich", .sonderlich)]

end Zwarts1998.Examples
