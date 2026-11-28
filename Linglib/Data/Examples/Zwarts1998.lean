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
    paperFeatures := [("expression", "atMost"), ("item", "hoeven")] }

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
    paperFeatures := [("expression", "noOne"), ("item", "hoeven")] }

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
    paperFeatures := [("expression", "few"), ("item", "kunnenVelen")] }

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
    paperFeatures := [("expression", "noneOf"), ("item", "kunnenVelen")] }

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
    paperFeatures := [("expression", "atMost"), ("item", "ookMaarIets")] }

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
    paperFeatures := [("expression", "noOne"), ("item", "ookMaarIets")] }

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
    paperFeatures := [("expression", "few"), ("item", "bijster")] }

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
    paperFeatures := [("expression", "noneOf"), ("item", "bijster")] }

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
    paperFeatures := [("expression", "atMost"), ("item", "brauchen")] }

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
    paperFeatures := [("expression", "noOne"), ("item", "brauchen")] }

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
    paperFeatures := [("expression", "few"), ("item", "ausstehenKoennen")] }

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
    paperFeatures := [("expression", "noneOf"), ("item", "ausstehenKoennen")] }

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
    paperFeatures := [("expression", "atMost"), ("item", "auchNurIrgendetwas")] }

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
    paperFeatures := [("expression", "noOne"), ("item", "auchNurIrgendetwas")] }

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
    paperFeatures := [("expression", "few"), ("item", "sonderlich")] }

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
    paperFeatures := [("expression", "noneOf"), ("item", "sonderlich")] }

def ex_21a : Datum :=
  { id := "zwarts1998_21a"
    source := ⟨"zwarts-1998", "(21a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Few people were one bit happy about these facts."
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("expression", "few"), ("item", "oneBit")] }

def ex_21b : Datum :=
  { id := "zwarts1998_21b"
    source := ⟨"zwarts-1998", "(21b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "No linguist was one bit happy about these facts."
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("expression", "no"), ("item", "oneBit")] }

def ex_21c : Datum :=
  { id := "zwarts1998_21c"
    source := ⟨"zwarts-1998", "(21c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "The men weren't one bit happy about these facts."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("expression", "not"), ("item", "oneBit")] }

def ex_22a : Datum :=
  { id := "zwarts1998_22a"
    source := ⟨"zwarts-1998", "(22a)"⟩
    reportedIn := none
    language := "dutc1256"
    primaryText := "Weinig van zijn oordelen waren mals."
    glossedTokens := [("Weinig", "few"), ("van", "of"), ("zijn", "his"), ("oordelen", "opinions"), ("waren", "were"), ("mals", "tender")]
    glossedWords := [⟨['W', 'e', 'i', 'n', 'i', 'g'], ['f', 'e', 'w'], [⟨['W', 'e', 'i', 'n', 'i', 'g'], ['f', 'e', 'w'], none⟩]⟩, ⟨['v', 'a', 'n'], ['o', 'f'], [⟨['v', 'a', 'n'], ['o', 'f'], none⟩]⟩, ⟨['z', 'i', 'j', 'n'], ['h', 'i', 's'], [⟨['z', 'i', 'j', 'n'], ['h', 'i', 's'], none⟩]⟩, ⟨['o', 'o', 'r', 'd', 'e', 'l', 'e', 'n'], ['o', 'p', 'i', 'n', 'i', 'o', 'n', 's'], [⟨['o', 'o', 'r', 'd', 'e', 'l', 'e', 'n'], ['o', 'p', 'i', 'n', 'i', 'o', 'n', 's'], none⟩]⟩, ⟨['w', 'a', 'r', 'e', 'n'], ['w', 'e', 'r', 'e'], [⟨['w', 'a', 'r', 'e', 'n'], ['w', 'e', 'r', 'e'], none⟩]⟩, ⟨['m', 'a', 'l', 's'], ['t', 'e', 'n', 'd', 'e', 'r'], [⟨['m', 'a', 'l', 's'], ['t', 'e', 'n', 'd', 'e', 'r'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("expression", "few"), ("item", "mals")] }

def ex_22b : Datum :=
  { id := "zwarts1998_22b"
    source := ⟨"zwarts-1998", "(22b)"⟩
    reportedIn := none
    language := "dutc1256"
    primaryText := "Niet één van zijn oordelen was mals."
    glossedTokens := [("Niet", "not"), ("één", "one"), ("van", "of"), ("zijn", "his"), ("oordelen", "opinions"), ("was", "was"), ("mals", "tender")]
    glossedWords := [⟨['N', 'i', 'e', 't'], ['n', 'o', 't'], [⟨['N', 'i', 'e', 't'], ['n', 'o', 't'], none⟩]⟩, ⟨['é', 'é', 'n'], ['o', 'n', 'e'], [⟨['é', 'é', 'n'], ['o', 'n', 'e'], none⟩]⟩, ⟨['v', 'a', 'n'], ['o', 'f'], [⟨['v', 'a', 'n'], ['o', 'f'], none⟩]⟩, ⟨['z', 'i', 'j', 'n'], ['h', 'i', 's'], [⟨['z', 'i', 'j', 'n'], ['h', 'i', 's'], none⟩]⟩, ⟨['o', 'o', 'r', 'd', 'e', 'l', 'e', 'n'], ['o', 'p', 'i', 'n', 'i', 'o', 'n', 's'], [⟨['o', 'o', 'r', 'd', 'e', 'l', 'e', 'n'], ['o', 'p', 'i', 'n', 'i', 'o', 'n', 's'], none⟩]⟩, ⟨['w', 'a', 's'], ['w', 'a', 's'], [⟨['w', 'a', 's'], ['w', 'a', 's'], none⟩]⟩, ⟨['m', 'a', 'l', 's'], ['t', 'e', 'n', 'd', 'e', 'r'], [⟨['m', 'a', 'l', 's'], ['t', 'e', 'n', 'd', 'e', 'r'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("expression", "notOne"), ("item", "mals")] }

def ex_22c : Datum :=
  { id := "zwarts1998_22c"
    source := ⟨"zwarts-1998", "(22c)"⟩
    reportedIn := none
    language := "dutc1256"
    primaryText := "Zijn oordelen waren vaak niet mals."
    glossedTokens := [("Zijn", "his"), ("oordelen", "opinions"), ("waren", "were"), ("vaak", "often"), ("niet", "not"), ("mals", "tender")]
    glossedWords := [⟨['Z', 'i', 'j', 'n'], ['h', 'i', 's'], [⟨['Z', 'i', 'j', 'n'], ['h', 'i', 's'], none⟩]⟩, ⟨['o', 'o', 'r', 'd', 'e', 'l', 'e', 'n'], ['o', 'p', 'i', 'n', 'i', 'o', 'n', 's'], [⟨['o', 'o', 'r', 'd', 'e', 'l', 'e', 'n'], ['o', 'p', 'i', 'n', 'i', 'o', 'n', 's'], none⟩]⟩, ⟨['w', 'a', 'r', 'e', 'n'], ['w', 'e', 'r', 'e'], [⟨['w', 'a', 'r', 'e', 'n'], ['w', 'e', 'r', 'e'], none⟩]⟩, ⟨['v', 'a', 'a', 'k'], ['o', 'f', 't', 'e', 'n'], [⟨['v', 'a', 'a', 'k'], ['o', 'f', 't', 'e', 'n'], none⟩]⟩, ⟨['n', 'i', 'e', 't'], ['n', 'o', 't'], [⟨['n', 'i', 'e', 't'], ['n', 'o', 't'], none⟩]⟩, ⟨['m', 'a', 'l', 's'], ['t', 'e', 'n', 'd', 'e', 'r'], [⟨['m', 'a', 'l', 's'], ['t', 'e', 'n', 'd', 'e', 'r'], none⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("expression", "not"), ("item", "mals")] }

def all : List Datum := [ex_1a, ex_1b, ex_1c, ex_1d, ex_2a, ex_2b, ex_2c, ex_2d, ex_3a, ex_3b, ex_3c, ex_3d, ex_4a, ex_4b, ex_4c, ex_4d, ex_21a, ex_21b, ex_21c, ex_22a, ex_22b, ex_22c]

/-- The negative expression over the item. -/
inductive Expression where
  /-- atMost: *hoogstens n*, *höchstens n* 'at most n' -/
  | atMost
  /-- noOne: *niemand*, *keiner* 'no one' -/
  | noOne
  /-- few: *weinig*, *nur wenige* 'few' -/
  | few
  /-- noneOf: *geen van*, *keine der* 'none of' -/
  | noneOf
  /-- no: *no* N -/
  | no
  /-- notOne: *niet één van* 'not one of' -/
  | notOne
  /-- not: the negative adverb *not*, *niet* -/
  | not
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `expression`. -/
def expression (e : Datum) : Option Expression :=
  e.parse? "expression" [("atMost", .atMost), ("noOne", .noOne), ("few", .few), ("noneOf", .noneOf), ("no", .no),
    ("notOne", .notOne), ("not", .not)]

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
  /-- oneBit: English *one bit* -/
  | oneBit
  /-- mals: Dutch *mals* 'tender' -/
  | mals
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `item`. -/
def item (e : Datum) : Option Item :=
  e.parse? "item" [("hoeven", .hoeven), ("kunnenVelen", .kunnenVelen), ("ookMaarIets", .ookMaarIets),
    ("bijster", .bijster), ("brauchen", .brauchen), ("ausstehenKoennen", .ausstehenKoennen),
    ("auchNurIrgendetwas", .auchNurIrgendetwas), ("sonderlich", .sonderlich),
    ("oneBit", .oneBit), ("mals", .mals)]

end Zwarts1998.Examples
