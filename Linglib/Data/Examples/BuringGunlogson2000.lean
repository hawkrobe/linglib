module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `BuringGunlogson2000` — typed example data

Auto-generated from `Linglib/Data/Examples/BuringGunlogson2000.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace BuringGunlogson2000.Examples`.
-/

@[expose] public section

namespace BuringGunlogson2000.Examples

def ex13a : Datum :=
  { id := "buringgunlogson2000_ex13a"
    source := ⟨"buring-gunlogson-2000", "(13a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Isn't Jane coming either?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("item", "either")] }

def ex13b : Datum :=
  { id := "buringgunlogson2000_ex13b"
    source := ⟨"buring-gunlogson-2000", "(13b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Isn't Jane coming too?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("item", "too")] }

def ex14a : Datum :=
  { id := "buringgunlogson2000_ex14a"
    source := ⟨"buring-gunlogson-2000", "(14a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Is there no vegetarian restaurant either?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("negation", "no"), ("item", "either")] }

def ex14a_too : Datum :=
  { id := "buringgunlogson2000_ex14a_too"
    source := ⟨"buring-gunlogson-2000", "(14a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Is there no vegetarian restaurant too?"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("negation", "no"), ("item", "too")] }

def ex14b : Datum :=
  { id := "buringgunlogson2000_ex14b"
    source := ⟨"buring-gunlogson-2000", "(14b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Isn't there some vegetarian restaurant too?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("negation", "notSome"), ("item", "too")] }

def ex14b_either : Datum :=
  { id := "buringgunlogson2000_ex14b_either"
    source := ⟨"buring-gunlogson-2000", "(14b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Isn't there some vegetarian restaurant either?"
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("negation", "notSome"), ("item", "either")] }

def ex15a : Datum :=
  { id := "buringgunlogson2000_ex15a"
    source := ⟨"buring-gunlogson-2000", "(15a)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Sie braucht eine Entschuldigung mitzubringen."
    glossedTokens := [("Sie", "she"), ("braucht", "needs"), ("eine", "an"), ("Entschuldigung", "excuse"), ("mitzubringen", "with-to-bring")]
    glossedWords := [⟨['S', 'i', 'e'], ['s', 'h', 'e'], [⟨['S', 'i', 'e'], ['s', 'h', 'e'], none⟩]⟩, ⟨['b', 'r', 'a', 'u', 'c', 'h', 't'], ['n', 'e', 'e', 'd', 's'], [⟨['b', 'r', 'a', 'u', 'c', 'h', 't'], ['n', 'e', 'e', 'd', 's'], none⟩]⟩, ⟨['e', 'i', 'n', 'e'], ['a', 'n'], [⟨['e', 'i', 'n', 'e'], ['a', 'n'], none⟩]⟩, ⟨['E', 'n', 't', 's', 'c', 'h', 'u', 'l', 'd', 'i', 'g', 'u', 'n', 'g'], ['e', 'x', 'c', 'u', 's', 'e'], [⟨['E', 'n', 't', 's', 'c', 'h', 'u', 'l', 'd', 'i', 'g', 'u', 'n', 'g'], ['e', 'x', 'c', 'u', 's', 'e'], none⟩]⟩, ⟨['m', 'i', 't', 'z', 'u', 'b', 'r', 'i', 'n', 'g', 'e', 'n'], ['w', 'i', 't', 'h', '-', 't', 'o', '-', 'b', 'r', 'i', 'n', 'g'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("item", "brauchen")] }

def ex15b : Datum :=
  { id := "buringgunlogson2000_ex15b"
    source := ⟨"buring-gunlogson-2000", "(15b)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Niemand braucht eine Entschuldigung mitzubringen."
    glossedTokens := [("Niemand", "nobody"), ("braucht", "needs"), ("eine", "an"), ("Entschuldigung", "excuse"), ("mitzubringen", "with-to-bring")]
    glossedWords := [⟨['N', 'i', 'e', 'm', 'a', 'n', 'd'], ['n', 'o', 'b', 'o', 'd', 'y'], [⟨['N', 'i', 'e', 'm', 'a', 'n', 'd'], ['n', 'o', 'b', 'o', 'd', 'y'], none⟩]⟩, ⟨['b', 'r', 'a', 'u', 'c', 'h', 't'], ['n', 'e', 'e', 'd', 's'], [⟨['b', 'r', 'a', 'u', 'c', 'h', 't'], ['n', 'e', 'e', 'd', 's'], none⟩]⟩, ⟨['e', 'i', 'n', 'e'], ['a', 'n'], [⟨['e', 'i', 'n', 'e'], ['a', 'n'], none⟩]⟩, ⟨['E', 'n', 't', 's', 'c', 'h', 'u', 'l', 'd', 'i', 'g', 'u', 'n', 'g'], ['e', 'x', 'c', 'u', 's', 'e'], [⟨['E', 'n', 't', 's', 'c', 'h', 'u', 'l', 'd', 'i', 'g', 'u', 'n', 'g'], ['e', 'x', 'c', 'u', 's', 'e'], none⟩]⟩, ⟨['m', 'i', 't', 'z', 'u', 'b', 'r', 'i', 'n', 'g', 'e', 'n'], ['w', 'i', 't', 'h', '-', 't', 'o', '-', 'b', 'r', 'i', 'n', 'g'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("item", "brauchen")] }

def ex15c : Datum :=
  { id := "buringgunlogson2000_ex15c"
    source := ⟨"buring-gunlogson-2000", "(15c)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Braucht sie eine Entschuldigung mitzubringen?"
    glossedTokens := [("Braucht", "needs"), ("sie", "she"), ("eine", "an"), ("Entschuldigung", "excuse"), ("mitzubringen", "with-to-bring")]
    glossedWords := [⟨['B', 'r', 'a', 'u', 'c', 'h', 't'], ['n', 'e', 'e', 'd', 's'], [⟨['B', 'r', 'a', 'u', 'c', 'h', 't'], ['n', 'e', 'e', 'd', 's'], none⟩]⟩, ⟨['s', 'i', 'e'], ['s', 'h', 'e'], [⟨['s', 'i', 'e'], ['s', 'h', 'e'], none⟩]⟩, ⟨['e', 'i', 'n', 'e'], ['a', 'n'], [⟨['e', 'i', 'n', 'e'], ['a', 'n'], none⟩]⟩, ⟨['E', 'n', 't', 's', 'c', 'h', 'u', 'l', 'd', 'i', 'g', 'u', 'n', 'g'], ['e', 'x', 'c', 'u', 's', 'e'], [⟨['E', 'n', 't', 's', 'c', 'h', 'u', 'l', 'd', 'i', 'g', 'u', 'n', 'g'], ['e', 'x', 'c', 'u', 's', 'e'], none⟩]⟩, ⟨['m', 'i', 't', 'z', 'u', 'b', 'r', 'i', 'n', 'g', 'e', 'n'], ['w', 'i', 't', 'h', '-', 't', 'o', '-', 'b', 'r', 'i', 'n', 'g'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("item", "brauchen")] }

def ex16 : Datum :=
  { id := "buringgunlogson2000_ex16"
    source := ⟨"buring-gunlogson-2000", "(16)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Brauchst Du keine Entschuldigung mitzubringen?"
    glossedTokens := [("Brauchst", "need"), ("Du", "you"), ("keine", "no"), ("Entschuldigung", "excuse"), ("mitzubringen", "with-to-bring")]
    glossedWords := [⟨['B', 'r', 'a', 'u', 'c', 'h', 's', 't'], ['n', 'e', 'e', 'd'], [⟨['B', 'r', 'a', 'u', 'c', 'h', 's', 't'], ['n', 'e', 'e', 'd'], none⟩]⟩, ⟨['D', 'u'], ['y', 'o', 'u'], [⟨['D', 'u'], ['y', 'o', 'u'], none⟩]⟩, ⟨['k', 'e', 'i', 'n', 'e'], ['n', 'o'], [⟨['k', 'e', 'i', 'n', 'e'], ['n', 'o'], none⟩]⟩, ⟨['E', 'n', 't', 's', 'c', 'h', 'u', 'l', 'd', 'i', 'g', 'u', 'n', 'g'], ['e', 'x', 'c', 'u', 's', 'e'], [⟨['E', 'n', 't', 's', 'c', 'h', 'u', 'l', 'd', 'i', 'g', 'u', 'n', 'g'], ['e', 'x', 'c', 'u', 's', 'e'], none⟩]⟩, ⟨['m', 'i', 't', 'z', 'u', 'b', 'r', 'i', 'n', 'g', 'e', 'n'], ['w', 'i', 't', 'h', '-', 't', 'o', '-', 'b', 'r', 'i', 'n', 'g'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("negation", "kein"), ("item", "brauchen")] }

def ex16_nichtEin : Datum :=
  { id := "buringgunlogson2000_ex16_nichtEin"
    source := ⟨"buring-gunlogson-2000", "(16)"⟩
    reportedIn := none
    language := "stan1295"
    primaryText := "Brauchst Du nicht eine Entschuldigung mitzubringen?"
    glossedTokens := [("Brauchst", "need"), ("Du", "you"), ("nicht", "not"), ("eine", "a"), ("Entschuldigung", "excuse"), ("mitzubringen", "with-to-bring")]
    glossedWords := [⟨['B', 'r', 'a', 'u', 'c', 'h', 's', 't'], ['n', 'e', 'e', 'd'], [⟨['B', 'r', 'a', 'u', 'c', 'h', 's', 't'], ['n', 'e', 'e', 'd'], none⟩]⟩, ⟨['D', 'u'], ['y', 'o', 'u'], [⟨['D', 'u'], ['y', 'o', 'u'], none⟩]⟩, ⟨['n', 'i', 'c', 'h', 't'], ['n', 'o', 't'], [⟨['n', 'i', 'c', 'h', 't'], ['n', 'o', 't'], none⟩]⟩, ⟨['e', 'i', 'n', 'e'], ['a'], [⟨['e', 'i', 'n', 'e'], ['a'], none⟩]⟩, ⟨['E', 'n', 't', 's', 'c', 'h', 'u', 'l', 'd', 'i', 'g', 'u', 'n', 'g'], ['e', 'x', 'c', 'u', 's', 'e'], [⟨['E', 'n', 't', 's', 'c', 'h', 'u', 'l', 'd', 'i', 'g', 'u', 'n', 'g'], ['e', 'x', 'c', 'u', 's', 'e'], none⟩]⟩, ⟨['m', 'i', 't', 'z', 'u', 'b', 'r', 'i', 'n', 'g', 'e', 'n'], ['w', 'i', 't', 'h', '-', 't', 'o', '-', 'b', 'r', 'i', 'n', 'g'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("negation", "nichtEin"), ("item", "brauchen")] }

def all : List Datum := [ex13a, ex13b, ex14a, ex14a_too, ex14b, ex14b_either, ex15a, ex15b, ex15c, ex16, ex16_nichtEin]

/-- The negative determiner of the question, where it has one. -/
inductive Negation where
  /-- no: English *no* -/
  | no
  /-- notSome: English *not some*, as *isn't there some* -/
  | notSome
  /-- kein: German *kein* -/
  | kein
  /-- nichtEin: German *nicht ein* -/
  | nichtEin
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `negation`. -/
def negation (e : Datum) : Option Negation :=
  e.parse? "negation" [("no", .no), ("notSome", .notSome), ("kein", .kein), ("nichtEin", .nichtEin)]

/-- The polarity item of the example. -/
inductive Item where
  /-- either: English *either* -/
  | either
  /-- too: English *too* -/
  | too
  /-- brauchen: German *brauchen* 'need' with an infinitive -/
  | brauchen
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `item`. -/
def item (e : Datum) : Option Item :=
  e.parse? "item" [("either", .either), ("too", .too), ("brauchen", .brauchen)]

/-- The examples of the paper. -/
inductive Example where
  | ex13a
  | ex13b
  | ex14a
  | ex14a_too
  | ex14b
  | ex14b_either
  | ex15a
  | ex15b
  | ex15c
  | ex16
  | ex16_nichtEin
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex13a, .ex13b, .ex14a, .ex14a_too, .ex14b, .ex14b_either, .ex15a, .ex15b, .ex15c, .ex16,
    .ex16_nichtEin]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex13a => _root_.BuringGunlogson2000.Examples.ex13a
  | .ex13b => _root_.BuringGunlogson2000.Examples.ex13b
  | .ex14a => _root_.BuringGunlogson2000.Examples.ex14a
  | .ex14a_too => _root_.BuringGunlogson2000.Examples.ex14a_too
  | .ex14b => _root_.BuringGunlogson2000.Examples.ex14b
  | .ex14b_either => _root_.BuringGunlogson2000.Examples.ex14b_either
  | .ex15a => _root_.BuringGunlogson2000.Examples.ex15a
  | .ex15b => _root_.BuringGunlogson2000.Examples.ex15b
  | .ex15c => _root_.BuringGunlogson2000.Examples.ex15c
  | .ex16 => _root_.BuringGunlogson2000.Examples.ex16
  | .ex16_nichtEin => _root_.BuringGunlogson2000.Examples.ex16_nichtEin

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.BuringGunlogson2000.Examples.all := rfl

/-- The value the example records under `negation`. -/
def Example.negation : Example → Option Negation
  | .ex13a => none
  | .ex13b => none
  | .ex14a => some .no
  | .ex14a_too => some .no
  | .ex14b => some .notSome
  | .ex14b_either => some .notSome
  | .ex15a => none
  | .ex15b => none
  | .ex15c => none
  | .ex16 => some .kein
  | .ex16_nichtEin => some .nichtEin

theorem Example.negation_datum :
    ∀ x : Example, _root_.BuringGunlogson2000.Examples.negation x.datum = x.negation := by
  decide +kernel

/-- The value the example records under `item`. -/
def Example.item : Example → Option Item
  | .ex13a => some .either
  | .ex13b => some .too
  | .ex14a => some .either
  | .ex14a_too => some .too
  | .ex14b => some .too
  | .ex14b_either => some .either
  | .ex15a => some .brauchen
  | .ex15b => some .brauchen
  | .ex15c => some .brauchen
  | .ex16 => some .brauchen
  | .ex16_nichtEin => some .brauchen

theorem Example.item_datum :
    ∀ x : Example, _root_.BuringGunlogson2000.Examples.item x.datum = x.item := by
  decide +kernel

end BuringGunlogson2000.Examples
