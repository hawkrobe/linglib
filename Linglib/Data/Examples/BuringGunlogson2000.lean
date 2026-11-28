module

public import Linglib.Data.Examples.Schema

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
    paperFeatures := [] }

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
    paperFeatures := [] }

def ex14a : Datum :=
  { id := "buringgunlogson2000_ex14a"
    source := ⟨"buring-gunlogson-2000", "(14a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Is there no vegetarian restaurant either?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := [("Is there no vegetarian restaurant too?", .ungrammatical)]
    readings := []
    paperFeatures := [] }

def ex14b : Datum :=
  { id := "buringgunlogson2000_ex14b"
    source := ⟨"buring-gunlogson-2000", "(14b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Isn't there some vegetarian restaurant too?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := [("Isn't there some vegetarian restaurant either?", .ungrammatical)]
    readings := []
    paperFeatures := [] }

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
    paperFeatures := [] }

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
    paperFeatures := [] }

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
    paperFeatures := [] }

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
    contrasts := [("Brauchst Du nicht eine Entschuldigung mitzubringen?", .ungrammatical)]
    readings := []
    paperFeatures := [] }

def all : List Datum := [ex13a, ex13b, ex14a, ex14b, ex15a, ex15b, ex15c, ex16]

end BuringGunlogson2000.Examples
