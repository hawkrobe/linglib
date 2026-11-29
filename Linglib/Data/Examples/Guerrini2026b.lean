module

public import Linglib.Data.Examples.Schema

/-!
# `Guerrini2026b` — typed example data

Auto-generated from `Linglib/Data/Examples/Guerrini2026b.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Guerrini2026b.Examples`.
-/

@[expose] public section

namespace Guerrini2026b.Examples

def ex_7 : Datum :=
  { id := "guerrini2026b_7"
    source := ⟨"guerrini-2026b", "(7)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "John is much like Mary."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.1"), ("phenomenon", "gradability")] }

def ex_10a : Datum :=
  { id := "guerrini2026b_10a"
    source := ⟨"guerrini-2026b", "(10a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "The DNA of chimps is 99% like that of humans."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.1"), ("phenomenon", "gradability")] }

def ex_16 : Datum :=
  { id := "guerrini2026b_16"
    source := ⟨"guerrini-2026b", "(16)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "P1 is a bit like Earth."
    glossedTokens := []
    context := "Earth: atmosphere terrestrial (N2, O2), surface mixed (land and water), gravity 9.81 m/s2, maximum oceanic depth 10,994 meters. P1: atmosphere O2, surface water, gravity 5 m/s2, maximum oceanic depth 15,000 meters."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.1"), ("phenomenon", "respects")] }

def ex_17 : Datum :=
  { id := "guerrini2026b_17"
    source := ⟨"guerrini-2026b", "(17)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "P1 is like Earth in some respects."
    glossedTokens := []
    context := "Earth: atmosphere terrestrial (N2, O2), surface mixed (land and water), gravity 9.81 m/s2, maximum oceanic depth 10,994 meters. P1: atmosphere O2, surface water, gravity 5 m/s2, maximum oceanic depth 15,000 meters."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.1"), ("phenomenon", "respects")] }

def ex_18a : Datum :=
  { id := "guerrini2026b_18a"
    source := ⟨"guerrini-2026b", "(18a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "It is a bit like Earth's."
    glossedTokens := []
    context := "Only the strength of gravity is relevant."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.1"), ("phenomenon", "respects")] }

def ex_18b : Datum :=
  { id := "guerrini2026b_18b"
    source := ⟨"guerrini-2026b", "(18b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "It is like Earth's in some respects."
    glossedTokens := []
    context := "Only the strength of gravity is relevant."
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.1"), ("phenomenon", "respects")] }

def ex_42a : Datum :=
  { id := "guerrini2026b_42a"
    source := ⟨"guerrini-2026b", "(42a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "P1 is like Earth."
    glossedTokens := []
    context := "Comparing atmospheres. Earth: nitrogen, oxygen, argon. P1: nitrogen, oxygen, argon. P2: oxygen. P3: xenon, methane."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.3"), ("phenomenon", "homogeneity")] }

def ex_42b : Datum :=
  { id := "guerrini2026b_42b"
    source := ⟨"guerrini-2026b", "(42b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "P1 isn't like Earth."
    glossedTokens := []
    context := "Comparing atmospheres. Earth: nitrogen, oxygen, argon. P1: nitrogen, oxygen, argon. P2: oxygen. P3: xenon, methane."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.3"), ("phenomenon", "homogeneity")] }

def ex_43a : Datum :=
  { id := "guerrini2026b_43a"
    source := ⟨"guerrini-2026b", "(43a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "P3 is like Earth."
    glossedTokens := []
    context := "Comparing atmospheres. Earth: nitrogen, oxygen, argon. P1: nitrogen, oxygen, argon. P2: oxygen. P3: xenon, methane."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.3"), ("phenomenon", "homogeneity")] }

def ex_43b : Datum :=
  { id := "guerrini2026b_43b"
    source := ⟨"guerrini-2026b", "(43b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "P3 isn't like Earth."
    glossedTokens := []
    context := "Comparing atmospheres. Earth: nitrogen, oxygen, argon. P1: nitrogen, oxygen, argon. P2: oxygen. P3: xenon, methane."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.3"), ("phenomenon", "homogeneity")] }

def ex_44a : Datum :=
  { id := "guerrini2026b_44a"
    source := ⟨"guerrini-2026b", "(44a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "P2 is like Earth."
    glossedTokens := []
    context := "Comparing atmospheres. Earth: nitrogen, oxygen, argon. P1: nitrogen, oxygen, argon. P2: oxygen. P3: xenon, methane."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.3"), ("phenomenon", "homogeneity")] }

def ex_44b : Datum :=
  { id := "guerrini2026b_44b"
    source := ⟨"guerrini-2026b", "(44b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "P2 isn't like Earth."
    glossedTokens := []
    context := "Comparing atmospheres. Earth: nitrogen, oxygen, argon. P1: nitrogen, oxygen, argon. P2: oxygen. P3: xenon, methane."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.3"), ("phenomenon", "homogeneity")] }

def ex_46a : Datum :=
  { id := "guerrini2026b_46a"
    source := ⟨"guerrini-2026b", "(46a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "X is like Earth, except for its atmosphere."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.3"), ("phenomenon", "homogeneity")] }

def ex_46b : Datum :=
  { id := "guerrini2026b_46b"
    source := ⟨"guerrini-2026b", "(46b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "X isn't like Earth, except for its atmosphere."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.3"), ("phenomenon", "homogeneity")] }

def ex_50a : Datum :=
  { id := "guerrini2026b_50a"
    source := ⟨"guerrini-2026b", "(50a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "P2 is like Earth, but is a bit unlike Earth."
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.3"), ("phenomenon", "homogeneity")] }

def ex_51b : Datum :=
  { id := "guerrini2026b_51b"
    source := ⟨"guerrini-2026b", "(51b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "P2 isn't exactly like Earth."
    glossedTokens := []
    context := "Comparing atmospheres. Earth: nitrogen, oxygen, argon. P1: nitrogen, oxygen, argon. P2: oxygen. P3: xenon, methane."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "2.3"), ("phenomenon", "homogeneity")] }

def ex_71 : Datum :=
  { id := "guerrini2026b_71"
    source := ⟨"guerrini-2026b", "(71)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "John is like a lawyer."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("specific", .acceptable), ("general", .acceptable)]
    paperFeatures := [("section", "3.1"), ("phenomenon", "genericity")] }

def ex_72 : Datum :=
  { id := "guerrini2026b_72"
    source := ⟨"guerrini-2026b", "(72)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "In many respects, he is like a British lawyer."
    glossedTokens := []
    context := "John is a notary in France."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.1"), ("phenomenon", "nonmonotonicity")] }

def ex_73 : Datum :=
  { id := "guerrini2026b_73"
    source := ⟨"guerrini-2026b", "(73)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "In many respects, he is like a lawyer."
    glossedTokens := []
    context := "John is a notary in France."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.1"), ("phenomenon", "nonmonotonicity")] }

def ex_77 : Datum :=
  { id := "guerrini2026b_77"
    source := ⟨"guerrini-2026b", "(77)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "In terms of clothing, John is like a lawyer or a judge."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.1"), ("phenomenon", "disjunction")] }

def ex_81 : Datum :=
  { id := "guerrini2026b_81"
    source := ⟨"guerrini-2026b", "(81)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "He looks like someone."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("existential", .acceptable), ("generic", .ungrammatical)]
    paperFeatures := [("section", "3.1"), ("phenomenon", "subtrigging")] }

def ex_82 : Datum :=
  { id := "guerrini2026b_82"
    source := ⟨"guerrini-2026b", "(82)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "He looks like someone who respects others."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("existential", .acceptable), ("generic", .acceptable)]
    paperFeatures := [("section", "3.1"), ("phenomenon", "subtrigging")] }

def ex_83a : Datum :=
  { id := "guerrini2026b_83a"
    source := ⟨"guerrini-2026b", "(83a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "In terms of culinary taste, John is just like an Italian."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.1"), ("phenomenon", "genericity")] }

def ex_87 : Datum :=
  { id := "guerrini2026b_87"
    source := ⟨"guerrini-2026b", "(87)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "John looks like a lawyer."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.1"), ("phenomenon", "adverbs")] }

def ex_88 : Datum :=
  { id := "guerrini2026b_88"
    source := ⟨"guerrini-2026b", "(88)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "John rarely looks like a lawyer."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.1"), ("phenomenon", "adverbs")] }

def ex_93a : Datum :=
  { id := "guerrini2026b_93a"
    source := ⟨"guerrini-2026b", "(93a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "John bought a run-down cottage. The roof looks like my garden canopy."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.2"), ("phenomenon", "topic")] }

def ex_93b : Datum :=
  { id := "guerrini2026b_93b"
    source := ⟨"guerrini-2026b", "(93b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "John bought a run-down cottage. My garden canopy looks like the roof."
    glossedTokens := []
    context := ""
    judgment := .questionable
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.2"), ("phenomenon", "topic")] }

def ex_96 : Datum :=
  { id := "guerrini2026b_96"
    source := ⟨"guerrini-2026b", "(96)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "A judge and a lawyer often look alike."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.2"), ("phenomenon", "adverbs")] }

def ex_108b : Datum :=
  { id := "guerrini2026b_108b"
    source := ⟨"guerrini-2026b", "(108b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "With respect to personality, John is like Mary or Bob."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.3"), ("phenomenon", "disjunction")] }

def ex_113 : Datum :=
  { id := "guerrini2026b_113"
    source := ⟨"guerrini-2026b", "(113)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "In terms of appearance, the XYZ is like any old side table."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.3"), ("phenomenon", "any")] }

def ex_115 : Datum :=
  { id := "guerrini2026b_115"
    source := ⟨"guerrini-2026b", "(115)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "John is like every lawyer."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := [("narrowScope", .unacceptable), ("wideScope", .acceptable)]
    paperFeatures := [("section", "3.3"), ("phenomenon", "quantifiers")] }

def ex_118a : Datum :=
  { id := "guerrini2026b_118a"
    source := ⟨"guerrini-2026b", "(118a)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "John is every lawyer."
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.3"), ("phenomenon", "quantifiers")] }

def ex_118b : Datum :=
  { id := "guerrini2026b_118b"
    source := ⟨"guerrini-2026b", "(118b)"⟩
    reportedIn := none
    method := some .elicitation
    language := "stan1293"
    primaryText := "John is most lawyers."
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [("section", "3.3"), ("phenomenon", "quantifiers")] }

def all : List Datum := [ex_7, ex_10a, ex_16, ex_17, ex_18a, ex_18b, ex_42a, ex_42b, ex_43a, ex_43b, ex_44a, ex_44b, ex_46a, ex_46b, ex_50a, ex_51b, ex_71, ex_72, ex_73, ex_77, ex_81, ex_82, ex_83a, ex_87, ex_88, ex_93a, ex_93b, ex_96, ex_108b, ex_113, ex_115, ex_118a, ex_118b]

end Guerrini2026b.Examples
