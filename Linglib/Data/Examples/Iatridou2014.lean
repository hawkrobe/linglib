module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Inference

/-!
# `Iatridou2014` — typed example data

Auto-generated from `Linglib/Data/Examples/Iatridou2014.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Iatridou2014.Examples`.
-/

@[expose] public section

namespace Iatridou2014.Examples

def ex26 : Datum :=
  { id := "iatridou2014_ex26"
    source := ⟨"iatridou-2014", "(26)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "It has been a year since I saw him."
    glossedTokens := []
    context := "I saw him a year ago and again last week."
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex35b : Datum :=
  { id := "iatridou2014_ex35b"
    source := ⟨"iatridou-2014", "(35b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "It has been five years since he got married."
    glossedTokens := []
    context := "John got married in St. Patrick's Cathedral."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex46 : Datum :=
  { id := "iatridou2014_ex46"
    source := ⟨"iatridou-2014", "(46)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "It has been two years since I cut my hair, and I am still not used to my new look."
    glossedTokens := []
    context := "The speaker long had very long hair and now has it very short; she has had haircuts within the last two years."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def all : List Datum := [ex26, ex35b, ex46]

def inf129 : InferenceJudgment :=
  { id := "iatridou2014_inf129"
    source := ⟨"iatridou-2014", "(129)"⟩
    language := "stan1293"
    premises := ["It has been two months since I had dessert."]
    hypothesis := "It has been two months since I had baklava."
    label := .nonEntailment }

def inf130 : InferenceJudgment :=
  { id := "iatridou2014_inf130"
    source := ⟨"iatridou-2014", "(130)"⟩
    language := "stan1293"
    premises := ["It's been five years since I had dessert.", "Five years ago I had baklava."]
    hypothesis := "It's been five years since I had baklava."
    label := .entailment }

/-- The inference judgments of the paper. -/
def inferences : List InferenceJudgment := [inf129, inf130]

end Iatridou2014.Examples
