module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Inference

/-!
# `VanRooy2003a` — typed example data

Auto-generated from `Linglib/Data/Examples/VanRooy2003a.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace VanRooy2003a.Examples`.
-/

@[expose] public section

namespace VanRooy2003a.Examples

def ex8a : Datum :=
  { id := "vanrooy2003a_ex8a"
    source := ⟨"van-rooy-2003a", "(8a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Who, of those who has ever been to China, climbed the Chinese Wall?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex8b : Datum :=
  { id := "vanrooy2003a_ex8b"
    source := ⟨"van-rooy-2003a", "(8b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Who has ever been to China?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex9a : Datum :=
  { id := "vanrooy2003a_ex9a"
    source := ⟨"van-rooy-2003a", "(9a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Did someone here who has ever been to China climb the Chinese Wall?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex9b : Datum :=
  { id := "vanrooy2003a_ex9b"
    source := ⟨"van-rooy-2003a", "(9b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Have you ever been to China?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex12a : Datum :=
  { id := "vanrooy2003a_ex12a"
    source := ⟨"van-rooy-2003a", "(12a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Did John lift a finger to help Mary?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex12b : Datum :=
  { id := "vanrooy2003a_ex12b"
    source := ⟨"van-rooy-2003a", "(12b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Who lifted a finger to help Mary?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex12c : Datum :=
  { id := "vanrooy2003a_ex12c"
    source := ⟨"van-rooy-2003a", "(12c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Did John bat an eye when the boss came around?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex12d : Datum :=
  { id := "vanrooy2003a_ex12d"
    source := ⟨"van-rooy-2003a", "(12d)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Who bats an eye when the boss comes around?"
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex26a : Datum :=
  { id := "vanrooy2003a_ex26a"
    source := ⟨"van-rooy-2003a", "(26a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "John didn't lift a finger to help Mary."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def all : List Datum := [ex8a, ex8b, ex9a, ex9b, ex12a, ex12b, ex12c, ex12d, ex26a]

def inf4 : InferenceJudgment :=
  { id := "vanrooy2003a_inf4"
    source := ⟨"van-rooy-2003a", "(4)"⟩
    language := "stan1293"
    premises := ["Are John and Mary sick?"]
    hypothesis := "Is John sick?"
    label := .nonEntailment }

def inf6 : InferenceJudgment :=
  { id := "vanrooy2003a_inf6"
    source := ⟨"van-rooy-2003a", "(6)"⟩
    language := "stan1293"
    premises := ["Who are sick and went to a doctor?"]
    hypothesis := "Who are sick?"
    label := .nonEntailment }

def inf7 : InferenceJudgment :=
  { id := "vanrooy2003a_inf7"
    source := ⟨"van-rooy-2003a", "(7)"⟩
    language := "stan1293"
    premises := ["Who of John, Mary and Sue are sick?"]
    hypothesis := "Who of John and Mary are sick?"
    label := .entailment }

/-- The inference judgments of the paper. -/
def inferences : List InferenceJudgment := [inf4, inf6, inf7]

end VanRooy2003a.Examples
