module

public import Linglib.Data.Examples.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `HuddlestonPullum2002` — typed example data

Auto-generated from `Linglib/Data/Examples/HuddlestonPullum2002.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace HuddlestonPullum2002.Examples`.
-/

@[expose] public section

namespace HuddlestonPullum2002.Examples

def ex_40ii_a : Datum :=
  { id := "huddlestonpullum2002_40ii_a"
    source := ⟨"huddleston-pullum-2002", "[40ii]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "He will can swim soon."
    glossedTokens := [("He", ""), ("will", ""), ("can", ""), ("swim", ""), ("soon", "")]
    glossedWords := [⟨['H', 'e'], [], [⟨['H', 'e'], [], none⟩]⟩, ⟨['w', 'i', 'l', 'l'], [], [⟨['w', 'i', 'l', 'l'], [], none⟩]⟩, ⟨['c', 'a', 'n'], [], [⟨['c', 'a', 'n'], [], none⟩]⟩, ⟨['s', 'w', 'i', 'm'], [], [⟨['s', 'w', 'i', 'm'], [], none⟩]⟩, ⟨['s', 'o', 'o', 'n'], [], [⟨['s', 'o', 'o', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "auxiliary", some "will"⟩, ⟨2, 1, "auxiliary", some "can"⟩, ⟨3, 1, "verb", some "swim"⟩]
    paperFeatures := [] }

def ex_40ii_b : Datum :=
  { id := "huddlestonpullum2002_40ii_b"
    source := ⟨"huddleston-pullum-2002", "[40ii]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "She may will help you."
    glossedTokens := [("She", ""), ("may", ""), ("will", ""), ("help", ""), ("you", "")]
    glossedWords := [⟨['S', 'h', 'e'], [], [⟨['S', 'h', 'e'], [], none⟩]⟩, ⟨['m', 'a', 'y'], [], [⟨['m', 'a', 'y'], [], none⟩]⟩, ⟨['w', 'i', 'l', 'l'], [], [⟨['w', 'i', 'l', 'l'], [], none⟩]⟩, ⟨['h', 'e', 'l', 'p'], [], [⟨['h', 'e', 'l', 'p'], [], none⟩]⟩, ⟨['y', 'o', 'u'], [], [⟨['y', 'o', 'u'], [], none⟩]⟩]
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "auxiliary", some "may"⟩, ⟨2, 1, "auxiliary", some "will"⟩, ⟨3, 1, "verb", some "help"⟩]
    paperFeatures := [] }

def ex_41ia : Datum :=
  { id := "huddlestonpullum2002_41ia"
    source := ⟨"huddleston-pullum-2002", "[41ia]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "She could have won first prize."
    glossedTokens := [("She", ""), ("could", ""), ("have", ""), ("won", ""), ("first", ""), ("prize", "")]
    glossedWords := [⟨['S', 'h', 'e'], [], [⟨['S', 'h', 'e'], [], none⟩]⟩, ⟨['c', 'o', 'u', 'l', 'd'], [], [⟨['c', 'o', 'u', 'l', 'd'], [], none⟩]⟩, ⟨['h', 'a', 'v', 'e'], [], [⟨['h', 'a', 'v', 'e'], [], none⟩]⟩, ⟨['w', 'o', 'n'], [], [⟨['w', 'o', 'n'], [], none⟩]⟩, ⟨['f', 'i', 'r', 's', 't'], [], [⟨['f', 'i', 'r', 's', 't'], [], none⟩]⟩, ⟨['p', 'r', 'i', 'z', 'e'], [], [⟨['p', 'r', 'i', 'z', 'e'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "auxiliary", some "can"⟩, ⟨2, 1, "auxiliary", some "have"⟩, ⟨3, 1, "verb", some "win"⟩]
    paperFeatures := [] }

def ex_41ib : Datum :=
  { id := "huddlestonpullum2002_41ib"
    source := ⟨"huddleston-pullum-2002", "[41ib]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "She had could win first prize."
    glossedTokens := [("She", ""), ("had", ""), ("could", ""), ("win", ""), ("first", ""), ("prize", "")]
    glossedWords := [⟨['S', 'h', 'e'], [], [⟨['S', 'h', 'e'], [], none⟩]⟩, ⟨['h', 'a', 'd'], [], [⟨['h', 'a', 'd'], [], none⟩]⟩, ⟨['c', 'o', 'u', 'l', 'd'], [], [⟨['c', 'o', 'u', 'l', 'd'], [], none⟩]⟩, ⟨['w', 'i', 'n'], [], [⟨['w', 'i', 'n'], [], none⟩]⟩, ⟨['f', 'i', 'r', 's', 't'], [], [⟨['f', 'i', 'r', 's', 't'], [], none⟩]⟩, ⟨['p', 'r', 'i', 'z', 'e'], [], [⟨['p', 'r', 'i', 'z', 'e'], [], none⟩]⟩]
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "auxiliary", some "have"⟩, ⟨2, 1, "auxiliary", some "can"⟩, ⟨3, 1, "verb", some "win"⟩]
    paperFeatures := [] }

def ex_41iia : Datum :=
  { id := "huddlestonpullum2002_41iia"
    source := ⟨"huddleston-pullum-2002", "[41iia]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "He has been reading my mail."
    glossedTokens := [("He", ""), ("has", ""), ("been", ""), ("reading", ""), ("my", ""), ("mail", "")]
    glossedWords := [⟨['H', 'e'], [], [⟨['H', 'e'], [], none⟩]⟩, ⟨['h', 'a', 's'], [], [⟨['h', 'a', 's'], [], none⟩]⟩, ⟨['b', 'e', 'e', 'n'], [], [⟨['b', 'e', 'e', 'n'], [], none⟩]⟩, ⟨['r', 'e', 'a', 'd', 'i', 'n', 'g'], [], [⟨['r', 'e', 'a', 'd', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['m', 'y'], [], [⟨['m', 'y'], [], none⟩]⟩, ⟨['m', 'a', 'i', 'l'], [], [⟨['m', 'a', 'i', 'l'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "auxiliary", some "have"⟩, ⟨2, 1, "auxiliary", some "be"⟩, ⟨3, 1, "verb", some "read"⟩]
    paperFeatures := [] }

def ex_41iib : Datum :=
  { id := "huddlestonpullum2002_41iib"
    source := ⟨"huddleston-pullum-2002", "[41iib]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "He is having read my mail."
    glossedTokens := [("He", ""), ("is", ""), ("having", ""), ("read", ""), ("my", ""), ("mail", "")]
    glossedWords := [⟨['H', 'e'], [], [⟨['H', 'e'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['h', 'a', 'v', 'i', 'n', 'g'], [], [⟨['h', 'a', 'v', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['r', 'e', 'a', 'd'], [], [⟨['r', 'e', 'a', 'd'], [], none⟩]⟩, ⟨['m', 'y'], [], [⟨['m', 'y'], [], none⟩]⟩, ⟨['m', 'a', 'i', 'l'], [], [⟨['m', 'a', 'i', 'l'], [], none⟩]⟩]
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "auxiliary", some "be"⟩, ⟨2, 1, "auxiliary", some "have"⟩, ⟨3, 1, "verb", some "read"⟩]
    paperFeatures := [] }

def ex_43i : Datum :=
  { id := "huddlestonpullum2002_43i"
    source := ⟨"huddleston-pullum-2002", "[43i]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "takes"
    glossedTokens := [("takes", "")]
    glossedWords := [⟨['t', 'a', 'k', 'e', 's'], [], [⟨['t', 'a', 'k', 'e', 's'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43ii : Datum :=
  { id := "huddlestonpullum2002_43ii"
    source := ⟨"huddleston-pullum-2002", "[43ii]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "is taken"
    glossedTokens := [("is", ""), ("taken", "")]
    glossedWords := [⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'e', 'n'], [], [⟨['t', 'a', 'k', 'e', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "be"⟩, ⟨1, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43iii : Datum :=
  { id := "huddlestonpullum2002_43iii"
    source := ⟨"huddleston-pullum-2002", "[43iii]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "is taking"
    glossedTokens := [("is", ""), ("taking", "")]
    glossedWords := [⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'i', 'n', 'g'], [], [⟨['t', 'a', 'k', 'i', 'n', 'g'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "be"⟩, ⟨1, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43iv : Datum :=
  { id := "huddlestonpullum2002_43iv"
    source := ⟨"huddleston-pullum-2002", "[43iv]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "is being taken"
    glossedTokens := [("is", ""), ("being", ""), ("taken", "")]
    glossedWords := [⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['b', 'e', 'i', 'n', 'g'], [], [⟨['b', 'e', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'e', 'n'], [], [⟨['t', 'a', 'k', 'e', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "be"⟩, ⟨1, 1, "auxiliary", some "be"⟩, ⟨2, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43v : Datum :=
  { id := "huddlestonpullum2002_43v"
    source := ⟨"huddleston-pullum-2002", "[43v]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "has taken"
    glossedTokens := [("has", ""), ("taken", "")]
    glossedWords := [⟨['h', 'a', 's'], [], [⟨['h', 'a', 's'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'e', 'n'], [], [⟨['t', 'a', 'k', 'e', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "have"⟩, ⟨1, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43vi : Datum :=
  { id := "huddlestonpullum2002_43vi"
    source := ⟨"huddleston-pullum-2002", "[43vi]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "has been taken"
    glossedTokens := [("has", ""), ("been", ""), ("taken", "")]
    glossedWords := [⟨['h', 'a', 's'], [], [⟨['h', 'a', 's'], [], none⟩]⟩, ⟨['b', 'e', 'e', 'n'], [], [⟨['b', 'e', 'e', 'n'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'e', 'n'], [], [⟨['t', 'a', 'k', 'e', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "have"⟩, ⟨1, 1, "auxiliary", some "be"⟩, ⟨2, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43vii : Datum :=
  { id := "huddlestonpullum2002_43vii"
    source := ⟨"huddleston-pullum-2002", "[43vii]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "has been taking"
    glossedTokens := [("has", ""), ("been", ""), ("taking", "")]
    glossedWords := [⟨['h', 'a', 's'], [], [⟨['h', 'a', 's'], [], none⟩]⟩, ⟨['b', 'e', 'e', 'n'], [], [⟨['b', 'e', 'e', 'n'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'i', 'n', 'g'], [], [⟨['t', 'a', 'k', 'i', 'n', 'g'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "have"⟩, ⟨1, 1, "auxiliary", some "be"⟩, ⟨2, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43viii : Datum :=
  { id := "huddlestonpullum2002_43viii"
    source := ⟨"huddleston-pullum-2002", "[43viii]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "has been being taken"
    glossedTokens := [("has", ""), ("been", ""), ("being", ""), ("taken", "")]
    glossedWords := [⟨['h', 'a', 's'], [], [⟨['h', 'a', 's'], [], none⟩]⟩, ⟨['b', 'e', 'e', 'n'], [], [⟨['b', 'e', 'e', 'n'], [], none⟩]⟩, ⟨['b', 'e', 'i', 'n', 'g'], [], [⟨['b', 'e', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'e', 'n'], [], [⟨['t', 'a', 'k', 'e', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "have"⟩, ⟨1, 1, "auxiliary", some "be"⟩, ⟨2, 1, "auxiliary", some "be"⟩, ⟨3, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43ix : Datum :=
  { id := "huddlestonpullum2002_43ix"
    source := ⟨"huddleston-pullum-2002", "[43ix]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "will take"
    glossedTokens := [("will", ""), ("take", "")]
    glossedWords := [⟨['w', 'i', 'l', 'l'], [], [⟨['w', 'i', 'l', 'l'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'e'], [], [⟨['t', 'a', 'k', 'e'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "will"⟩, ⟨1, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43x : Datum :=
  { id := "huddlestonpullum2002_43x"
    source := ⟨"huddleston-pullum-2002", "[43x]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "will be taken"
    glossedTokens := [("will", ""), ("be", ""), ("taken", "")]
    glossedWords := [⟨['w', 'i', 'l', 'l'], [], [⟨['w', 'i', 'l', 'l'], [], none⟩]⟩, ⟨['b', 'e'], [], [⟨['b', 'e'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'e', 'n'], [], [⟨['t', 'a', 'k', 'e', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "will"⟩, ⟨1, 1, "auxiliary", some "be"⟩, ⟨2, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43xi : Datum :=
  { id := "huddlestonpullum2002_43xi"
    source := ⟨"huddleston-pullum-2002", "[43xi]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "will be taking"
    glossedTokens := [("will", ""), ("be", ""), ("taking", "")]
    glossedWords := [⟨['w', 'i', 'l', 'l'], [], [⟨['w', 'i', 'l', 'l'], [], none⟩]⟩, ⟨['b', 'e'], [], [⟨['b', 'e'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'i', 'n', 'g'], [], [⟨['t', 'a', 'k', 'i', 'n', 'g'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "will"⟩, ⟨1, 1, "auxiliary", some "be"⟩, ⟨2, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43xii : Datum :=
  { id := "huddlestonpullum2002_43xii"
    source := ⟨"huddleston-pullum-2002", "[43xii]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "will be being taken"
    glossedTokens := [("will", ""), ("be", ""), ("being", ""), ("taken", "")]
    glossedWords := [⟨['w', 'i', 'l', 'l'], [], [⟨['w', 'i', 'l', 'l'], [], none⟩]⟩, ⟨['b', 'e'], [], [⟨['b', 'e'], [], none⟩]⟩, ⟨['b', 'e', 'i', 'n', 'g'], [], [⟨['b', 'e', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'e', 'n'], [], [⟨['t', 'a', 'k', 'e', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "will"⟩, ⟨1, 1, "auxiliary", some "be"⟩, ⟨2, 1, "auxiliary", some "be"⟩, ⟨3, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43xiii : Datum :=
  { id := "huddlestonpullum2002_43xiii"
    source := ⟨"huddleston-pullum-2002", "[43xiii]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "will have taken"
    glossedTokens := [("will", ""), ("have", ""), ("taken", "")]
    glossedWords := [⟨['w', 'i', 'l', 'l'], [], [⟨['w', 'i', 'l', 'l'], [], none⟩]⟩, ⟨['h', 'a', 'v', 'e'], [], [⟨['h', 'a', 'v', 'e'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'e', 'n'], [], [⟨['t', 'a', 'k', 'e', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "will"⟩, ⟨1, 1, "auxiliary", some "have"⟩, ⟨2, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43xiv : Datum :=
  { id := "huddlestonpullum2002_43xiv"
    source := ⟨"huddleston-pullum-2002", "[43xiv]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "will have been taken"
    glossedTokens := [("will", ""), ("have", ""), ("been", ""), ("taken", "")]
    glossedWords := [⟨['w', 'i', 'l', 'l'], [], [⟨['w', 'i', 'l', 'l'], [], none⟩]⟩, ⟨['h', 'a', 'v', 'e'], [], [⟨['h', 'a', 'v', 'e'], [], none⟩]⟩, ⟨['b', 'e', 'e', 'n'], [], [⟨['b', 'e', 'e', 'n'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'e', 'n'], [], [⟨['t', 'a', 'k', 'e', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "will"⟩, ⟨1, 1, "auxiliary", some "have"⟩, ⟨2, 1, "auxiliary", some "be"⟩, ⟨3, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43xv : Datum :=
  { id := "huddlestonpullum2002_43xv"
    source := ⟨"huddleston-pullum-2002", "[43xv]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "will have been taking"
    glossedTokens := [("will", ""), ("have", ""), ("been", ""), ("taking", "")]
    glossedWords := [⟨['w', 'i', 'l', 'l'], [], [⟨['w', 'i', 'l', 'l'], [], none⟩]⟩, ⟨['h', 'a', 'v', 'e'], [], [⟨['h', 'a', 'v', 'e'], [], none⟩]⟩, ⟨['b', 'e', 'e', 'n'], [], [⟨['b', 'e', 'e', 'n'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'i', 'n', 'g'], [], [⟨['t', 'a', 'k', 'i', 'n', 'g'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "will"⟩, ⟨1, 1, "auxiliary", some "have"⟩, ⟨2, 1, "auxiliary", some "be"⟩, ⟨3, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_43xvi : Datum :=
  { id := "huddlestonpullum2002_43xvi"
    source := ⟨"huddleston-pullum-2002", "[43xvi]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "will have been being taken"
    glossedTokens := [("will", ""), ("have", ""), ("been", ""), ("being", ""), ("taken", "")]
    glossedWords := [⟨['w', 'i', 'l', 'l'], [], [⟨['w', 'i', 'l', 'l'], [], none⟩]⟩, ⟨['h', 'a', 'v', 'e'], [], [⟨['h', 'a', 'v', 'e'], [], none⟩]⟩, ⟨['b', 'e', 'e', 'n'], [], [⟨['b', 'e', 'e', 'n'], [], none⟩]⟩, ⟨['b', 'e', 'i', 'n', 'g'], [], [⟨['b', 'e', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['t', 'a', 'k', 'e', 'n'], [], [⟨['t', 'a', 'k', 'e', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "will"⟩, ⟨1, 1, "auxiliary", some "have"⟩, ⟨2, 1, "auxiliary", some "be"⟩, ⟨3, 1, "auxiliary", some "be"⟩, ⟨4, 1, "verb", some "take"⟩]
    paperFeatures := [] }

def ex_44_wasBeenEating : Datum :=
  { id := "huddlestonpullum2002_44_wasBeenEating"
    source := ⟨"huddleston-pullum-2002", "after [44]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "was been eating"
    glossedTokens := [("was", ""), ("been", ""), ("eating", "")]
    glossedWords := [⟨['w', 'a', 's'], [], [⟨['w', 'a', 's'], [], none⟩]⟩, ⟨['b', 'e', 'e', 'n'], [], [⟨['b', 'e', 'e', 'n'], [], none⟩]⟩, ⟨['e', 'a', 't', 'i', 'n', 'g'], [], [⟨['e', 'a', 't', 'i', 'n', 'g'], [], none⟩]⟩]
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨0, 1, "auxiliary", some "be"⟩, ⟨1, 1, "auxiliary", some "be"⟩, ⟨2, 1, "verb", some "eat"⟩]
    paperFeatures := [] }

def ex_45iia : Datum :=
  { id := "huddlestonpullum2002_45iia"
    source := ⟨"huddleston-pullum-2002", "[45iia]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "I will can swim soon."
    glossedTokens := [("I", ""), ("will", ""), ("can", ""), ("swim", ""), ("soon", "")]
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['w', 'i', 'l', 'l'], [], [⟨['w', 'i', 'l', 'l'], [], none⟩]⟩, ⟨['c', 'a', 'n'], [], [⟨['c', 'a', 'n'], [], none⟩]⟩, ⟨['s', 'w', 'i', 'm'], [], [⟨['s', 'w', 'i', 'm'], [], none⟩]⟩, ⟨['s', 'o', 'o', 'n'], [], [⟨['s', 'o', 'o', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "auxiliary", some "will"⟩, ⟨2, 1, "auxiliary", some "can"⟩, ⟨3, 1, "verb", some "swim"⟩]
    paperFeatures := [] }

def ex_45va : Datum :=
  { id := "huddlestonpullum2002_45va"
    source := ⟨"huddleston-pullum-2002", "[45va]"⟩
    reportedIn := none
    method := some .description
    language := "stan1293"
    primaryText := "I have could swim for six years."
    glossedTokens := [("I", ""), ("have", ""), ("could", ""), ("swim", ""), ("for", ""), ("six", ""), ("years", "")]
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['h', 'a', 'v', 'e'], [], [⟨['h', 'a', 'v', 'e'], [], none⟩]⟩, ⟨['c', 'o', 'u', 'l', 'd'], [], [⟨['c', 'o', 'u', 'l', 'd'], [], none⟩]⟩, ⟨['s', 'w', 'i', 'm'], [], [⟨['s', 'w', 'i', 'm'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['s', 'i', 'x'], [], [⟨['s', 'i', 'x'], [], none⟩]⟩, ⟨['y', 'e', 'a', 'r', 's'], [], [⟨['y', 'e', 'a', 'r', 's'], [], none⟩]⟩]
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "auxiliary", some "have"⟩, ⟨2, 1, "auxiliary", some "can"⟩, ⟨3, 1, "verb", some "swim"⟩]
    paperFeatures := [] }

def all : List Datum := [ex_40ii_a, ex_40ii_b, ex_41ia, ex_41ib, ex_41iia, ex_41iib, ex_43i, ex_43ii, ex_43iii, ex_43iv, ex_43v, ex_43vi, ex_43vii, ex_43viii, ex_43ix, ex_43x, ex_43xi, ex_43xii, ex_43xiii, ex_43xiv, ex_43xv, ex_43xvi, ex_44_wasBeenEating, ex_45iia, ex_45va]

/-- The labels of the spans the rows mark. -/
inductive SpanLabel where
  /-- auxiliary: an auxiliary verb of the sequence -/
  | auxiliary
  /-- verb: the lexical verb after the auxiliaries -/
  | verb
  deriving DecidableEq, Repr, Fintype

/-- The label of a span, where it is a declared one. -/
def label? (p : Datum.Span) : Option SpanLabel :=
  List.lookup p.label [("auxiliary", .auxiliary), ("verb", .verb)]

/-- The verbs of the rows. -/
inductive Lexeme where
  /-- will: the modal auxiliary *will* -/
  | will
  /-- can: the modal auxiliary *can* -/
  | can
  /-- may: the modal auxiliary *may* -/
  | may
  /-- have: the auxiliary *have* -/
  | haveVerb
  /-- be: the auxiliary *be* -/
  | beVerb
  /-- take: the lexical verb *take* -/
  | take
  /-- win: the lexical verb *win* -/
  | win
  /-- read: the lexical verb *read* -/
  | read
  /-- swim: the lexical verb *swim* -/
  | swim
  /-- help: the lexical verb *help* -/
  | help
  /-- eat: the lexical verb *eat* -/
  | eat
  deriving DecidableEq, Repr, Fintype

/-- The lexeme a span is a form of, where it names a declared one. -/
def lexeme? (p : Datum.Span) : Option Lexeme :=
  p.lexeme.bind (List.lookup · [("will", .will), ("can", .can), ("may", .may), ("have", .haveVerb), ("be", .beVerb), ("take", .take), ("win", .win), ("read", .read), ("swim", .swim), ("help", .help), ("eat", .eat)])

/-- The examples of the grammar's section on combinations of auxiliary verbs. -/
inductive Example where
  | ex_40ii_a
  | ex_40ii_b
  | ex_41ia
  | ex_41ib
  | ex_41iia
  | ex_41iib
  | ex_43i
  | ex_43ii
  | ex_43iii
  | ex_43iv
  | ex_43v
  | ex_43vi
  | ex_43vii
  | ex_43viii
  | ex_43ix
  | ex_43x
  | ex_43xi
  | ex_43xii
  | ex_43xiii
  | ex_43xiv
  | ex_43xv
  | ex_43xvi
  | ex_44_wasBeenEating
  | ex_45iia
  | ex_45va
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_40ii_a, .ex_40ii_b, .ex_41ia, .ex_41ib, .ex_41iia, .ex_41iib, .ex_43i, .ex_43ii,
    .ex_43iii, .ex_43iv, .ex_43v, .ex_43vi, .ex_43vii, .ex_43viii, .ex_43ix, .ex_43x, .ex_43xi,
    .ex_43xii, .ex_43xiii, .ex_43xiv, .ex_43xv, .ex_43xvi, .ex_44_wasBeenEating, .ex_45iia,
    .ex_45va]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_40ii_a => _root_.HuddlestonPullum2002.Examples.ex_40ii_a
  | .ex_40ii_b => _root_.HuddlestonPullum2002.Examples.ex_40ii_b
  | .ex_41ia => _root_.HuddlestonPullum2002.Examples.ex_41ia
  | .ex_41ib => _root_.HuddlestonPullum2002.Examples.ex_41ib
  | .ex_41iia => _root_.HuddlestonPullum2002.Examples.ex_41iia
  | .ex_41iib => _root_.HuddlestonPullum2002.Examples.ex_41iib
  | .ex_43i => _root_.HuddlestonPullum2002.Examples.ex_43i
  | .ex_43ii => _root_.HuddlestonPullum2002.Examples.ex_43ii
  | .ex_43iii => _root_.HuddlestonPullum2002.Examples.ex_43iii
  | .ex_43iv => _root_.HuddlestonPullum2002.Examples.ex_43iv
  | .ex_43v => _root_.HuddlestonPullum2002.Examples.ex_43v
  | .ex_43vi => _root_.HuddlestonPullum2002.Examples.ex_43vi
  | .ex_43vii => _root_.HuddlestonPullum2002.Examples.ex_43vii
  | .ex_43viii => _root_.HuddlestonPullum2002.Examples.ex_43viii
  | .ex_43ix => _root_.HuddlestonPullum2002.Examples.ex_43ix
  | .ex_43x => _root_.HuddlestonPullum2002.Examples.ex_43x
  | .ex_43xi => _root_.HuddlestonPullum2002.Examples.ex_43xi
  | .ex_43xii => _root_.HuddlestonPullum2002.Examples.ex_43xii
  | .ex_43xiii => _root_.HuddlestonPullum2002.Examples.ex_43xiii
  | .ex_43xiv => _root_.HuddlestonPullum2002.Examples.ex_43xiv
  | .ex_43xv => _root_.HuddlestonPullum2002.Examples.ex_43xv
  | .ex_43xvi => _root_.HuddlestonPullum2002.Examples.ex_43xvi
  | .ex_44_wasBeenEating => _root_.HuddlestonPullum2002.Examples.ex_44_wasBeenEating
  | .ex_45iia => _root_.HuddlestonPullum2002.Examples.ex_45iia
  | .ex_45va => _root_.HuddlestonPullum2002.Examples.ex_45va

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.HuddlestonPullum2002.Examples.all := rfl

/-- The lexemes the spans of the example name, each with the span's label, in order. -/
def Example.labelledLexemes : Example → List (SpanLabel × Lexeme)
  | .ex_40ii_a => [(.auxiliary, .will), (.auxiliary, .can), (.verb, .swim)]
  | .ex_40ii_b => [(.auxiliary, .may), (.auxiliary, .will), (.verb, .help)]
  | .ex_41ia => [(.auxiliary, .can), (.auxiliary, .haveVerb), (.verb, .win)]
  | .ex_41ib => [(.auxiliary, .haveVerb), (.auxiliary, .can), (.verb, .win)]
  | .ex_41iia => [(.auxiliary, .haveVerb), (.auxiliary, .beVerb), (.verb, .read)]
  | .ex_41iib => [(.auxiliary, .beVerb), (.auxiliary, .haveVerb), (.verb, .read)]
  | .ex_43i => [(.verb, .take)]
  | .ex_43ii => [(.auxiliary, .beVerb), (.verb, .take)]
  | .ex_43iii => [(.auxiliary, .beVerb), (.verb, .take)]
  | .ex_43iv => [(.auxiliary, .beVerb), (.auxiliary, .beVerb), (.verb, .take)]
  | .ex_43v => [(.auxiliary, .haveVerb), (.verb, .take)]
  | .ex_43vi => [(.auxiliary, .haveVerb), (.auxiliary, .beVerb), (.verb, .take)]
  | .ex_43vii => [(.auxiliary, .haveVerb), (.auxiliary, .beVerb), (.verb, .take)]
  | .ex_43viii => [(.auxiliary, .haveVerb), (.auxiliary, .beVerb), (.auxiliary, .beVerb), (.verb, .take)]
  | .ex_43ix => [(.auxiliary, .will), (.verb, .take)]
  | .ex_43x => [(.auxiliary, .will), (.auxiliary, .beVerb), (.verb, .take)]
  | .ex_43xi => [(.auxiliary, .will), (.auxiliary, .beVerb), (.verb, .take)]
  | .ex_43xii => [(.auxiliary, .will), (.auxiliary, .beVerb), (.auxiliary, .beVerb), (.verb, .take)]
  | .ex_43xiii => [(.auxiliary, .will), (.auxiliary, .haveVerb), (.verb, .take)]
  | .ex_43xiv => [(.auxiliary, .will), (.auxiliary, .haveVerb), (.auxiliary, .beVerb), (.verb, .take)]
  | .ex_43xv => [(.auxiliary, .will), (.auxiliary, .haveVerb), (.auxiliary, .beVerb), (.verb, .take)]
  | .ex_43xvi => [(.auxiliary, .will), (.auxiliary, .haveVerb), (.auxiliary, .beVerb), (.auxiliary, .beVerb), (.verb, .take)]
  | .ex_44_wasBeenEating => [(.auxiliary, .beVerb), (.auxiliary, .beVerb), (.verb, .eat)]
  | .ex_45iia => [(.auxiliary, .will), (.auxiliary, .can), (.verb, .swim)]
  | .ex_45va => [(.auxiliary, .haveVerb), (.auxiliary, .can), (.verb, .swim)]

/-- The lexemes the spans of the example labelled `l` name, in order. -/
def Example.lexemes (x : Example) (l : SpanLabel) : List Lexeme :=
  (x.labelledLexemes.filter (·.1 = l)).map (·.2)

theorem Example.lexemes_datum : ∀ (x : Example) (l : SpanLabel),
    (x.datum.spans.filter (_root_.HuddlestonPullum2002.Examples.label? · = some l)).filterMap _root_.HuddlestonPullum2002.Examples.lexeme? =
      x.lexemes l := by
  decide +kernel

end HuddlestonPullum2002.Examples
