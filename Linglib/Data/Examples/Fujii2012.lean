module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Fujii2012` — typed example data

Auto-generated from `Linglib/Data/Examples/Fujii2012.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Fujii2012.Examples`.
-/

@[expose] public section

namespace Fujii2012.Examples

def ex_10a : Datum :=
  { id := "fujii2012_10a"
    source := ⟨"fujii-2012", "(10a)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "karera-wa kantoku-ni [ec otagai-o naguri-aw-u koto]-o tikat-te hosikatta."
    glossedTokens := [("karera-wa", "they-Top"), ("kantoku-ni", "director-Dat"), ("otagai-o", "e.o.-Acc"), ("naguri-aw-u", "hit-Recip-Prs"), ("koto-o", "C-Acc"), ("tikat-te", "swear-Grnd"), ("hosikatta.", "wanted")]
    glossedWords := [⟨['k', 'a', 'r', 'e', 'r', 'a', '-', 'w', 'a'], ['t', 'h', 'e', 'y', '-', 'T', 'o', 'p'], [⟨['k', 'a', 'r', 'e', 'r', 'a'], ['t', 'h', 'e', 'y'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['k', 'a', 'n', 't', 'o', 'k', 'u', '-', 'n', 'i'], ['d', 'i', 'r', 'e', 'c', 't', 'o', 'r', '-', 'D', 'a', 't'], [⟨['k', 'a', 'n', 't', 'o', 'k', 'u'], ['d', 'i', 'r', 'e', 'c', 't', 'o', 'r'], none⟩, ⟨['n', 'i'], ['D', 'a', 't'], some '-'⟩]⟩, ⟨['o', 't', 'a', 'g', 'a', 'i', '-', 'o'], ['e', '.', 'o', '.', '-', 'A', 'c', 'c'], [⟨['o', 't', 'a', 'g', 'a', 'i'], ['e', '.', 'o', '.'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['n', 'a', 'g', 'u', 'r', 'i', '-', 'a', 'w', '-', 'u'], ['h', 'i', 't', '-', 'R', 'e', 'c', 'i', 'p', '-', 'P', 'r', 's'], [⟨['n', 'a', 'g', 'u', 'r', 'i'], ['h', 'i', 't'], none⟩, ⟨['a', 'w'], ['R', 'e', 'c', 'i', 'p'], some '-'⟩, ⟨['u'], ['P', 'r', 's'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['t', 'i', 'k', 'a', 't', '-', 't', 'e'], ['s', 'w', 'e', 'a', 'r', '-', 'G', 'r', 'n', 'd'], [⟨['t', 'i', 'k', 'a', 't'], ['s', 'w', 'e', 'a', 'r'], none⟩, ⟨['t', 'e'], ['G', 'r', 'n', 'd'], some '-'⟩]⟩, ⟨['h', 'o', 's', 'i', 'k', 'a', 't', 't', 'a', '.'], ['w', 'a', 'n', 't', 'e', 'd'], [⟨['h', 'o', 's', 'i', 'k', 'a', 't', 't', 'a'], ['w', 'a', 'n', 't', 'e', 'd'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨3, 1, "complement", none⟩, ⟨5, 1, "matrix", some "tikau"⟩]
    paperFeatures := [("diagnostic", "longDistance")] }

def ex_10b : Datum :=
  { id := "fujii2012_10b"
    source := ⟨"fujii-2012", "(10b)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "karera-wa kantoku-ni [ec otagai-o naguri-aw-u koto]-o kangae-te hosikatta."
    glossedTokens := [("karera-wa", "they-Top"), ("kantoku-ni", "director-Dat"), ("otagai-o", "e.o.-Acc"), ("naguri-aw-u", "hit-Recip-Prs"), ("koto-o", "C-Acc"), ("kangae-te", "think-Grnd"), ("hosikatta.", "wanted")]
    glossedWords := [⟨['k', 'a', 'r', 'e', 'r', 'a', '-', 'w', 'a'], ['t', 'h', 'e', 'y', '-', 'T', 'o', 'p'], [⟨['k', 'a', 'r', 'e', 'r', 'a'], ['t', 'h', 'e', 'y'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['k', 'a', 'n', 't', 'o', 'k', 'u', '-', 'n', 'i'], ['d', 'i', 'r', 'e', 'c', 't', 'o', 'r', '-', 'D', 'a', 't'], [⟨['k', 'a', 'n', 't', 'o', 'k', 'u'], ['d', 'i', 'r', 'e', 'c', 't', 'o', 'r'], none⟩, ⟨['n', 'i'], ['D', 'a', 't'], some '-'⟩]⟩, ⟨['o', 't', 'a', 'g', 'a', 'i', '-', 'o'], ['e', '.', 'o', '.', '-', 'A', 'c', 'c'], [⟨['o', 't', 'a', 'g', 'a', 'i'], ['e', '.', 'o', '.'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['n', 'a', 'g', 'u', 'r', 'i', '-', 'a', 'w', '-', 'u'], ['h', 'i', 't', '-', 'R', 'e', 'c', 'i', 'p', '-', 'P', 'r', 's'], [⟨['n', 'a', 'g', 'u', 'r', 'i'], ['h', 'i', 't'], none⟩, ⟨['a', 'w'], ['R', 'e', 'c', 'i', 'p'], some '-'⟩, ⟨['u'], ['P', 'r', 's'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['k', 'a', 'n', 'g', 'a', 'e', '-', 't', 'e'], ['t', 'h', 'i', 'n', 'k', '-', 'G', 'r', 'n', 'd'], [⟨['k', 'a', 'n', 'g', 'a', 'e'], ['t', 'h', 'i', 'n', 'k'], none⟩, ⟨['t', 'e'], ['G', 'r', 'n', 'd'], some '-'⟩]⟩, ⟨['h', 'o', 's', 'i', 'k', 'a', 't', 't', 'a', '.'], ['w', 'a', 'n', 't', 'e', 'd'], [⟨['h', 'o', 's', 'i', 'k', 'a', 't', 't', 'a'], ['w', 'a', 'n', 't', 'e', 'd'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨3, 1, "complement", none⟩, ⟨5, 1, "matrix", some "kangaeru"⟩]
    paperFeatures := [("diagnostic", "longDistance")] }

def ex_11a : Datum :=
  { id := "fujii2012_11a"
    source := ⟨"fujii-2012", "(11a)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "[Mary-no titioya]-wa [ec sono byooin-de syussansu-ru koto]-o tikatta."
    glossedTokens := [("Mary-no", "Mary-Gen"), ("titioya-wa", "father-Top"), ("sono", "that"), ("byooin-de", "hospital-in"), ("syussansu-ru", "give_birth-Prs"), ("koto-o", "C-Acc"), ("tikatta.", "swore")]
    glossedWords := [⟨['M', 'a', 'r', 'y', '-', 'n', 'o'], ['M', 'a', 'r', 'y', '-', 'G', 'e', 'n'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['n', 'o'], ['G', 'e', 'n'], some '-'⟩]⟩, ⟨['t', 'i', 't', 'i', 'o', 'y', 'a', '-', 'w', 'a'], ['f', 'a', 't', 'h', 'e', 'r', '-', 'T', 'o', 'p'], [⟨['t', 'i', 't', 'i', 'o', 'y', 'a'], ['f', 'a', 't', 'h', 'e', 'r'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['s', 'o', 'n', 'o'], ['t', 'h', 'a', 't'], [⟨['s', 'o', 'n', 'o'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['b', 'y', 'o', 'o', 'i', 'n', '-', 'd', 'e'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l', '-', 'i', 'n'], [⟨['b', 'y', 'o', 'o', 'i', 'n'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l'], none⟩, ⟨['d', 'e'], ['i', 'n'], some '-'⟩]⟩, ⟨['s', 'y', 'u', 's', 's', 'a', 'n', 's', 'u', '-', 'r', 'u'], ['g', 'i', 'v', 'e', '_', 'b', 'i', 'r', 't', 'h', '-', 'P', 'r', 's'], [⟨['s', 'y', 'u', 's', 's', 'a', 'n', 's', 'u'], ['g', 'i', 'v', 'e', '_', 'b', 'i', 'r', 't', 'h'], none⟩, ⟨['r', 'u'], ['P', 'r', 's'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['t', 'i', 'k', 'a', 't', 't', 'a', '.'], ['s', 'w', 'o', 'r', 'e'], [⟨['t', 'i', 'k', 'a', 't', 't', 'a'], ['s', 'w', 'o', 'r', 'e'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    spans := [⟨4, 1, "complement", none⟩, ⟨6, 1, "matrix", some "tikau"⟩]
    paperFeatures := [("diagnostic", "cCommand")] }

def ex_11b : Datum :=
  { id := "fujii2012_11b"
    source := ⟨"fujii-2012", "(11b)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "[Mary-no titioya]-wa [ec sono byooin-de syussansu-ru koto]-o kangaeta."
    glossedTokens := [("Mary-no", "Mary-Gen"), ("titioya-wa", "father-Top"), ("sono", "that"), ("byooin-de", "hospital-in"), ("syussansu-ru", "give_birth-Prs"), ("koto-o", "C-Acc"), ("kangaeta.", "thought")]
    glossedWords := [⟨['M', 'a', 'r', 'y', '-', 'n', 'o'], ['M', 'a', 'r', 'y', '-', 'G', 'e', 'n'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['n', 'o'], ['G', 'e', 'n'], some '-'⟩]⟩, ⟨['t', 'i', 't', 'i', 'o', 'y', 'a', '-', 'w', 'a'], ['f', 'a', 't', 'h', 'e', 'r', '-', 'T', 'o', 'p'], [⟨['t', 'i', 't', 'i', 'o', 'y', 'a'], ['f', 'a', 't', 'h', 'e', 'r'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['s', 'o', 'n', 'o'], ['t', 'h', 'a', 't'], [⟨['s', 'o', 'n', 'o'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['b', 'y', 'o', 'o', 'i', 'n', '-', 'd', 'e'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l', '-', 'i', 'n'], [⟨['b', 'y', 'o', 'o', 'i', 'n'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l'], none⟩, ⟨['d', 'e'], ['i', 'n'], some '-'⟩]⟩, ⟨['s', 'y', 'u', 's', 's', 'a', 'n', 's', 'u', '-', 'r', 'u'], ['g', 'i', 'v', 'e', '_', 'b', 'i', 'r', 't', 'h', '-', 'P', 'r', 's'], [⟨['s', 'y', 'u', 's', 's', 'a', 'n', 's', 'u'], ['g', 'i', 'v', 'e', '_', 'b', 'i', 'r', 't', 'h'], none⟩, ⟨['r', 'u'], ['P', 'r', 's'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['k', 'a', 'n', 'g', 'a', 'e', 't', 'a', '.'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['k', 'a', 'n', 'g', 'a', 'e', 't', 'a'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨4, 1, "complement", none⟩, ⟨6, 1, "matrix", some "kangaeru"⟩]
    paperFeatures := [("diagnostic", "cCommand")] }

def ex_14a : Datum :=
  { id := "fujii2012_14a"
    source := ⟨"fujii-2012", "(14a)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "karera-wa [kantoku-ni [ec otagai-o naguri-at-ta koto]-o kuyan-de hosikatta."
    glossedTokens := [("karera-wa", "they-Top"), ("kantoku-ni", "director-Dat"), ("otagai-o", "e.o.-Acc"), ("naguri-at-ta", "hit-Recip-Pst"), ("koto-o", "C-Acc"), ("kuyan-de", "swear-Grnd"), ("hosikatta.", "wanted")]
    glossedWords := [⟨['k', 'a', 'r', 'e', 'r', 'a', '-', 'w', 'a'], ['t', 'h', 'e', 'y', '-', 'T', 'o', 'p'], [⟨['k', 'a', 'r', 'e', 'r', 'a'], ['t', 'h', 'e', 'y'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['k', 'a', 'n', 't', 'o', 'k', 'u', '-', 'n', 'i'], ['d', 'i', 'r', 'e', 'c', 't', 'o', 'r', '-', 'D', 'a', 't'], [⟨['k', 'a', 'n', 't', 'o', 'k', 'u'], ['d', 'i', 'r', 'e', 'c', 't', 'o', 'r'], none⟩, ⟨['n', 'i'], ['D', 'a', 't'], some '-'⟩]⟩, ⟨['o', 't', 'a', 'g', 'a', 'i', '-', 'o'], ['e', '.', 'o', '.', '-', 'A', 'c', 'c'], [⟨['o', 't', 'a', 'g', 'a', 'i'], ['e', '.', 'o', '.'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['n', 'a', 'g', 'u', 'r', 'i', '-', 'a', 't', '-', 't', 'a'], ['h', 'i', 't', '-', 'R', 'e', 'c', 'i', 'p', '-', 'P', 's', 't'], [⟨['n', 'a', 'g', 'u', 'r', 'i'], ['h', 'i', 't'], none⟩, ⟨['a', 't'], ['R', 'e', 'c', 'i', 'p'], some '-'⟩, ⟨['t', 'a'], ['P', 's', 't'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['k', 'u', 'y', 'a', 'n', '-', 'd', 'e'], ['s', 'w', 'e', 'a', 'r', '-', 'G', 'r', 'n', 'd'], [⟨['k', 'u', 'y', 'a', 'n'], ['s', 'w', 'e', 'a', 'r'], none⟩, ⟨['d', 'e'], ['G', 'r', 'n', 'd'], some '-'⟩]⟩, ⟨['h', 'o', 's', 'i', 'k', 'a', 't', 't', 'a', '.'], ['w', 'a', 'n', 't', 'e', 'd'], [⟨['h', 'o', 's', 'i', 'k', 'a', 't', 't', 'a'], ['w', 'a', 'n', 't', 'e', 'd'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨3, 1, "complement", none⟩, ⟨5, 1, "matrix", some "kuyamu"⟩]
    paperFeatures := [("diagnostic", "longDistance")] }

def ex_14b : Datum :=
  { id := "fujii2012_14b"
    source := ⟨"fujii-2012", "(14b)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "karera-wa [kantoku-ni [ec otagai-o naguri-at-ta koto]-o kangae-te hosikatta."
    glossedTokens := [("karera-wa", "they-Top"), ("kantoku-ni", "director-Dat"), ("otagai-o", "e.o.-Acc"), ("naguri-at-ta", "hit-Recip-Pst"), ("koto-o", "C-Acc"), ("kangae-te", "think-Grnd"), ("hosikatta.", "wanted")]
    glossedWords := [⟨['k', 'a', 'r', 'e', 'r', 'a', '-', 'w', 'a'], ['t', 'h', 'e', 'y', '-', 'T', 'o', 'p'], [⟨['k', 'a', 'r', 'e', 'r', 'a'], ['t', 'h', 'e', 'y'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['k', 'a', 'n', 't', 'o', 'k', 'u', '-', 'n', 'i'], ['d', 'i', 'r', 'e', 'c', 't', 'o', 'r', '-', 'D', 'a', 't'], [⟨['k', 'a', 'n', 't', 'o', 'k', 'u'], ['d', 'i', 'r', 'e', 'c', 't', 'o', 'r'], none⟩, ⟨['n', 'i'], ['D', 'a', 't'], some '-'⟩]⟩, ⟨['o', 't', 'a', 'g', 'a', 'i', '-', 'o'], ['e', '.', 'o', '.', '-', 'A', 'c', 'c'], [⟨['o', 't', 'a', 'g', 'a', 'i'], ['e', '.', 'o', '.'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['n', 'a', 'g', 'u', 'r', 'i', '-', 'a', 't', '-', 't', 'a'], ['h', 'i', 't', '-', 'R', 'e', 'c', 'i', 'p', '-', 'P', 's', 't'], [⟨['n', 'a', 'g', 'u', 'r', 'i'], ['h', 'i', 't'], none⟩, ⟨['a', 't'], ['R', 'e', 'c', 'i', 'p'], some '-'⟩, ⟨['t', 'a'], ['P', 's', 't'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['k', 'a', 'n', 'g', 'a', 'e', '-', 't', 'e'], ['t', 'h', 'i', 'n', 'k', '-', 'G', 'r', 'n', 'd'], [⟨['k', 'a', 'n', 'g', 'a', 'e'], ['t', 'h', 'i', 'n', 'k'], none⟩, ⟨['t', 'e'], ['G', 'r', 'n', 'd'], some '-'⟩]⟩, ⟨['h', 'o', 's', 'i', 'k', 'a', 't', 't', 'a', '.'], ['w', 'a', 'n', 't', 'e', 'd'], [⟨['h', 'o', 's', 'i', 'k', 'a', 't', 't', 'a'], ['w', 'a', 'n', 't', 'e', 'd'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨3, 1, "complement", none⟩, ⟨5, 1, "matrix", some "kangaeru"⟩]
    paperFeatures := [("diagnostic", "longDistance")] }

def ex_15a : Datum :=
  { id := "fujii2012_15a"
    source := ⟨"fujii-2012", "(15a)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "[Mary-no titioya]-wa [ec sono byooin-de syussansi-ta koto]-o kuyanda."
    glossedTokens := [("Mary-no", "Mary-Gen"), ("titioya-wa", "father-Top"), ("sono", "that"), ("byooin-de", "hospital-in"), ("syussansi-ta", "give_birth-Pst"), ("koto-o", "C-Acc"), ("kuyanda.", "regretted")]
    glossedWords := [⟨['M', 'a', 'r', 'y', '-', 'n', 'o'], ['M', 'a', 'r', 'y', '-', 'G', 'e', 'n'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['n', 'o'], ['G', 'e', 'n'], some '-'⟩]⟩, ⟨['t', 'i', 't', 'i', 'o', 'y', 'a', '-', 'w', 'a'], ['f', 'a', 't', 'h', 'e', 'r', '-', 'T', 'o', 'p'], [⟨['t', 'i', 't', 'i', 'o', 'y', 'a'], ['f', 'a', 't', 'h', 'e', 'r'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['s', 'o', 'n', 'o'], ['t', 'h', 'a', 't'], [⟨['s', 'o', 'n', 'o'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['b', 'y', 'o', 'o', 'i', 'n', '-', 'd', 'e'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l', '-', 'i', 'n'], [⟨['b', 'y', 'o', 'o', 'i', 'n'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l'], none⟩, ⟨['d', 'e'], ['i', 'n'], some '-'⟩]⟩, ⟨['s', 'y', 'u', 's', 's', 'a', 'n', 's', 'i', '-', 't', 'a'], ['g', 'i', 'v', 'e', '_', 'b', 'i', 'r', 't', 'h', '-', 'P', 's', 't'], [⟨['s', 'y', 'u', 's', 's', 'a', 'n', 's', 'i'], ['g', 'i', 'v', 'e', '_', 'b', 'i', 'r', 't', 'h'], none⟩, ⟨['t', 'a'], ['P', 's', 't'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['k', 'u', 'y', 'a', 'n', 'd', 'a', '.'], ['r', 'e', 'g', 'r', 'e', 't', 't', 'e', 'd'], [⟨['k', 'u', 'y', 'a', 'n', 'd', 'a'], ['r', 'e', 'g', 'r', 'e', 't', 't', 'e', 'd'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    spans := [⟨4, 1, "complement", none⟩, ⟨6, 1, "matrix", some "kuyamu"⟩]
    paperFeatures := [("diagnostic", "cCommand")] }

def ex_15b : Datum :=
  { id := "fujii2012_15b"
    source := ⟨"fujii-2012", "(15b)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "[Mary-no titioya]-wa [ec sono byooin-de syussansi-ta koto]-o kangaeta."
    glossedTokens := [("Mary-no", "Mary-Gen"), ("titioya-wa", "father-Top"), ("sono", "that"), ("byooin-de", "hospital-in"), ("syussansi-ta", "give_birth-Pst"), ("koto-o", "C-Acc"), ("kangaeta.", "thought")]
    glossedWords := [⟨['M', 'a', 'r', 'y', '-', 'n', 'o'], ['M', 'a', 'r', 'y', '-', 'G', 'e', 'n'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['n', 'o'], ['G', 'e', 'n'], some '-'⟩]⟩, ⟨['t', 'i', 't', 'i', 'o', 'y', 'a', '-', 'w', 'a'], ['f', 'a', 't', 'h', 'e', 'r', '-', 'T', 'o', 'p'], [⟨['t', 'i', 't', 'i', 'o', 'y', 'a'], ['f', 'a', 't', 'h', 'e', 'r'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['s', 'o', 'n', 'o'], ['t', 'h', 'a', 't'], [⟨['s', 'o', 'n', 'o'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['b', 'y', 'o', 'o', 'i', 'n', '-', 'd', 'e'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l', '-', 'i', 'n'], [⟨['b', 'y', 'o', 'o', 'i', 'n'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l'], none⟩, ⟨['d', 'e'], ['i', 'n'], some '-'⟩]⟩, ⟨['s', 'y', 'u', 's', 's', 'a', 'n', 's', 'i', '-', 't', 'a'], ['g', 'i', 'v', 'e', '_', 'b', 'i', 'r', 't', 'h', '-', 'P', 's', 't'], [⟨['s', 'y', 'u', 's', 's', 'a', 'n', 's', 'i'], ['g', 'i', 'v', 'e', '_', 'b', 'i', 'r', 't', 'h'], none⟩, ⟨['t', 'a'], ['P', 's', 't'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['k', 'a', 'n', 'g', 'a', 'e', 't', 'a', '.'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['k', 'a', 'n', 'g', 'a', 'e', 't', 'a'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨4, 1, "complement", none⟩, ⟨6, 1, "matrix", some "kangaeru"⟩]
    paperFeatures := [("diagnostic", "cCommand")] }

def ex_19a : Datum :=
  { id := "fujii2012_19a"
    source := ⟨"fujii-2012", "(19a)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "Mari-wa issyookenmei hatarak-u koto-o kuyanda."
    glossedTokens := [("Mari-wa", "Mari-Top"), ("issyookenmei", "hard"), ("hatarak-u", "work-Prs"), ("koto-o", "C-Acc"), ("kuyanda.", "regretted")]
    glossedWords := [⟨['M', 'a', 'r', 'i', '-', 'w', 'a'], ['M', 'a', 'r', 'i', '-', 'T', 'o', 'p'], [⟨['M', 'a', 'r', 'i'], ['M', 'a', 'r', 'i'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['i', 's', 's', 'y', 'o', 'o', 'k', 'e', 'n', 'm', 'e', 'i'], ['h', 'a', 'r', 'd'], [⟨['i', 's', 's', 'y', 'o', 'o', 'k', 'e', 'n', 'm', 'e', 'i'], ['h', 'a', 'r', 'd'], none⟩]⟩, ⟨['h', 'a', 't', 'a', 'r', 'a', 'k', '-', 'u'], ['w', 'o', 'r', 'k', '-', 'P', 'r', 's'], [⟨['h', 'a', 't', 'a', 'r', 'a', 'k'], ['w', 'o', 'r', 'k'], none⟩, ⟨['u'], ['P', 'r', 's'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['k', 'u', 'y', 'a', 'n', 'd', 'a', '.'], ['r', 'e', 'g', 'r', 'e', 't', 't', 'e', 'd'], [⟨['k', 'u', 'y', 'a', 'n', 'd', 'a'], ['r', 'e', 'g', 'r', 'e', 't', 't', 'e', 'd'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨2, 1, "complement", none⟩, ⟨4, 1, "matrix", some "kuyamu"⟩]
    paperFeatures := [("diagnostic", "markerChoice")] }

def ex_19b : Datum :=
  { id := "fujii2012_19b"
    source := ⟨"fujii-2012", "(19b)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "Mari-wa issyookenmei hatarai-ta koto-o tikatta."
    glossedTokens := [("Mari-wa", "Mari-Top"), ("issyookenmei", "hard"), ("hatarai-ta", "work-Pst"), ("koto-o", "C-Acc"), ("tikatta.", "swore")]
    glossedWords := [⟨['M', 'a', 'r', 'i', '-', 'w', 'a'], ['M', 'a', 'r', 'i', '-', 'T', 'o', 'p'], [⟨['M', 'a', 'r', 'i'], ['M', 'a', 'r', 'i'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['i', 's', 's', 'y', 'o', 'o', 'k', 'e', 'n', 'm', 'e', 'i'], ['h', 'a', 'r', 'd'], [⟨['i', 's', 's', 'y', 'o', 'o', 'k', 'e', 'n', 'm', 'e', 'i'], ['h', 'a', 'r', 'd'], none⟩]⟩, ⟨['h', 'a', 't', 'a', 'r', 'a', 'i', '-', 't', 'a'], ['w', 'o', 'r', 'k', '-', 'P', 's', 't'], [⟨['h', 'a', 't', 'a', 'r', 'a', 'i'], ['w', 'o', 'r', 'k'], none⟩, ⟨['t', 'a'], ['P', 's', 't'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['t', 'i', 'k', 'a', 't', 't', 'a', '.'], ['s', 'w', 'o', 'r', 'e'], [⟨['t', 'i', 'k', 'a', 't', 't', 'a'], ['s', 'w', 'o', 'r', 'e'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨2, 1, "complement", none⟩, ⟨4, 1, "matrix", some "tikau"⟩]
    paperFeatures := [("diagnostic", "markerChoice")] }

def ex_20a : Datum :=
  { id := "fujii2012_20a"
    source := ⟨"fujii-2012", "(20a)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "Mari-wa asita hatarak-u koto-o kinoo tikatta."
    glossedTokens := [("Mari-wa", "Mari-Top"), ("asita", "tomorrow"), ("hatarak-u", "work-Prs"), ("koto-o", "C-Acc"), ("kinoo", "yesterday"), ("tikatta.", "swore")]
    glossedWords := [⟨['M', 'a', 'r', 'i', '-', 'w', 'a'], ['M', 'a', 'r', 'i', '-', 'T', 'o', 'p'], [⟨['M', 'a', 'r', 'i'], ['M', 'a', 'r', 'i'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['a', 's', 'i', 't', 'a'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['a', 's', 'i', 't', 'a'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩, ⟨['h', 'a', 't', 'a', 'r', 'a', 'k', '-', 'u'], ['w', 'o', 'r', 'k', '-', 'P', 'r', 's'], [⟨['h', 'a', 't', 'a', 'r', 'a', 'k'], ['w', 'o', 'r', 'k'], none⟩, ⟨['u'], ['P', 'r', 's'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['k', 'i', 'n', 'o', 'o'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['k', 'i', 'n', 'o', 'o'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['t', 'i', 'k', 'a', 't', 't', 'a', '.'], ['s', 'w', 'o', 'r', 'e'], [⟨['t', 'i', 'k', 'a', 't', 't', 'a'], ['s', 'w', 'o', 'r', 'e'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨2, 1, "complement", none⟩, ⟨5, 1, "matrix", some "tikau"⟩]
    paperFeatures := [("diagnostic", "tenseMismatch")] }

def ex_20b : Datum :=
  { id := "fujii2012_20b"
    source := ⟨"fujii-2012", "(20b)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "Mari-wa asita hatarak-u koto-o kinoo kangaeta."
    glossedTokens := [("Mari-wa", "Mari-Top"), ("asita", "tomorrow"), ("hatarak-u", "work-Prs"), ("koto-o", "C-Acc"), ("kinoo", "yesterday"), ("kangaeta.", "thought")]
    glossedWords := [⟨['M', 'a', 'r', 'i', '-', 'w', 'a'], ['M', 'a', 'r', 'i', '-', 'T', 'o', 'p'], [⟨['M', 'a', 'r', 'i'], ['M', 'a', 'r', 'i'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['a', 's', 'i', 't', 'a'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['a', 's', 'i', 't', 'a'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩, ⟨['h', 'a', 't', 'a', 'r', 'a', 'k', '-', 'u'], ['w', 'o', 'r', 'k', '-', 'P', 'r', 's'], [⟨['h', 'a', 't', 'a', 'r', 'a', 'k'], ['w', 'o', 'r', 'k'], none⟩, ⟨['u'], ['P', 'r', 's'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['k', 'i', 'n', 'o', 'o'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['k', 'i', 'n', 'o', 'o'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['k', 'a', 'n', 'g', 'a', 'e', 't', 'a', '.'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['k', 'a', 'n', 'g', 'a', 'e', 't', 'a'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨2, 1, "complement", none⟩, ⟨5, 1, "matrix", some "kangaeru"⟩]
    paperFeatures := [("diagnostic", "tenseMismatch")] }

def ex_21 : Datum :=
  { id := "fujii2012_21"
    source := ⟨"fujii-2012", "(21)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "Mari-wa kinoo hataraki-ta koto-o asu kuyam-u daroo."
    glossedTokens := [("Mari-wa", "Mari-Top"), ("kinoo", "tomorrow"), ("hataraki-ta", "work-Prs"), ("koto-o", "C-Acc"), ("asu", "yesterday"), ("kuyam-u", "regret-Prs"), ("daroo.", "will")]
    glossedWords := [⟨['M', 'a', 'r', 'i', '-', 'w', 'a'], ['M', 'a', 'r', 'i', '-', 'T', 'o', 'p'], [⟨['M', 'a', 'r', 'i'], ['M', 'a', 'r', 'i'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['k', 'i', 'n', 'o', 'o'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['k', 'i', 'n', 'o', 'o'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩, ⟨['h', 'a', 't', 'a', 'r', 'a', 'k', 'i', '-', 't', 'a'], ['w', 'o', 'r', 'k', '-', 'P', 'r', 's'], [⟨['h', 'a', 't', 'a', 'r', 'a', 'k', 'i'], ['w', 'o', 'r', 'k'], none⟩, ⟨['t', 'a'], ['P', 'r', 's'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['a', 's', 'u'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['a', 's', 'u'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['k', 'u', 'y', 'a', 'm', '-', 'u'], ['r', 'e', 'g', 'r', 'e', 't', '-', 'P', 'r', 's'], [⟨['k', 'u', 'y', 'a', 'm'], ['r', 'e', 'g', 'r', 'e', 't'], none⟩, ⟨['u'], ['P', 'r', 's'], some '-'⟩]⟩, ⟨['d', 'a', 'r', 'o', 'o', '.'], ['w', 'i', 'l', 'l'], [⟨['d', 'a', 'r', 'o', 'o'], ['w', 'i', 'l', 'l'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨2, 1, "complement", none⟩, ⟨5, 1, "matrix", some "kuyamu"⟩]
    paperFeatures := [("diagnostic", "tenseMismatch")] }

def ex_22a : Datum :=
  { id := "fujii2012_22a"
    source := ⟨"fujii-2012", "(22a)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "Mari-wa asita hatarak-u koto-o kinoo hazimeta."
    glossedTokens := [("Mari-wa", "Mari-Top"), ("asita", "tomorrow"), ("hatarak-u", "work-Prs"), ("koto-o", "C-Acc"), ("kinoo", "yesterday"), ("hazimeta.", "began")]
    glossedWords := [⟨['M', 'a', 'r', 'i', '-', 'w', 'a'], ['M', 'a', 'r', 'i', '-', 'T', 'o', 'p'], [⟨['M', 'a', 'r', 'i'], ['M', 'a', 'r', 'i'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['a', 's', 'i', 't', 'a'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['a', 's', 'i', 't', 'a'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩, ⟨['h', 'a', 't', 'a', 'r', 'a', 'k', '-', 'u'], ['w', 'o', 'r', 'k', '-', 'P', 'r', 's'], [⟨['h', 'a', 't', 'a', 'r', 'a', 'k'], ['w', 'o', 'r', 'k'], none⟩, ⟨['u'], ['P', 'r', 's'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['k', 'i', 'n', 'o', 'o'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['k', 'i', 'n', 'o', 'o'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['h', 'a', 'z', 'i', 'm', 'e', 't', 'a', '.'], ['b', 'e', 'g', 'a', 'n'], [⟨['h', 'a', 'z', 'i', 'm', 'e', 't', 'a'], ['b', 'e', 'g', 'a', 'n'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨2, 1, "complement", none⟩, ⟨5, 1, "matrix", some "hazimeru"⟩]
    paperFeatures := [("diagnostic", "tenseMismatch")] }

def ex_22b : Datum :=
  { id := "fujii2012_22b"
    source := ⟨"fujii-2012", "(22b)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "Mari-wa asita hatarak-u koto-o kinoo kessinsita."
    glossedTokens := [("Mari-wa", "Mari-Top"), ("asita", "tomorrow"), ("hatarak-u", "work-Prs"), ("koto-o", "C-Acc"), ("kinoo", "yesterday"), ("kessinsita.", "decided")]
    glossedWords := [⟨['M', 'a', 'r', 'i', '-', 'w', 'a'], ['M', 'a', 'r', 'i', '-', 'T', 'o', 'p'], [⟨['M', 'a', 'r', 'i'], ['M', 'a', 'r', 'i'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['a', 's', 'i', 't', 'a'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], [⟨['a', 's', 'i', 't', 'a'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩]⟩, ⟨['h', 'a', 't', 'a', 'r', 'a', 'k', '-', 'u'], ['w', 'o', 'r', 'k', '-', 'P', 'r', 's'], [⟨['h', 'a', 't', 'a', 'r', 'a', 'k'], ['w', 'o', 'r', 'k'], none⟩, ⟨['u'], ['P', 'r', 's'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['k', 'i', 'n', 'o', 'o'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['k', 'i', 'n', 'o', 'o'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['k', 'e', 's', 's', 'i', 'n', 's', 'i', 't', 'a', '.'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], [⟨['k', 'e', 's', 's', 'i', 'n', 's', 'i', 't', 'a'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨2, 1, "complement", none⟩, ⟨5, 1, "matrix", some "kessinsuru"⟩]
    paperFeatures := [("diagnostic", "tenseMismatch")] }

def ex_23a : Datum :=
  { id := "fujii2012_23a"
    source := ⟨"fujii-2012", "(23a)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "Mari-wa hatarak-u koto-o hazimeta."
    glossedTokens := [("Mari-wa", "Mari-Top"), ("hatarak-u", "work-Pst"), ("koto-o", "C-Acc"), ("hazimeta.", "began")]
    glossedWords := [⟨['M', 'a', 'r', 'i', '-', 'w', 'a'], ['M', 'a', 'r', 'i', '-', 'T', 'o', 'p'], [⟨['M', 'a', 'r', 'i'], ['M', 'a', 'r', 'i'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['h', 'a', 't', 'a', 'r', 'a', 'k', '-', 'u'], ['w', 'o', 'r', 'k', '-', 'P', 's', 't'], [⟨['h', 'a', 't', 'a', 'r', 'a', 'k'], ['w', 'o', 'r', 'k'], none⟩, ⟨['u'], ['P', 's', 't'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['h', 'a', 'z', 'i', 'm', 'e', 't', 'a', '.'], ['b', 'e', 'g', 'a', 'n'], [⟨['h', 'a', 'z', 'i', 'm', 'e', 't', 'a'], ['b', 'e', 'g', 'a', 'n'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "complement", none⟩, ⟨3, 1, "matrix", some "hazimeru"⟩]
    paperFeatures := [("diagnostic", "markerChoice")] }

def ex_23b : Datum :=
  { id := "fujii2012_23b"
    source := ⟨"fujii-2012", "(23b)"⟩
    reportedIn := none
    language := "nucl1643"
    primaryText := "Mari-wa hatarai-ta koto-o hazimeta."
    glossedTokens := [("Mari-wa", "Mari-Top"), ("hatarai-ta", "work-Pst"), ("koto-o", "C-Acc"), ("hazimeta.", "began")]
    glossedWords := [⟨['M', 'a', 'r', 'i', '-', 'w', 'a'], ['M', 'a', 'r', 'i', '-', 'T', 'o', 'p'], [⟨['M', 'a', 'r', 'i'], ['M', 'a', 'r', 'i'], none⟩, ⟨['w', 'a'], ['T', 'o', 'p'], some '-'⟩]⟩, ⟨['h', 'a', 't', 'a', 'r', 'a', 'i', '-', 't', 'a'], ['w', 'o', 'r', 'k', '-', 'P', 's', 't'], [⟨['h', 'a', 't', 'a', 'r', 'a', 'i'], ['w', 'o', 'r', 'k'], none⟩, ⟨['t', 'a'], ['P', 's', 't'], some '-'⟩]⟩, ⟨['k', 'o', 't', 'o', '-', 'o'], ['C', '-', 'A', 'c', 'c'], [⟨['k', 'o', 't', 'o'], ['C'], none⟩, ⟨['o'], ['A', 'c', 'c'], some '-'⟩]⟩, ⟨['h', 'a', 'z', 'i', 'm', 'e', 't', 'a', '.'], ['b', 'e', 'g', 'a', 'n'], [⟨['h', 'a', 'z', 'i', 'm', 'e', 't', 'a'], ['b', 'e', 'g', 'a', 'n'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "complement", none⟩, ⟨3, 1, "matrix", some "hazimeru"⟩]
    paperFeatures := [("diagnostic", "markerChoice")] }

def all : List Datum := [ex_10a, ex_10b, ex_11a, ex_11b, ex_14a, ex_14b, ex_15a, ex_15b, ex_19a, ex_19b, ex_20a, ex_20b, ex_21, ex_22a, ex_22b, ex_23a, ex_23b]

/-- What an example tests of the complement. -/
inductive Diagnostic where
  /-- markerChoice: whether the complement takes the tense marker it bears -/
  | markerChoice
  /-- tenseMismatch: whether the complement and the matrix clause take conflicting time adverbs -/
  | tenseMismatch
  /-- longDistance: whether the null subject is bound from outside the next clause up -/
  | longDistance
  /-- cCommand: whether the null subject takes an antecedent that does not c-command it -/
  | cCommand
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `diagnostic`. -/
def diagnostic (e : Datum) : Option Diagnostic :=
  e.parse? "diagnostic" [("markerChoice", .markerChoice), ("tenseMismatch", .tenseMismatch),
    ("longDistance", .longDistance), ("cCommand", .cCommand)]

/-- The labels of the spans the rows mark. -/
inductive SpanLabel where
  /-- complement: the predicate of the complement clause -/
  | complement
  /-- matrix: the predicate that selects the complement -/
  | matrix
  deriving DecidableEq, Repr, Fintype

/-- The label of a span, where it is a declared one. -/
def label? (p : Datum.Span) : Option SpanLabel :=
  List.lookup p.label [("complement", .complement), ("matrix", .matrix)]

/-- The predicates whose complements are tested. -/
inductive Lexeme where
  /-- tikau: tikau 'swear' -/
  | tikau
  /-- kuyamu: kuyamu 'regret' -/
  | kuyamu
  /-- kangaeru: kangaeru 'think, consider' -/
  | kangaeru
  /-- hazimeru: hazimeru 'begin' -/
  | hazimeru
  /-- kessinsuru: kessinsuru 'decide' -/
  | kessinsuru
  deriving DecidableEq, Repr, Fintype

/-- The lexeme a span is a form of, where it names a declared one. -/
def lexeme? (p : Datum.Span) : Option Lexeme :=
  p.lexeme.bind (List.lookup · [("tikau", .tikau), ("kuyamu", .kuyamu), ("kangaeru", .kangaeru), ("hazimeru", .hazimeru), ("kessinsuru", .kessinsuru)])

/-- The examples of the Japanese complements. -/
inductive Example where
  | ex_10a
  | ex_10b
  | ex_11a
  | ex_11b
  | ex_14a
  | ex_14b
  | ex_15a
  | ex_15b
  | ex_19a
  | ex_19b
  | ex_20a
  | ex_20b
  | ex_21
  | ex_22a
  | ex_22b
  | ex_23a
  | ex_23b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_10a, .ex_10b, .ex_11a, .ex_11b, .ex_14a, .ex_14b, .ex_15a, .ex_15b, .ex_19a, .ex_19b,
    .ex_20a, .ex_20b, .ex_21, .ex_22a, .ex_22b, .ex_23a, .ex_23b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_10a => _root_.Fujii2012.Examples.ex_10a
  | .ex_10b => _root_.Fujii2012.Examples.ex_10b
  | .ex_11a => _root_.Fujii2012.Examples.ex_11a
  | .ex_11b => _root_.Fujii2012.Examples.ex_11b
  | .ex_14a => _root_.Fujii2012.Examples.ex_14a
  | .ex_14b => _root_.Fujii2012.Examples.ex_14b
  | .ex_15a => _root_.Fujii2012.Examples.ex_15a
  | .ex_15b => _root_.Fujii2012.Examples.ex_15b
  | .ex_19a => _root_.Fujii2012.Examples.ex_19a
  | .ex_19b => _root_.Fujii2012.Examples.ex_19b
  | .ex_20a => _root_.Fujii2012.Examples.ex_20a
  | .ex_20b => _root_.Fujii2012.Examples.ex_20b
  | .ex_21 => _root_.Fujii2012.Examples.ex_21
  | .ex_22a => _root_.Fujii2012.Examples.ex_22a
  | .ex_22b => _root_.Fujii2012.Examples.ex_22b
  | .ex_23a => _root_.Fujii2012.Examples.ex_23a
  | .ex_23b => _root_.Fujii2012.Examples.ex_23b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Fujii2012.Examples.all := rfl

/-- The value the example records under `diagnostic`. -/
def Example.diagnostic : Example → Option Diagnostic
  | .ex_10a => some .longDistance
  | .ex_10b => some .longDistance
  | .ex_11a => some .cCommand
  | .ex_11b => some .cCommand
  | .ex_14a => some .longDistance
  | .ex_14b => some .longDistance
  | .ex_15a => some .cCommand
  | .ex_15b => some .cCommand
  | .ex_19a => some .markerChoice
  | .ex_19b => some .markerChoice
  | .ex_20a => some .tenseMismatch
  | .ex_20b => some .tenseMismatch
  | .ex_21 => some .tenseMismatch
  | .ex_22a => some .tenseMismatch
  | .ex_22b => some .tenseMismatch
  | .ex_23a => some .markerChoice
  | .ex_23b => some .markerChoice

theorem Example.diagnostic_datum :
    ∀ x : Example, _root_.Fujii2012.Examples.diagnostic x.datum = x.diagnostic := by
  decide +kernel

/-- The lexemes the spans of the example name, each with the span's label, in order. -/
def Example.labelledLexemes : Example → List (SpanLabel × Lexeme)
  | .ex_10a => [(.matrix, .tikau)]
  | .ex_10b => [(.matrix, .kangaeru)]
  | .ex_11a => [(.matrix, .tikau)]
  | .ex_11b => [(.matrix, .kangaeru)]
  | .ex_14a => [(.matrix, .kuyamu)]
  | .ex_14b => [(.matrix, .kangaeru)]
  | .ex_15a => [(.matrix, .kuyamu)]
  | .ex_15b => [(.matrix, .kangaeru)]
  | .ex_19a => [(.matrix, .kuyamu)]
  | .ex_19b => [(.matrix, .tikau)]
  | .ex_20a => [(.matrix, .tikau)]
  | .ex_20b => [(.matrix, .kangaeru)]
  | .ex_21 => [(.matrix, .kuyamu)]
  | .ex_22a => [(.matrix, .hazimeru)]
  | .ex_22b => [(.matrix, .kessinsuru)]
  | .ex_23a => [(.matrix, .hazimeru)]
  | .ex_23b => [(.matrix, .hazimeru)]

/-- The lexemes the spans of the example labelled `l` name, in order. -/
def Example.lexemes (x : Example) (l : SpanLabel) : List Lexeme :=
  (x.labelledLexemes.filter (·.1 = l)).map (·.2)

theorem Example.lexemes_datum : ∀ (x : Example) (l : SpanLabel),
    (x.datum.spans.filter (_root_.Fujii2012.Examples.label? · = some l)).filterMap _root_.Fujii2012.Examples.lexeme? =
      x.lexemes l := by
  decide +kernel

end Fujii2012.Examples
