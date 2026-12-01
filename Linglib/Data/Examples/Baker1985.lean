module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Baker1985` — typed example data

Auto-generated from `Linglib/Data/Examples/Baker1985.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Baker1985.Examples`.
-/

@[expose] public section

namespace Baker1985.Examples

def chamorro_15a : Datum :=
  { id := "baker1985_chamorro_15a"
    source := ⟨"gibson-1980", "(15a)"⟩
    reportedIn := some ⟨"baker-1985", "(15a)"⟩
    language := "cham1312"
    primaryText := "Man-dikiki'."
    glossedTokens := [("Man-dikiki'", "PL-small")]
    glossedWords := [⟨['M', 'a', 'n', '-', 'd', 'i', 'k', 'i', 'k', 'i', '\''], ['P', 'L', '-', 's', 'm', 'a', 'l', 'l'], [⟨['M', 'a', 'n'], ['P', 'L'], none⟩, ⟨['d', 'i', 'k', 'i', 'k', 'i', '\''], ['s', 'm', 'a', 'l', 'l'], some '-'⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "verb", none⟩]
    paperFeatures := [("valence", "intransitive"), ("agreesWith", "surface subject")] }

def chamorro_15b : Datum :=
  { id := "baker1985_chamorro_15b"
    source := ⟨"gibson-1980", "(15b)"⟩
    reportedIn := some ⟨"baker-1985", "(15b)"⟩
    language := "cham1312"
    primaryText := "Para#u#fan-s-in-aolak i famagu'un gi as tata-n-niha."
    glossedTokens := [("Para#u#fan-s-in-aolak", "IRR-3PL.SBJ-PL-PASS-spank"), ("i", "the"), ("famagu'un", "children"), ("gi as", "OBL"), ("tata-n-niha", "father-their")]
    glossedWords := [⟨['P', 'a', 'r', 'a', '#', 'u', '#', 'f', 'a', 'n', '-', 's', '-', 'i', 'n', '-', 'a', 'o', 'l', 'a', 'k'], ['I', 'R', 'R', '-', '3', 'P', 'L', '.', 'S', 'B', 'J', '-', 'P', 'L', '-', 'P', 'A', 'S', 'S', '-', 's', 'p', 'a', 'n', 'k'], []⟩, ⟨['i'], ['t', 'h', 'e'], [⟨['i'], ['t', 'h', 'e'], none⟩]⟩, ⟨['f', 'a', 'm', 'a', 'g', 'u', '\'', 'u', 'n'], ['c', 'h', 'i', 'l', 'd', 'r', 'e', 'n'], [⟨['f', 'a', 'm', 'a', 'g', 'u', '\'', 'u', 'n'], ['c', 'h', 'i', 'l', 'd', 'r', 'e', 'n'], none⟩]⟩, ⟨['g', 'i', ' ', 'a', 's'], ['O', 'B', 'L'], [⟨['g', 'i', ' ', 'a', 's'], ['O', 'B', 'L'], none⟩]⟩, ⟨['t', 'a', 't', 'a', '-', 'n', '-', 'n', 'i', 'h', 'a'], ['f', 'a', 't', 'h', 'e', 'r', '-', 't', 'h', 'e', 'i', 'r'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "verb", none⟩]
    paperFeatures := [("valence", "transitive"), ("agreesWith", "surface subject")] }

def chamorro_15c : Datum :=
  { id := "baker1985_chamorro_15c"
    source := ⟨"gibson-1980", "(15c)"⟩
    reportedIn := some ⟨"baker-1985", "(15c)"⟩
    language := "cham1312"
    primaryText := "Hu#na'-fan-otchu siha."
    glossedTokens := [("Hu#na'-fan-otchu", "1SG.SBJ-CAUS-PL-eat"), ("siha", "them")]
    glossedWords := [⟨['H', 'u', '#', 'n', 'a', '\'', '-', 'f', 'a', 'n', '-', 'o', 't', 'c', 'h', 'u'], ['1', 'S', 'G', '.', 'S', 'B', 'J', '-', 'C', 'A', 'U', 'S', '-', 'P', 'L', '-', 'e', 'a', 't'], [⟨['H', 'u'], ['1', 'S', 'G', '.', 'S', 'B', 'J'], none⟩, ⟨['n', 'a', '\''], ['C', 'A', 'U', 'S'], some '#'⟩, ⟨['f', 'a', 'n'], ['P', 'L'], some '-'⟩, ⟨['o', 't', 'c', 'h', 'u'], ['e', 'a', 't'], some '-'⟩]⟩, ⟨['s', 'i', 'h', 'a'], ['t', 'h', 'e', 'm'], [⟨['s', 'i', 'h', 'a'], ['t', 'h', 'e', 'm'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "verb", none⟩]
    paperFeatures := [("valence", "intransitive"), ("agreesWith", "semantic subject")] }

def chamorro_25 : Datum :=
  { id := "baker1985_chamorro_25"
    source := ⟨"gibson-1980", "(25)"⟩
    reportedIn := some ⟨"baker-1985", "(25)"⟩
    language := "cham1312"
    primaryText := "Hu#na'-fan-s-in-aolak i famagu'un gi as tata-n-niha."
    glossedTokens := [("Hu#na'-fan-s-in-aolak", "1SG.SBJ-CAUS-PL-PASS-spank"), ("i famagu'un", "children"), ("gi as", "OBL"), ("tata-n-niha", "father-their")]
    glossedWords := [⟨['H', 'u', '#', 'n', 'a', '\'', '-', 'f', 'a', 'n', '-', 's', '-', 'i', 'n', '-', 'a', 'o', 'l', 'a', 'k'], ['1', 'S', 'G', '.', 'S', 'B', 'J', '-', 'C', 'A', 'U', 'S', '-', 'P', 'L', '-', 'P', 'A', 'S', 'S', '-', 's', 'p', 'a', 'n', 'k'], []⟩, ⟨['i', ' ', 'f', 'a', 'm', 'a', 'g', 'u', '\'', 'u', 'n'], ['c', 'h', 'i', 'l', 'd', 'r', 'e', 'n'], [⟨['i', ' ', 'f', 'a', 'm', 'a', 'g', 'u', '\'', 'u', 'n'], ['c', 'h', 'i', 'l', 'd', 'r', 'e', 'n'], none⟩]⟩, ⟨['g', 'i', ' ', 'a', 's'], ['O', 'B', 'L'], [⟨['g', 'i', ' ', 'a', 's'], ['O', 'B', 'L'], none⟩]⟩, ⟨['t', 'a', 't', 'a', '-', 'n', '-', 'n', 'i', 'h', 'a'], ['f', 'a', 't', 'h', 'e', 'r', '-', 't', 'h', 'e', 'i', 'r'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "verb", none⟩]
    paperFeatures := [("valence", "transitive"), ("agreesWith", "intermediate subject")] }

def quechua_39a : Datum :=
  { id := "baker1985_quechua_39a"
    source := ⟨"muysken-1981", "(39a)"⟩
    reportedIn := some ⟨"baker-1985", "(39a)"⟩
    language := "quec1387"
    primaryText := "Maqa-naku-ya-chi-n."
    glossedTokens := [("Maqa-naku-ya-chi-n", "beat-RECP-DUR-CAUS-3SBJ")]
    glossedWords := [⟨['M', 'a', 'q', 'a', '-', 'n', 'a', 'k', 'u', '-', 'y', 'a', '-', 'c', 'h', 'i', '-', 'n'], ['b', 'e', 'a', 't', '-', 'R', 'E', 'C', 'P', '-', 'D', 'U', 'R', '-', 'C', 'A', 'U', 'S', '-', '3', 'S', 'B', 'J'], [⟨['M', 'a', 'q', 'a'], ['b', 'e', 'a', 't'], none⟩, ⟨['n', 'a', 'k', 'u'], ['R', 'E', 'C', 'P'], some '-'⟩, ⟨['y', 'a'], ['D', 'U', 'R'], some '-'⟩, ⟨['c', 'h', 'i'], ['C', 'A', 'U', 'S'], some '-'⟩, ⟨['n'], ['3', 'S', 'B', 'J'], some '-'⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "verb", none⟩]
    paperFeatures := [("valence", "transitive"), ("links", "agent-patient")] }

def quechua_39b : Datum :=
  { id := "baker1985_quechua_39b"
    source := ⟨"muysken-1981", "(39b)"⟩
    reportedIn := some ⟨"baker-1985", "(39b)"⟩
    language := "quec1387"
    primaryText := "Maqa-chi-naku-rka-n."
    glossedTokens := [("Maqa-chi-naku-rka-n", "beat-CAUS-RECP-PL-3SBJ")]
    glossedWords := [⟨['M', 'a', 'q', 'a', '-', 'c', 'h', 'i', '-', 'n', 'a', 'k', 'u', '-', 'r', 'k', 'a', '-', 'n'], ['b', 'e', 'a', 't', '-', 'C', 'A', 'U', 'S', '-', 'R', 'E', 'C', 'P', '-', 'P', 'L', '-', '3', 'S', 'B', 'J'], [⟨['M', 'a', 'q', 'a'], ['b', 'e', 'a', 't'], none⟩, ⟨['c', 'h', 'i'], ['C', 'A', 'U', 'S'], some '-'⟩, ⟨['n', 'a', 'k', 'u'], ['R', 'E', 'C', 'P'], some '-'⟩, ⟨['r', 'k', 'a'], ['P', 'L'], some '-'⟩, ⟨['n'], ['3', 'S', 'B', 'J'], some '-'⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "verb", none⟩]
    paperFeatures := [("valence", "transitive"), ("links", "causer-patient")] }

def bemba_49a : Datum :=
  { id := "baker1985_bemba_49a"
    source := ⟨"givon-1976", "(49a)"⟩
    reportedIn := some ⟨"baker-1985", "(49a)"⟩
    language := "bemb1257"
    primaryText := "Naa-mon-an-ya Mwape na Mutumba."
    glossedTokens := [("Naa-mon-an-ya", "1SG.SBJ.PST-see-RECP-CAUS"), ("Mwape", "Mwape"), ("na", "and"), ("Mutumba", "Mutumba")]
    glossedWords := [⟨['N', 'a', 'a', '-', 'm', 'o', 'n', '-', 'a', 'n', '-', 'y', 'a'], ['1', 'S', 'G', '.', 'S', 'B', 'J', '.', 'P', 'S', 'T', '-', 's', 'e', 'e', '-', 'R', 'E', 'C', 'P', '-', 'C', 'A', 'U', 'S'], [⟨['N', 'a', 'a'], ['1', 'S', 'G', '.', 'S', 'B', 'J', '.', 'P', 'S', 'T'], none⟩, ⟨['m', 'o', 'n'], ['s', 'e', 'e'], some '-'⟩, ⟨['a', 'n'], ['R', 'E', 'C', 'P'], some '-'⟩, ⟨['y', 'a'], ['C', 'A', 'U', 'S'], some '-'⟩]⟩, ⟨['M', 'w', 'a', 'p', 'e'], ['M', 'w', 'a', 'p', 'e'], [⟨['M', 'w', 'a', 'p', 'e'], ['M', 'w', 'a', 'p', 'e'], none⟩]⟩, ⟨['n', 'a'], ['a', 'n', 'd'], [⟨['n', 'a'], ['a', 'n', 'd'], none⟩]⟩, ⟨['M', 'u', 't', 'u', 'm', 'b', 'a'], ['M', 'u', 't', 'u', 'm', 'b', 'a'], [⟨['M', 'u', 't', 'u', 'm', 'b', 'a'], ['M', 'u', 't', 'u', 'm', 'b', 'a'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨0, 1, "verb", none⟩]
    paperFeatures := [("valence", "transitive"), ("links", "agent-patient")] }

def bemba_49b : Datum :=
  { id := "baker1985_bemba_49b"
    source := ⟨"givon-1976", "(49b)"⟩
    reportedIn := some ⟨"baker-1985", "(49b)"⟩
    language := "bemb1257"
    primaryText := "Mwape na Chilufya baa-mon-eshy-ana Mutumba."
    glossedTokens := [("Mwape", "Mwape"), ("na", "and"), ("Chilufya", "Chilufya"), ("baa-mon-eshy-ana", "3PL.SBJ-see-CAUS-RECP"), ("Mutumba", "Mutumba")]
    glossedWords := [⟨['M', 'w', 'a', 'p', 'e'], ['M', 'w', 'a', 'p', 'e'], [⟨['M', 'w', 'a', 'p', 'e'], ['M', 'w', 'a', 'p', 'e'], none⟩]⟩, ⟨['n', 'a'], ['a', 'n', 'd'], [⟨['n', 'a'], ['a', 'n', 'd'], none⟩]⟩, ⟨['C', 'h', 'i', 'l', 'u', 'f', 'y', 'a'], ['C', 'h', 'i', 'l', 'u', 'f', 'y', 'a'], [⟨['C', 'h', 'i', 'l', 'u', 'f', 'y', 'a'], ['C', 'h', 'i', 'l', 'u', 'f', 'y', 'a'], none⟩]⟩, ⟨['b', 'a', 'a', '-', 'm', 'o', 'n', '-', 'e', 's', 'h', 'y', '-', 'a', 'n', 'a'], ['3', 'P', 'L', '.', 'S', 'B', 'J', '-', 's', 'e', 'e', '-', 'C', 'A', 'U', 'S', '-', 'R', 'E', 'C', 'P'], [⟨['b', 'a', 'a'], ['3', 'P', 'L', '.', 'S', 'B', 'J'], none⟩, ⟨['m', 'o', 'n'], ['s', 'e', 'e'], some '-'⟩, ⟨['e', 's', 'h', 'y'], ['C', 'A', 'U', 'S'], some '-'⟩, ⟨['a', 'n', 'a'], ['R', 'E', 'C', 'P'], some '-'⟩]⟩, ⟨['M', 'u', 't', 'u', 'm', 'b', 'a'], ['M', 'u', 't', 'u', 'm', 'b', 'a'], [⟨['M', 'u', 't', 'u', 'm', 'b', 'a'], ['M', 'u', 't', 'u', 'm', 'b', 'a'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨3, 1, "verb", none⟩]
    paperFeatures := [("valence", "transitive"), ("links", "causer-agent")] }

def huichol_55 : Datum :=
  { id := "baker1985_huichol_55"
    source := ⟨"comrie-1982", "(55)"⟩
    reportedIn := some ⟨"baker-1985", "(55)"⟩
    language := "huic1243"
    primaryText := "Tiiri yi-nauka-ti nawazi me-puutinanai-ri-yeri."
    glossedTokens := [("Tiiri", "children"), ("yi-nauka-ti", "four-SBJ"), ("nawazi", "knife"), ("me-puutinanai-ri-yeri", "3PL.SBJ-buy-BEN-PASS")]
    glossedWords := [⟨['T', 'i', 'i', 'r', 'i'], ['c', 'h', 'i', 'l', 'd', 'r', 'e', 'n'], [⟨['T', 'i', 'i', 'r', 'i'], ['c', 'h', 'i', 'l', 'd', 'r', 'e', 'n'], none⟩]⟩, ⟨['y', 'i', '-', 'n', 'a', 'u', 'k', 'a', '-', 't', 'i'], ['f', 'o', 'u', 'r', '-', 'S', 'B', 'J'], []⟩, ⟨['n', 'a', 'w', 'a', 'z', 'i'], ['k', 'n', 'i', 'f', 'e'], [⟨['n', 'a', 'w', 'a', 'z', 'i'], ['k', 'n', 'i', 'f', 'e'], none⟩]⟩, ⟨['m', 'e', '-', 'p', 'u', 'u', 't', 'i', 'n', 'a', 'n', 'a', 'i', '-', 'r', 'i', '-', 'y', 'e', 'r', 'i'], ['3', 'P', 'L', '.', 'S', 'B', 'J', '-', 'b', 'u', 'y', '-', 'B', 'E', 'N', '-', 'P', 'A', 'S', 'S'], [⟨['m', 'e'], ['3', 'P', 'L', '.', 'S', 'B', 'J'], none⟩, ⟨['p', 'u', 'u', 't', 'i', 'n', 'a', 'n', 'a', 'i'], ['b', 'u', 'y'], some '-'⟩, ⟨['r', 'i'], ['B', 'E', 'N'], some '-'⟩, ⟨['y', 'e', 'r', 'i'], ['P', 'A', 'S', 'S'], some '-'⟩]⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨3, 1, "verb", none⟩]
    paperFeatures := [("valence", "transitive"), ("surfaceSubject", "applied object")] }

def chimwiini_56c : Datum :=
  { id := "baker1985_chimwiini_56c"
    source := ⟨"kisseberth-abasheikh-1977", "(56c)"⟩
    reportedIn := some ⟨"baker-1985", "(56c)"⟩
    language := "chim1312"
    primaryText := "Mwa:limu ∅-tet-el-el-a chibu:ku na Nu:ru."
    glossedTokens := [("Mwa:limu", "teacher"), ("∅-tet-el-el-a", "SP-bring-APPL-ASP-PASS"), ("chibu:ku", "book"), ("na", "by"), ("Nu:ru", "Nuru")]
    glossedWords := [⟨['M', 'w', 'a', ':', 'l', 'i', 'm', 'u'], ['t', 'e', 'a', 'c', 'h', 'e', 'r'], [⟨['M', 'w', 'a', 'l', 'i', 'm', 'u'], ['t', 'e', 'a', 'c', 'h', 'e', 'r'], none⟩]⟩, ⟨['∅', '-', 't', 'e', 't', '-', 'e', 'l', '-', 'e', 'l', '-', 'a'], ['S', 'P', '-', 'b', 'r', 'i', 'n', 'g', '-', 'A', 'P', 'P', 'L', '-', 'A', 'S', 'P', '-', 'P', 'A', 'S', 'S'], [⟨['∅'], ['S', 'P'], none⟩, ⟨['t', 'e', 't'], ['b', 'r', 'i', 'n', 'g'], some '-'⟩, ⟨['e', 'l'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['e', 'l'], ['A', 'S', 'P'], some '-'⟩, ⟨['a'], ['P', 'A', 'S', 'S'], some '-'⟩]⟩, ⟨['c', 'h', 'i', 'b', 'u', ':', 'k', 'u'], ['b', 'o', 'o', 'k'], [⟨['c', 'h', 'i', 'b', 'u', 'k', 'u'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['n', 'a'], ['b', 'y'], [⟨['n', 'a'], ['b', 'y'], none⟩]⟩, ⟨['N', 'u', ':', 'r', 'u'], ['N', 'u', 'r', 'u'], [⟨['N', 'u', 'r', 'u'], ['N', 'u', 'r', 'u'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "verb", none⟩]
    paperFeatures := [("valence", "transitive"), ("surfaceSubject", "applied object")] }

def chimwiini_56d : Datum :=
  { id := "baker1985_chimwiini_56d"
    source := ⟨"kisseberth-abasheikh-1977", "(56d)"⟩
    reportedIn := some ⟨"baker-1985", "(56d)"⟩
    language := "chim1312"
    primaryText := "Chibu:ku chi-tet-el-el-a mwa:limu na Nu:ru."
    glossedTokens := [("Chibu:ku", "book"), ("chi-tet-el-el-a", "SP-bring-APPL-ASP-PASS"), ("mwa:limu", "teacher"), ("na", "by"), ("Nu:ru", "Nuru")]
    glossedWords := [⟨['C', 'h', 'i', 'b', 'u', ':', 'k', 'u'], ['b', 'o', 'o', 'k'], [⟨['C', 'h', 'i', 'b', 'u', 'k', 'u'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['c', 'h', 'i', '-', 't', 'e', 't', '-', 'e', 'l', '-', 'e', 'l', '-', 'a'], ['S', 'P', '-', 'b', 'r', 'i', 'n', 'g', '-', 'A', 'P', 'P', 'L', '-', 'A', 'S', 'P', '-', 'P', 'A', 'S', 'S'], [⟨['c', 'h', 'i'], ['S', 'P'], none⟩, ⟨['t', 'e', 't'], ['b', 'r', 'i', 'n', 'g'], some '-'⟩, ⟨['e', 'l'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['e', 'l'], ['A', 'S', 'P'], some '-'⟩, ⟨['a'], ['P', 'A', 'S', 'S'], some '-'⟩]⟩, ⟨['m', 'w', 'a', ':', 'l', 'i', 'm', 'u'], ['t', 'e', 'a', 'c', 'h', 'e', 'r'], [⟨['m', 'w', 'a', 'l', 'i', 'm', 'u'], ['t', 'e', 'a', 'c', 'h', 'e', 'r'], none⟩]⟩, ⟨['n', 'a'], ['b', 'y'], [⟨['n', 'a'], ['b', 'y'], none⟩]⟩, ⟨['N', 'u', ':', 'r', 'u'], ['N', 'u', 'r', 'u'], [⟨['N', 'u', 'r', 'u'], ['N', 'u', 'r', 'u'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    spans := [⟨1, 1, "verb", none⟩]
    paperFeatures := [("valence", "transitive"), ("surfaceSubject", "patient")] }

def kinyarwanda_57c : Datum :=
  { id := "baker1985_kinyarwanda_57c"
    source := ⟨"kimenyi-1980", "(57c)"⟩
    reportedIn := some ⟨"baker-1985", "(57c)"⟩
    language := "kiny1244"
    primaryText := "Ikaramu i-ra-andik-iish-w-a ibaruwa n'umugabo."
    glossedTokens := [("Ikaramu", "pen"), ("i-ra-andik-iish-w-a", "SP-PRS-write-INSTR-PASS-ASP"), ("ibaruwa", "letter"), ("n'umugabo", "by-man")]
    glossedWords := [⟨['I', 'k', 'a', 'r', 'a', 'm', 'u'], ['p', 'e', 'n'], [⟨['I', 'k', 'a', 'r', 'a', 'm', 'u'], ['p', 'e', 'n'], none⟩]⟩, ⟨['i', '-', 'r', 'a', '-', 'a', 'n', 'd', 'i', 'k', '-', 'i', 'i', 's', 'h', '-', 'w', '-', 'a'], ['S', 'P', '-', 'P', 'R', 'S', '-', 'w', 'r', 'i', 't', 'e', '-', 'I', 'N', 'S', 'T', 'R', '-', 'P', 'A', 'S', 'S', '-', 'A', 'S', 'P'], [⟨['i'], ['S', 'P'], none⟩, ⟨['r', 'a'], ['P', 'R', 'S'], some '-'⟩, ⟨['a', 'n', 'd', 'i', 'k'], ['w', 'r', 'i', 't', 'e'], some '-'⟩, ⟨['i', 'i', 's', 'h'], ['I', 'N', 'S', 'T', 'R'], some '-'⟩, ⟨['w'], ['P', 'A', 'S', 'S'], some '-'⟩, ⟨['a'], ['A', 'S', 'P'], some '-'⟩]⟩, ⟨['i', 'b', 'a', 'r', 'u', 'w', 'a'], ['l', 'e', 't', 't', 'e', 'r'], [⟨['i', 'b', 'a', 'r', 'u', 'w', 'a'], ['l', 'e', 't', 't', 'e', 'r'], none⟩]⟩, ⟨['n', '\'', 'u', 'm', 'u', 'g', 'a', 'b', 'o'], ['b', 'y', '-', 'm', 'a', 'n'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "verb", none⟩]
    paperFeatures := [("valence", "transitive"), ("surfaceSubject", "applied object")] }

def kinyarwanda_57d : Datum :=
  { id := "baker1985_kinyarwanda_57d"
    source := ⟨"kimenyi-1980", "(57d)"⟩
    reportedIn := some ⟨"baker-1985", "(57d)"⟩
    language := "kiny1244"
    primaryText := "Ibaruwa i-ra-andik-iish-w-a ikaramu n'umugabo."
    glossedTokens := [("Ibaruwa", "letter"), ("i-ra-andik-iish-w-a", "SP-PRS-write-INSTR-PASS-ASP"), ("ikaramu", "pen"), ("n'umugabo", "by-man")]
    glossedWords := [⟨['I', 'b', 'a', 'r', 'u', 'w', 'a'], ['l', 'e', 't', 't', 'e', 'r'], [⟨['I', 'b', 'a', 'r', 'u', 'w', 'a'], ['l', 'e', 't', 't', 'e', 'r'], none⟩]⟩, ⟨['i', '-', 'r', 'a', '-', 'a', 'n', 'd', 'i', 'k', '-', 'i', 'i', 's', 'h', '-', 'w', '-', 'a'], ['S', 'P', '-', 'P', 'R', 'S', '-', 'w', 'r', 'i', 't', 'e', '-', 'I', 'N', 'S', 'T', 'R', '-', 'P', 'A', 'S', 'S', '-', 'A', 'S', 'P'], [⟨['i'], ['S', 'P'], none⟩, ⟨['r', 'a'], ['P', 'R', 'S'], some '-'⟩, ⟨['a', 'n', 'd', 'i', 'k'], ['w', 'r', 'i', 't', 'e'], some '-'⟩, ⟨['i', 'i', 's', 'h'], ['I', 'N', 'S', 'T', 'R'], some '-'⟩, ⟨['w'], ['P', 'A', 'S', 'S'], some '-'⟩, ⟨['a'], ['A', 'S', 'P'], some '-'⟩]⟩, ⟨['i', 'k', 'a', 'r', 'a', 'm', 'u'], ['p', 'e', 'n'], [⟨['i', 'k', 'a', 'r', 'a', 'm', 'u'], ['p', 'e', 'n'], none⟩]⟩, ⟨['n', '\'', 'u', 'm', 'u', 'g', 'a', 'b', 'o'], ['b', 'y', '-', 'm', 'a', 'n'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "verb", none⟩]
    paperFeatures := [("valence", "transitive"), ("surfaceSubject", "patient")] }

def kinyarwanda_58a : Datum :=
  { id := "baker1985_kinyarwanda_58a"
    source := ⟨"kimenyi-1980", "(58a)"⟩
    reportedIn := some ⟨"baker-1985", "(58a)"⟩
    language := "kiny1244"
    primaryText := "Umugabo y-a-haa-ye umugore igitabo."
    glossedTokens := [("Umugabo", "man"), ("y-a-haa-ye", "SP-PST-give-ASP"), ("umugore", "woman"), ("igitabo", "book")]
    glossedWords := [⟨['U', 'm', 'u', 'g', 'a', 'b', 'o'], ['m', 'a', 'n'], [⟨['U', 'm', 'u', 'g', 'a', 'b', 'o'], ['m', 'a', 'n'], none⟩]⟩, ⟨['y', '-', 'a', '-', 'h', 'a', 'a', '-', 'y', 'e'], ['S', 'P', '-', 'P', 'S', 'T', '-', 'g', 'i', 'v', 'e', '-', 'A', 'S', 'P'], [⟨['y'], ['S', 'P'], none⟩, ⟨['a'], ['P', 'S', 'T'], some '-'⟩, ⟨['h', 'a', 'a'], ['g', 'i', 'v', 'e'], some '-'⟩, ⟨['y', 'e'], ['A', 'S', 'P'], some '-'⟩]⟩, ⟨['u', 'm', 'u', 'g', 'o', 'r', 'e'], ['w', 'o', 'm', 'a', 'n'], [⟨['u', 'm', 'u', 'g', 'o', 'r', 'e'], ['w', 'o', 'm', 'a', 'n'], none⟩]⟩, ⟨['i', 'g', 'i', 't', 'a', 'b', 'o'], ['b', 'o', 'o', 'k'], [⟨['i', 'g', 'i', 't', 'a', 'b', 'o'], ['b', 'o', 'o', 'k'], none⟩]⟩]
    lgrConformance := some .morphemeAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "verb", none⟩]
    paperFeatures := [("valence", "ditransitive")] }

def kinyarwanda_58b : Datum :=
  { id := "baker1985_kinyarwanda_58b"
    source := ⟨"kimenyi-1980", "(58b)"⟩
    reportedIn := some ⟨"baker-1985", "(58b)"⟩
    language := "kiny1244"
    primaryText := "Igitabo cy-a-haa-w-e umugore n'umugabo."
    glossedTokens := [("Igitabo", "book"), ("cy-a-haa-w-e", "SP-PST-give-PASS-ASP"), ("umugore", "woman"), ("n'umugabo", "by-man")]
    glossedWords := [⟨['I', 'g', 'i', 't', 'a', 'b', 'o'], ['b', 'o', 'o', 'k'], [⟨['I', 'g', 'i', 't', 'a', 'b', 'o'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['c', 'y', '-', 'a', '-', 'h', 'a', 'a', '-', 'w', '-', 'e'], ['S', 'P', '-', 'P', 'S', 'T', '-', 'g', 'i', 'v', 'e', '-', 'P', 'A', 'S', 'S', '-', 'A', 'S', 'P'], [⟨['c', 'y'], ['S', 'P'], none⟩, ⟨['a'], ['P', 'S', 'T'], some '-'⟩, ⟨['h', 'a', 'a'], ['g', 'i', 'v', 'e'], some '-'⟩, ⟨['w'], ['P', 'A', 'S', 'S'], some '-'⟩, ⟨['e'], ['A', 'S', 'P'], some '-'⟩]⟩, ⟨['u', 'm', 'u', 'g', 'o', 'r', 'e'], ['w', 'o', 'm', 'a', 'n'], [⟨['u', 'm', 'u', 'g', 'o', 'r', 'e'], ['w', 'o', 'm', 'a', 'n'], none⟩]⟩, ⟨['n', '\'', 'u', 'm', 'u', 'g', 'a', 'b', 'o'], ['b', 'y', '-', 'm', 'a', 'n'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "verb", none⟩]
    paperFeatures := [("valence", "ditransitive"), ("surfaceSubject", "theme")] }

def kinyarwanda_58c : Datum :=
  { id := "baker1985_kinyarwanda_58c"
    source := ⟨"kimenyi-1980", "(58c)"⟩
    reportedIn := some ⟨"baker-1985", "(58c)"⟩
    language := "kiny1244"
    primaryText := "Umugore y-a-haa-w-e igitabo n'umugabo."
    glossedTokens := [("Umugore", "woman"), ("y-a-haa-w-e", "SP-PST-give-PASS-ASP"), ("igitabo", "book"), ("n'umugabo", "by-man")]
    glossedWords := [⟨['U', 'm', 'u', 'g', 'o', 'r', 'e'], ['w', 'o', 'm', 'a', 'n'], [⟨['U', 'm', 'u', 'g', 'o', 'r', 'e'], ['w', 'o', 'm', 'a', 'n'], none⟩]⟩, ⟨['y', '-', 'a', '-', 'h', 'a', 'a', '-', 'w', '-', 'e'], ['S', 'P', '-', 'P', 'S', 'T', '-', 'g', 'i', 'v', 'e', '-', 'P', 'A', 'S', 'S', '-', 'A', 'S', 'P'], [⟨['y'], ['S', 'P'], none⟩, ⟨['a'], ['P', 'S', 'T'], some '-'⟩, ⟨['h', 'a', 'a'], ['g', 'i', 'v', 'e'], some '-'⟩, ⟨['w'], ['P', 'A', 'S', 'S'], some '-'⟩, ⟨['e'], ['A', 'S', 'P'], some '-'⟩]⟩, ⟨['i', 'g', 'i', 't', 'a', 'b', 'o'], ['b', 'o', 'o', 'k'], [⟨['i', 'g', 'i', 't', 'a', 'b', 'o'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['n', '\'', 'u', 'm', 'u', 'g', 'a', 'b', 'o'], ['b', 'y', '-', 'm', 'a', 'n'], []⟩]
    lgrConformance := some .wordAligned
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    spans := [⟨1, 1, "verb", none⟩]
    paperFeatures := [("valence", "ditransitive"), ("surfaceSubject", "recipient")] }

def all : List Datum := [chamorro_15a, chamorro_15b, chamorro_15c, chamorro_25, quechua_39a, quechua_39b, bemba_49a, bemba_49b, huichol_55, chimwiini_56c, chimwiini_56d, kinyarwanda_57c, kinyarwanda_57d, kinyarwanda_58a, kinyarwanda_58b, kinyarwanda_58c]

/-- The valence of the verb root. -/
inductive Valence where
  /-- intransitive: a root with a subject only -/
  | intransitive
  /-- transitive: a root with a subject and an object -/
  | transitive
  /-- ditransitive: a root with a subject and two objects -/
  | ditransitive
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `valence`. -/
def valence (e : Datum) : Option Valence :=
  e.parse? "valence" [("intransitive", .intransitive), ("transitive", .transitive),
    ("ditransitive", .ditransitive)]

/-- The subject the verb agrees with. -/
inductive AgreementController where
  /-- surface subject: the surface subject -/
  | surface
  /-- semantic subject: the semantic subject -/
  | semantic
  /-- intermediate subject: the subject at an intermediate stage -/
  | intermediate
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `agreesWith`. -/
def agreementController (e : Datum) : Option AgreementController :=
  e.parse? "agreesWith" [("surface subject", .surface), ("semantic subject", .semantic),
    ("intermediate subject", .intermediate)]

/-- The pair of arguments a reciprocal or reflexive links. -/
inductive Links where
  /-- agent-patient: agent and patient -/
  | agentPatient
  /-- causer-patient: causer and patient -/
  | causerPatient
  /-- causer-agent: causer and agent -/
  | causerAgent
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `links`. -/
def links (e : Datum) : Option Links :=
  e.parse? "links" [("agent-patient", .agentPatient), ("causer-patient", .causerPatient),
    ("causer-agent", .causerAgent)]

/-- The argument that is the surface subject of a passive. -/
inductive SurfaceSubject where
  /-- applied object: the applied object -/
  | appliedObject
  /-- patient: the patient -/
  | patient
  /-- recipient: the recipient of a verb of giving -/
  | recipient
  /-- theme: the theme of a verb of giving -/
  | theme
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `surfaceSubject`. -/
def surfaceSubject (e : Datum) : Option SurfaceSubject :=
  e.parse? "surfaceSubject" [("applied object", .appliedObject), ("patient", .patient), ("recipient", .recipient),
    ("theme", .theme)]

/-- The labels of the spans the rows mark. -/
inductive SpanLabel where
  /-- verb: the verb whose morphology the row shows -/
  | verb
  deriving DecidableEq, Repr, Fintype

/-- The label of a span, where it is a declared one. -/
def label? (p : Datum.Span) : Option SpanLabel :=
  List.lookup p.label [("verb", .verb)]

/-- The boundaries the paper's notation marks within a word. -/
inductive Boundary where
  /-- `-`: before or after an affix -/
  | affix
  /-- `#`: after a Chamorro mood or subject agreement element, which the paper writes with # and glosses as a separate morph -/
  | hash
  deriving DecidableEq, Repr, Fintype

/-- The boundary before a morpheme, by the symbol the source writes there. -/
def boundary? (m : GlossedMorpheme) : Option Boundary :=
  m.sep.bind (List.lookup · [('-', .affix), ('#', .hash)])

/-- The examples of the file. -/
inductive Example where
  | chamorro_15a
  | chamorro_15b
  | chamorro_15c
  | chamorro_25
  | quechua_39a
  | quechua_39b
  | bemba_49a
  | bemba_49b
  | huichol_55
  | chimwiini_56c
  | chimwiini_56d
  | kinyarwanda_57c
  | kinyarwanda_57d
  | kinyarwanda_58a
  | kinyarwanda_58b
  | kinyarwanda_58c
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.chamorro_15a, .chamorro_15b, .chamorro_15c, .chamorro_25, .quechua_39a, .quechua_39b,
    .bemba_49a, .bemba_49b, .huichol_55, .chimwiini_56c, .chimwiini_56d, .kinyarwanda_57c,
    .kinyarwanda_57d, .kinyarwanda_58a, .kinyarwanda_58b, .kinyarwanda_58c]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .chamorro_15a => _root_.Baker1985.Examples.chamorro_15a
  | .chamorro_15b => _root_.Baker1985.Examples.chamorro_15b
  | .chamorro_15c => _root_.Baker1985.Examples.chamorro_15c
  | .chamorro_25 => _root_.Baker1985.Examples.chamorro_25
  | .quechua_39a => _root_.Baker1985.Examples.quechua_39a
  | .quechua_39b => _root_.Baker1985.Examples.quechua_39b
  | .bemba_49a => _root_.Baker1985.Examples.bemba_49a
  | .bemba_49b => _root_.Baker1985.Examples.bemba_49b
  | .huichol_55 => _root_.Baker1985.Examples.huichol_55
  | .chimwiini_56c => _root_.Baker1985.Examples.chimwiini_56c
  | .chimwiini_56d => _root_.Baker1985.Examples.chimwiini_56d
  | .kinyarwanda_57c => _root_.Baker1985.Examples.kinyarwanda_57c
  | .kinyarwanda_57d => _root_.Baker1985.Examples.kinyarwanda_57d
  | .kinyarwanda_58a => _root_.Baker1985.Examples.kinyarwanda_58a
  | .kinyarwanda_58b => _root_.Baker1985.Examples.kinyarwanda_58b
  | .kinyarwanda_58c => _root_.Baker1985.Examples.kinyarwanda_58c

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Baker1985.Examples.all := rfl

/-- The value the example records under `valence`. -/
def Example.valence : Example → Option Valence
  | .chamorro_15a => some .intransitive
  | .chamorro_15b => some .transitive
  | .chamorro_15c => some .intransitive
  | .chamorro_25 => some .transitive
  | .quechua_39a => some .transitive
  | .quechua_39b => some .transitive
  | .bemba_49a => some .transitive
  | .bemba_49b => some .transitive
  | .huichol_55 => some .transitive
  | .chimwiini_56c => some .transitive
  | .chimwiini_56d => some .transitive
  | .kinyarwanda_57c => some .transitive
  | .kinyarwanda_57d => some .transitive
  | .kinyarwanda_58a => some .ditransitive
  | .kinyarwanda_58b => some .ditransitive
  | .kinyarwanda_58c => some .ditransitive

theorem Example.valence_datum :
    ∀ x : Example, _root_.Baker1985.Examples.valence x.datum = x.valence := by
  decide +kernel

/-- The value the example records under `agreesWith`. -/
def Example.agreementController : Example → Option AgreementController
  | .chamorro_15a => some .surface
  | .chamorro_15b => some .surface
  | .chamorro_15c => some .semantic
  | .chamorro_25 => some .intermediate
  | .quechua_39a => none
  | .quechua_39b => none
  | .bemba_49a => none
  | .bemba_49b => none
  | .huichol_55 => none
  | .chimwiini_56c => none
  | .chimwiini_56d => none
  | .kinyarwanda_57c => none
  | .kinyarwanda_57d => none
  | .kinyarwanda_58a => none
  | .kinyarwanda_58b => none
  | .kinyarwanda_58c => none

theorem Example.agreementController_datum :
    ∀ x : Example, _root_.Baker1985.Examples.agreementController x.datum = x.agreementController := by
  decide +kernel

/-- The value the example records under `links`. -/
def Example.links : Example → Option Links
  | .chamorro_15a => none
  | .chamorro_15b => none
  | .chamorro_15c => none
  | .chamorro_25 => none
  | .quechua_39a => some .agentPatient
  | .quechua_39b => some .causerPatient
  | .bemba_49a => some .agentPatient
  | .bemba_49b => some .causerAgent
  | .huichol_55 => none
  | .chimwiini_56c => none
  | .chimwiini_56d => none
  | .kinyarwanda_57c => none
  | .kinyarwanda_57d => none
  | .kinyarwanda_58a => none
  | .kinyarwanda_58b => none
  | .kinyarwanda_58c => none

theorem Example.links_datum :
    ∀ x : Example, _root_.Baker1985.Examples.links x.datum = x.links := by
  decide +kernel

/-- The value the example records under `surfaceSubject`. -/
def Example.surfaceSubject : Example → Option SurfaceSubject
  | .chamorro_15a => none
  | .chamorro_15b => none
  | .chamorro_15c => none
  | .chamorro_25 => none
  | .quechua_39a => none
  | .quechua_39b => none
  | .bemba_49a => none
  | .bemba_49b => none
  | .huichol_55 => some .appliedObject
  | .chimwiini_56c => some .appliedObject
  | .chimwiini_56d => some .patient
  | .kinyarwanda_57c => some .appliedObject
  | .kinyarwanda_57d => some .patient
  | .kinyarwanda_58a => none
  | .kinyarwanda_58b => some .theme
  | .kinyarwanda_58c => some .recipient

theorem Example.surfaceSubject_datum :
    ∀ x : Example, _root_.Baker1985.Examples.surfaceSubject x.datum = x.surfaceSubject := by
  decide +kernel

end Baker1985.Examples
