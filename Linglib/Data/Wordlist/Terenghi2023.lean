module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Terenghi2023`: word forms

Auto-generated from `Linglib/Data/Wordlist/Terenghi2023.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Terenghi2023.Wordlist`.
-/

@[expose] public section

namespace Terenghi2023.Wordlist

open CLDF.Wordlist

/-- The values of `Term` the source distinguishes. -/
inductive Term where
  /-- The first term, speaker-related, `DEM.1` in the source. -/
  | dem1
  /-- The second term, hearer-related, `DEM.2` in the source. -/
  | dem2
  /-- The third term, `DEM.3` in the source. -/
  | dem3
  /-- The term of the area related to the discourse participants, `Local` in the source. -/
  | local
  /-- The term of the area not related to the discourse participants, `Non-local` in the source. -/
  | nonLocal
  deriving DecidableEq, Repr

/-- The values of `Subdivision` the source distinguishes. -/
inductive Subdivision where
  /-- The nearest degree of distance, `Nearest` in the source. -/
  | nearest
  /-- The nearer degree of distance, `Nearer` in the source. -/
  | nearer
  /-- The near degree of distance, `Near` in the source. -/
  | near
  /-- The term without a reinforcer, `Unmarked` in the source. -/
  | unmarked
  /-- Speaker-related, with the reinforcer aqui, `S-centred` in the source. -/
  | speakerCentred
  /-- Hearer-related, with the reinforcer aí, `A-centred` in the source. -/
  | addresseeCentred
  /-- Proximal, with the reinforcer ali, `Proximal` in the source. -/
  | proximal
  /-- Distal, with the reinforcer lá, `Distal` in the source. -/
  | distal
  /-- Contact with the participant, `+` in the source. -/
  | contact
  deriving DecidableEq, Repr

/-- The features of a cell: its Universal Dependencies features and the features UD lacks. -/
structure Features extends UD.MorphFeatures where
  /-- The `Term` feature. -/
  term : Flat Term := ⊥
  /-- The `Subdivision` feature. -/
  subdivision : Flat Subdivision := ⊥
  deriving DecidableEq, Repr

/-- The cells of the source's tables. -/
inductive Cell where
  /-- The DEM.1, nearest cell, `PronType=Dem|Term=DEM.1|Subdivision=Nearest`. -/
  | dem1_nearest
  /-- The DEM.2, nearest cell, `PronType=Dem|Term=DEM.2|Subdivision=Nearest`. -/
  | dem2_nearest
  /-- The DEM.3, nearest cell, `PronType=Dem|Term=DEM.3|Subdivision=Nearest`. -/
  | dem3_nearest
  /-- The DEM.1, nearer cell, `PronType=Dem|Term=DEM.1|Subdivision=Nearer`. -/
  | dem1_nearer
  /-- The DEM.2, nearer cell, `PronType=Dem|Term=DEM.2|Subdivision=Nearer`. -/
  | dem2_nearer
  /-- The DEM.3, nearer cell, `PronType=Dem|Term=DEM.3|Subdivision=Nearer`. -/
  | dem3_nearer
  /-- The DEM.1, near cell, `PronType=Dem|Term=DEM.1|Subdivision=Near`. -/
  | dem1_near
  /-- The DEM.2, near cell, `PronType=Dem|Term=DEM.2|Subdivision=Near`. -/
  | dem2_near
  /-- The DEM.3, near cell, `PronType=Dem|Term=DEM.3|Subdivision=Near`. -/
  | dem3_near
  /-- The Local, Unmarked cell, `PronType=Dem|Term=Local|Subdivision=Unmarked`. -/
  | local_unmarked
  /-- The Local, S-centred cell, `PronType=Dem|Term=Local|Subdivision=S-centred`. -/
  | local_speakerCentred
  /-- The Local, A-centred cell, `PronType=Dem|Term=Local|Subdivision=A-centred`. -/
  | local_addresseeCentred
  /-- The Non-local, Unmarked cell, `PronType=Dem|Term=Non-local|Subdivision=Unmarked`. -/
  | nonLocal_unmarked
  /-- The Non-local, Proximal cell, `PronType=Dem|Term=Non-local|Subdivision=Proximal`. -/
  | nonLocal_proximal
  /-- The Non-local, Distal cell, `PronType=Dem|Term=Non-local|Subdivision=Distal`. -/
  | nonLocal_distal
  /-- The DEM.1+ cell, `PronType=Dem|Term=DEM.1|Subdivision=+`. -/
  | dem1_contact
  /-- The DEM.1 cell, `PronType=Dem|Term=DEM.1`. -/
  | dem1
  /-- The DEM.2+ cell, `PronType=Dem|Term=DEM.2|Subdivision=+`. -/
  | dem2_contact
  /-- The DEM.2 cell, `PronType=Dem|Term=DEM.2`. -/
  | dem2
  /-- The DEM.3 cell, `PronType=Dem|Term=DEM.3`. -/
  | dem3
  deriving DecidableEq, Repr, Fintype

/-- The features of each cell. -/
def Cell.features : Cell → Features
  | .dem1_nearest =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.dem1, subdivision := ↑Subdivision.nearest }
  | .dem2_nearest =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.dem2, subdivision := ↑Subdivision.nearest }
  | .dem3_nearest =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.dem3, subdivision := ↑Subdivision.nearest }
  | .dem1_nearer =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.dem1, subdivision := ↑Subdivision.nearer }
  | .dem2_nearer =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.dem2, subdivision := ↑Subdivision.nearer }
  | .dem3_nearer =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.dem3, subdivision := ↑Subdivision.nearer }
  | .dem1_near =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.dem1, subdivision := ↑Subdivision.near }
  | .dem2_near =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.dem2, subdivision := ↑Subdivision.near }
  | .dem3_near =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.dem3, subdivision := ↑Subdivision.near }
  | .local_unmarked =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.local, subdivision := ↑Subdivision.unmarked }
  | .local_speakerCentred =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.local,
      subdivision := ↑Subdivision.speakerCentred }
  | .local_addresseeCentred =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.local,
      subdivision := ↑Subdivision.addresseeCentred }
  | .nonLocal_unmarked =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.nonLocal, subdivision := ↑Subdivision.unmarked }
  | .nonLocal_proximal =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.nonLocal, subdivision := ↑Subdivision.proximal }
  | .nonLocal_distal =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.nonLocal, subdivision := ↑Subdivision.distal }
  | .dem1_contact =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.dem1, subdivision := ↑Subdivision.contact }
  | .dem1 => { pronType := ↑UD.PronType.Dem, term := ↑Term.dem1 }
  | .dem2_contact =>
    { pronType := ↑UD.PronType.Dem, term := ↑Term.dem2, subdivision := ↑Subdivision.contact }
  | .dem2 => { pronType := ↑UD.PronType.Dem, term := ↑Term.dem2 }
  | .dem3 => { pronType := ↑UD.PronType.Dem, term := ↑Term.dem3 }

/-- The cells, in the order of the data. -/
def Cell.all : List Cell := [.dem1_nearest, .dem2_nearest, .dem3_nearest, .dem1_nearer,
  .dem2_nearer, .dem3_nearer, .dem1_near, .dem2_near, .dem3_near, .local_unmarked,
  .local_speakerCentred, .local_addresseeCentred, .nonLocal_unmarked, .nonLocal_proximal,
  .nonLocal_distal, .dem1_contact, .dem1, .dem2_contact, .dem2, .dem3]

def Lexemes.dem_mundari : CLDF.Wordlist.Lexeme :=
  { id := "dem_mundari", languageId := "mund1320", parameterId := "demonstrative", label := "ni" }

def Lexemes.dem_portuguese : CLDF.Wordlist.Lexeme :=
  { id := "dem_portuguese", languageId := "braz1246", parameterId := "demonstrative",
    label := "esse" }

def Lexemes.dem_satawal : CLDF.Wordlist.Lexeme :=
  { id := "dem_satawal", languageId := "sata1237", parameterId := "demonstrative",
    label := "minne" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | dem_mundari
  | dem_portuguese
  | dem_satawal
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .dem_mundari => Lexemes.dem_mundari
  | .dem_portuguese => Lexemes.dem_portuguese
  | .dem_satawal => Lexemes.dem_satawal

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.dem_mundari, .dem_portuguese, .dem_satawal]

def mundari_ni : Form Cell :=
  { id := "terenghi2023_mundari_ni"
    lexeme := Lexemes.dem_mundari
    cell := .dem1_nearest
    form := "ni"
    source := [
      ⟨"terenghi-2023", "(19)"⟩
    ] }

def mundari_in : Form Cell :=
  { id := "terenghi2023_mundari_in"
    lexeme := Lexemes.dem_mundari
    cell := .dem2_nearest
    form := "in"
    source := [
      ⟨"terenghi-2023", "(19)"⟩
    ] }

def mundari_hin : Form Cell :=
  { id := "terenghi2023_mundari_hin"
    lexeme := Lexemes.dem_mundari
    cell := .dem3_nearest
    form := "hin"
    source := [
      ⟨"terenghi-2023", "(19)"⟩
    ] }

def mundari_ne : Form Cell :=
  { id := "terenghi2023_mundari_ne"
    lexeme := Lexemes.dem_mundari
    cell := .dem1_nearer
    form := "ne"
    source := [
      ⟨"terenghi-2023", "(19)"⟩
    ] }

def mundari_en : Form Cell :=
  { id := "terenghi2023_mundari_en"
    lexeme := Lexemes.dem_mundari
    cell := .dem2_nearer
    form := "en"
    source := [
      ⟨"terenghi-2023", "(19)"⟩
    ] }

def mundari_hen : Form Cell :=
  { id := "terenghi2023_mundari_hen"
    lexeme := Lexemes.dem_mundari
    cell := .dem3_nearer
    form := "hen"
    source := [
      ⟨"terenghi-2023", "(19)"⟩
    ] }

def mundari_na : Form Cell :=
  { id := "terenghi2023_mundari_na"
    lexeme := Lexemes.dem_mundari
    cell := .dem1_near
    form := "na"
    source := [
      ⟨"terenghi-2023", "(19)"⟩
    ] }

def mundari_an : Form Cell :=
  { id := "terenghi2023_mundari_an"
    lexeme := Lexemes.dem_mundari
    cell := .dem2_near
    form := "an"
    source := [
      ⟨"terenghi-2023", "(19)"⟩
    ] }

def mundari_han : Form Cell :=
  { id := "terenghi2023_mundari_han"
    lexeme := Lexemes.dem_mundari
    cell := .dem3_near
    form := "han"
    source := [
      ⟨"terenghi-2023", "(19)"⟩
    ] }

def portuguese_esse : Form Cell :=
  { id := "terenghi2023_portuguese_esse"
    lexeme := Lexemes.dem_portuguese
    cell := .local_unmarked
    form := "esse"
    source := [
      ⟨"terenghi-2023", "(3)"⟩
    ] }

def portuguese_esse_aqui : Form Cell :=
  { id := "terenghi2023_portuguese_esse_aqui"
    lexeme := Lexemes.dem_portuguese
    cell := .local_speakerCentred
    form := "esse aqui"
    source := [
      ⟨"terenghi-2023", "(3)"⟩
    ] }

def portuguese_esse_ai : Form Cell :=
  { id := "terenghi2023_portuguese_esse_ai"
    lexeme := Lexemes.dem_portuguese
    cell := .local_addresseeCentred
    form := "esse aí"
    source := [
      ⟨"terenghi-2023", "(3)"⟩
    ] }

def portuguese_aquele : Form Cell :=
  { id := "terenghi2023_portuguese_aquele"
    lexeme := Lexemes.dem_portuguese
    cell := .nonLocal_unmarked
    form := "aquele"
    source := [
      ⟨"terenghi-2023", "(3)"⟩
    ] }

def portuguese_aquele_ali : Form Cell :=
  { id := "terenghi2023_portuguese_aquele_ali"
    lexeme := Lexemes.dem_portuguese
    cell := .nonLocal_proximal
    form := "aquele ali"
    source := [
      ⟨"terenghi-2023", "(3)"⟩
    ] }

def portuguese_aquele_la : Form Cell :=
  { id := "terenghi2023_portuguese_aquele_la"
    lexeme := Lexemes.dem_portuguese
    cell := .nonLocal_distal
    form := "aquele lá"
    source := [
      ⟨"terenghi-2023", "(3)"⟩
    ] }

def satawal_minne : Form Cell :=
  { id := "terenghi2023_satawal_minne"
    lexeme := Lexemes.dem_satawal
    cell := .dem1_contact
    form := "minne"
    source := [
      ⟨"terenghi-2023", "(7)"⟩
    ] }

def satawal_minnen : Form Cell :=
  { id := "terenghi2023_satawal_minnen"
    lexeme := Lexemes.dem_satawal
    cell := .dem1
    form := "minnen"
    source := [
      ⟨"terenghi-2023", "(7)"⟩
    ] }

def satawal_minna : Form Cell :=
  { id := "terenghi2023_satawal_minna"
    lexeme := Lexemes.dem_satawal
    cell := .dem2_contact
    form := "minna"
    source := [
      ⟨"terenghi-2023", "(7)"⟩
    ] }

def satawal_minimu : Form Cell :=
  { id := "terenghi2023_satawal_minimu"
    lexeme := Lexemes.dem_satawal
    cell := .dem2
    form := "minimu"
    source := [
      ⟨"terenghi-2023", "(7)"⟩
    ] }

def satawal_minnan : Form Cell :=
  { id := "terenghi2023_satawal_minnan"
    lexeme := Lexemes.dem_satawal
    cell := .dem3
    form := "minnan"
    source := [
      ⟨"terenghi-2023", "(7)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .dem_mundari => fun
    | .dem1_nearest => [Wordlist.mundari_ni]
    | .dem2_nearest => [Wordlist.mundari_in]
    | .dem3_nearest => [Wordlist.mundari_hin]
    | .dem1_nearer => [Wordlist.mundari_ne]
    | .dem2_nearer => [Wordlist.mundari_en]
    | .dem3_nearer => [Wordlist.mundari_hen]
    | .dem1_near => [Wordlist.mundari_na]
    | .dem2_near => [Wordlist.mundari_an]
    | .dem3_near => [Wordlist.mundari_han]
    | _ => []
  | .dem_portuguese => fun
    | .local_unmarked => [Wordlist.portuguese_esse]
    | .local_speakerCentred => [Wordlist.portuguese_esse_aqui]
    | .local_addresseeCentred => [Wordlist.portuguese_esse_ai]
    | .nonLocal_unmarked => [Wordlist.portuguese_aquele]
    | .nonLocal_proximal => [Wordlist.portuguese_aquele_ali]
    | .nonLocal_distal => [Wordlist.portuguese_aquele_la]
    | _ => []
  | .dem_satawal => fun
    | .dem1_contact => [Wordlist.satawal_minne]
    | .dem1 => [Wordlist.satawal_minnen]
    | .dem2_contact => [Wordlist.satawal_minna]
    | .dem2 => [Wordlist.satawal_minimu]
    | .dem3 => [Wordlist.satawal_minnan]
    | _ => []

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.dem_mundari, Lexemes.dem_portuguese,
  Lexemes.dem_satawal]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [mundari_ni, mundari_in, mundari_hin, mundari_ne, mundari_en,
  mundari_hen, mundari_na, mundari_an, mundari_han, portuguese_esse, portuguese_esse_aqui,
  portuguese_esse_ai, portuguese_aquele, portuguese_aquele_ali, portuguese_aquele_la, satawal_minne,
  satawal_minnen, satawal_minna, satawal_minimu, satawal_minnan]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- Every relation the sources assert between forms. -/
def relations : List (FormRelation (Form Cell)) := []

end Terenghi2023.Wordlist
