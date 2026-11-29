module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Booij2019`: word forms

Auto-generated from `Linglib/Data/Wordlist/Booij2019.json` by `scripts/gen_wordlist.py`. Do not edit
by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Booij2019.Wordlist`.
-/

@[expose] public section

namespace Booij2019.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.baker : CLDF.Wordlist.Lexeme :=
  { id := "baker", languageId := "nort3139", parameterId := "baker" }

def Lexemes.servant : CLDF.Wordlist.Lexeme :=
  { id := "servant", languageId := "nort3139", parameterId := "servant" }

def Lexemes.doorkeeper : CLDF.Wordlist.Lexeme :=
  { id := "doorkeeper", languageId := "nort3139", parameterId := "doorkeeper" }

def Lexemes.fish_seller : CLDF.Wordlist.Lexeme :=
  { id := "fish_seller", languageId := "nort3139", parameterId := "fish_seller" }

def Lexemes.guest : CLDF.Wordlist.Lexeme :=
  { id := "guest", languageId := "java1254", parameterId := "guest" }

def Lexemes.to_visit : CLDF.Wordlist.Lexeme :=
  { id := "to_visit", languageId := "java1254", parameterId := "to_visit" }

def Lexemes.rain : CLDF.Wordlist.Lexeme :=
  { id := "rain", languageId := "java1254", parameterId := "rain" }

def Lexemes.to_play_in_the_rain : CLDF.Wordlist.Lexeme :=
  { id := "to_play_in_the_rain", languageId := "java1254", parameterId := "to_play_in_the_rain" }

def Lexemes.fire : CLDF.Wordlist.Lexeme :=
  { id := "fire", languageId := "java1254", parameterId := "fire" }

def Lexemes.to_warm_oneself_by_the_fire : CLDF.Wordlist.Lexeme :=
  { id := "to_warm_oneself_by_the_fire", languageId := "java1254",
    parameterId := "to_warm_oneself_by_the_fire" }

def Lexemes.big : CLDF.Wordlist.Lexeme :=
  { id := "big", languageId := "egyp1253", parameterId := "big" }

def Lexemes.bigger : CLDF.Wordlist.Lexeme :=
  { id := "bigger", languageId := "egyp1253", parameterId := "bigger" }

def Lexemes.fat : CLDF.Wordlist.Lexeme :=
  { id := "fat", languageId := "egyp1253", parameterId := "fat" }

def Lexemes.fatter : CLDF.Wordlist.Lexeme :=
  { id := "fatter", languageId := "egyp1253", parameterId := "fatter" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | baker
  | servant
  | doorkeeper
  | fish_seller
  | guest
  | to_visit
  | rain
  | to_play_in_the_rain
  | fire
  | to_warm_oneself_by_the_fire
  | big
  | bigger
  | fat
  | fatter
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .baker => Lexemes.baker
  | .servant => Lexemes.servant
  | .doorkeeper => Lexemes.doorkeeper
  | .fish_seller => Lexemes.fish_seller
  | .guest => Lexemes.guest
  | .to_visit => Lexemes.to_visit
  | .rain => Lexemes.rain
  | .to_play_in_the_rain => Lexemes.to_play_in_the_rain
  | .fire => Lexemes.fire
  | .to_warm_oneself_by_the_fire => Lexemes.to_warm_oneself_by_the_fire
  | .big => Lexemes.big
  | .bigger => Lexemes.bigger
  | .fat => Lexemes.fat
  | .fatter => Lexemes.fatter

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.baker, .servant, .doorkeeper, .fish_seller, .guest, .to_visit,
  .rain, .to_play_in_the_rain, .fire, .to_warm_oneself_by_the_fire, .big, .bigger, .fat, .fatter]

def xabbaaz : Form Cell :=
  { id := "booij2019_xabbaaz"
    lexeme := Lexemes.baker
    cell := ()
    form := "xabbaaz"
    segments := ["x", "a", "b", "b", "aa", "z"]
    source := [
      ⟨"booij-2019", "(1)"⟩
    ] }

def xaddaam : Form Cell :=
  { id := "booij2019_xaddaam"
    lexeme := Lexemes.servant
    cell := ()
    form := "xaddaam"
    segments := ["x", "a", "d", "d", "aa", "m"]
    source := [
      ⟨"booij-2019", "(1)"⟩
    ] }

def bawwaab : Form Cell :=
  { id := "booij2019_bawwaab"
    lexeme := Lexemes.doorkeeper
    cell := ()
    form := "bawwaab"
    segments := ["b", "a", "w", "w", "aa", "b"]
    source := [
      ⟨"booij-2019", "(1)"⟩
    ] }

def sammaak : Form Cell :=
  { id := "booij2019_sammaak"
    lexeme := Lexemes.fish_seller
    cell := ()
    form := "sammaak"
    segments := ["s", "a", "m", "m", "aa", "k"]
    source := [
      ⟨"booij-2019", "(1)"⟩
    ] }

def tamu : Form Cell :=
  { id := "booij2019_tamu"
    lexeme := Lexemes.guest
    cell := ()
    form := "tamu"
    segments := ["t", "a", "m", "u"]
    source := [
      ⟨"booij-2019", "(12)"⟩
    ] }

def tetamu : Form Cell :=
  { id := "booij2019_tetamu"
    lexeme := Lexemes.to_visit
    cell := ()
    form := "tətamu"
    segments := ["t", "ə", "t", "a", "m", "u"]
    source := [
      ⟨"booij-2019", "(12)"⟩
    ] }

def jawah : Form Cell :=
  { id := "booij2019_jawah"
    lexeme := Lexemes.rain
    cell := ()
    form := "jawah"
    segments := ["j", "a", "w", "a", "h"]
    source := [
      ⟨"booij-2019", "(12)"⟩
    ] }

def jejawah : Form Cell :=
  { id := "booij2019_jejawah"
    lexeme := Lexemes.to_play_in_the_rain
    cell := ()
    form := "jəjawah"
    segments := ["j", "ə", "j", "a", "w", "a", "h"]
    source := [
      ⟨"booij-2019", "(12)"⟩
    ] }

def geni : Form Cell :=
  { id := "booij2019_geni"
    lexeme := Lexemes.fire
    cell := ()
    form := "gəni"
    segments := ["g", "ə", "n", "i"]
    source := [
      ⟨"booij-2019", "(12)"⟩
    ] }

def gegeni : Form Cell :=
  { id := "booij2019_gegeni"
    lexeme := Lexemes.to_warm_oneself_by_the_fire
    cell := ()
    form := "gəgəni"
    segments := ["g", "ə", "g", "ə", "n", "i"]
    source := [
      ⟨"booij-2019", "(12)"⟩
    ] }

def kibiir : Form Cell :=
  { id := "booij2019_kibiir"
    lexeme := Lexemes.big
    cell := ()
    form := "kibiir"
    segments := ["k", "i", "b", "ii", "r"]
    source := [
      ⟨"booij-2019", "(15)"⟩
    ] }

def akbar : Form Cell :=
  { id := "booij2019_akbar"
    lexeme := Lexemes.bigger
    cell := ()
    form := "akbar"
    segments := ["a", "k", "b", "a", "r"]
    source := [
      ⟨"booij-2019", "(15)"⟩
    ] }

def tixiin : Form Cell :=
  { id := "booij2019_tixiin"
    lexeme := Lexemes.fat
    cell := ()
    form := "tixiin"
    segments := ["t", "i", "x", "ii", "n"]
    source := [
      ⟨"booij-2019", "(15)"⟩
    ] }

def atxan : Form Cell :=
  { id := "booij2019_atxan"
    lexeme := Lexemes.fatter
    cell := ()
    form := "atxan"
    segments := ["a", "t", "x", "a", "n"]
    source := [
      ⟨"booij-2019", "(15)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .baker => fun _ => [Wordlist.xabbaaz]
  | .servant => fun _ => [Wordlist.xaddaam]
  | .doorkeeper => fun _ => [Wordlist.bawwaab]
  | .fish_seller => fun _ => [Wordlist.sammaak]
  | .guest => fun _ => [Wordlist.tamu]
  | .to_visit => fun _ => [Wordlist.tetamu]
  | .rain => fun _ => [Wordlist.jawah]
  | .to_play_in_the_rain => fun _ => [Wordlist.jejawah]
  | .fire => fun _ => [Wordlist.geni]
  | .to_warm_oneself_by_the_fire => fun _ => [Wordlist.gegeni]
  | .big => fun _ => [Wordlist.kibiir]
  | .bigger => fun _ => [Wordlist.akbar]
  | .fat => fun _ => [Wordlist.tixiin]
  | .fatter => fun _ => [Wordlist.atxan]

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- The relations the sources assert between forms. -/
inductive Relation where
  /-- The relation the source names `reduplication`. -/
  | reduplication
  /-- The relation the source names `comparative`. -/
  | comparative
  deriving DecidableEq, Repr, Fintype

/-- The source's name for each relation. -/
def Relation.label : Relation → String
  | .reduplication => "reduplication"
  | .comparative => "comparative"

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.baker, Lexemes.servant, Lexemes.doorkeeper,
  Lexemes.fish_seller, Lexemes.guest, Lexemes.to_visit, Lexemes.rain, Lexemes.to_play_in_the_rain,
  Lexemes.fire, Lexemes.to_warm_oneself_by_the_fire, Lexemes.big, Lexemes.bigger, Lexemes.fat,
  Lexemes.fatter]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [xabbaaz, xaddaam, bawwaab, sammaak, tamu, tetamu, jawah, jejawah,
  geni, gegeni, kibiir, akbar, tixiin, atxan]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- The rows of each relation, in the order of the data. -/
def Relation.rows : Relation → List (FormRelation Relation (Form Cell))
  | .reduplication => [
    { id := "booij2019_tamu_tetamu", form := Wordlist.tamu, target := Wordlist.tetamu,
      relation := .reduplication, source := [
        ⟨"booij-2019", "(12)"⟩
      ] },
    { id := "booij2019_jawah_jejawah", form := Wordlist.jawah, target := Wordlist.jejawah,
      relation := .reduplication, source := [
        ⟨"booij-2019", "(12)"⟩
      ] },
    { id := "booij2019_geni_gegeni", form := Wordlist.geni, target := Wordlist.gegeni,
      relation := .reduplication, source := [
        ⟨"booij-2019", "(12)"⟩
      ] }]
  | .comparative => [
    { id := "booij2019_kibiir_akbar", form := Wordlist.kibiir, target := Wordlist.akbar,
      relation := .comparative, source := [
        ⟨"booij-2019", "(15)"⟩
      ] },
    { id := "booij2019_tixiin_atxan", form := Wordlist.tixiin, target := Wordlist.atxan,
      relation := .comparative, source := [
        ⟨"booij-2019", "(15)"⟩
      ] }]

/-- Every relation the sources assert between forms, relation by relation. -/
def relations : List (FormRelation Relation (Form Cell)) :=
  [.reduplication, .comparative].flatMap Relation.rows

end Booij2019.Wordlist
