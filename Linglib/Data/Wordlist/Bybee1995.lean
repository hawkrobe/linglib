module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Bybee1995`: word forms

Auto-generated from `Linglib/Data/Wordlist/Bybee1995.json` by `scripts/gen_wordlist.py`. Do not edit
by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Bybee1995.Wordlist`.
-/

@[expose] public section

namespace Bybee1995.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.string_past : CLDF.Wordlist.Lexeme :=
  { id := "string_past", languageId := "stan1293", parameterId := "string_past" }

def Lexemes.sting_past : CLDF.Wordlist.Lexeme :=
  { id := "sting_past", languageId := "stan1293", parameterId := "sting_past" }

def Lexemes.fling_past : CLDF.Wordlist.Lexeme :=
  { id := "fling_past", languageId := "stan1293", parameterId := "fling_past" }

def Lexemes.hang_past : CLDF.Wordlist.Lexeme :=
  { id := "hang_past", languageId := "stan1293", parameterId := "hang_past" }

def Lexemes.strike : CLDF.Wordlist.Lexeme :=
  { id := "strike", languageId := "stan1293", parameterId := "strike" }

def Lexemes.strike_past : CLDF.Wordlist.Lexeme :=
  { id := "strike_past", languageId := "stan1293", parameterId := "strike_past" }

def Lexemes.sneak : CLDF.Wordlist.Lexeme :=
  { id := "sneak", languageId := "stan1293", parameterId := "sneak" }

def Lexemes.sneak_past : CLDF.Wordlist.Lexeme :=
  { id := "sneak_past", languageId := "stan1293", parameterId := "sneak_past" }

def Lexemes.drag : CLDF.Wordlist.Lexeme :=
  { id := "drag", languageId := "stan1293", parameterId := "drag" }

def Lexemes.drag_past : CLDF.Wordlist.Lexeme :=
  { id := "drag_past", languageId := "stan1293", parameterId := "drag_past" }

def Lexemes.string : CLDF.Wordlist.Lexeme :=
  { id := "string", languageId := "stan1293", parameterId := "string" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | string_past
  | sting_past
  | fling_past
  | hang_past
  | strike
  | strike_past
  | sneak
  | sneak_past
  | drag
  | drag_past
  | string
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .string_past => Lexemes.string_past
  | .sting_past => Lexemes.sting_past
  | .fling_past => Lexemes.fling_past
  | .hang_past => Lexemes.hang_past
  | .strike => Lexemes.strike
  | .strike_past => Lexemes.strike_past
  | .sneak => Lexemes.sneak
  | .sneak_past => Lexemes.sneak_past
  | .drag => Lexemes.drag
  | .drag_past => Lexemes.drag_past
  | .string => Lexemes.string

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.string_past, .sting_past, .fling_past, .hang_past, .strike,
  .strike_past, .sneak, .sneak_past, .drag, .drag_past, .string]

def strung : Form Cell :=
  { id := "bybee1995_strung"
    lexeme := Lexemes.string_past
    cell := ()
    form := "strung"
    segments := ["s", "t", "ɹ", "ʌ", "ŋ"]
    source := [
      ⟨"bybee-1995", "2"⟩
    ] }

def stung : Form Cell :=
  { id := "bybee1995_stung"
    lexeme := Lexemes.sting_past
    cell := ()
    form := "stung"
    segments := ["s", "t", "ʌ", "ŋ"]
    source := [
      ⟨"bybee-1995", "2"⟩
    ] }

def flung : Form Cell :=
  { id := "bybee1995_flung"
    lexeme := Lexemes.fling_past
    cell := ()
    form := "flung"
    segments := ["f", "l", "ʌ", "ŋ"]
    source := [
      ⟨"bybee-1995", "2"⟩
    ] }

def hung : Form Cell :=
  { id := "bybee1995_hung"
    lexeme := Lexemes.hang_past
    cell := ()
    form := "hung"
    segments := ["h", "ʌ", "ŋ"]
    source := [
      ⟨"bybee-1995", "2"⟩
    ] }

def strike : Form Cell :=
  { id := "bybee1995_strike"
    lexeme := Lexemes.strike
    cell := ()
    form := "strike"
    segments := ["s", "t", "ɹ", "aɪ", "k"]
    source := [
      ⟨"bybee-1995", "2"⟩
    ] }

def struck : Form Cell :=
  { id := "bybee1995_struck"
    lexeme := Lexemes.strike_past
    cell := ()
    form := "struck"
    segments := ["s", "t", "ɹ", "ʌ", "k"]
    source := [
      ⟨"bybee-1995", "2"⟩
    ] }

def sneak : Form Cell :=
  { id := "bybee1995_sneak"
    lexeme := Lexemes.sneak
    cell := ()
    form := "sneak"
    segments := ["s", "n", "i", "k"]
    source := [
      ⟨"bybee-1995", "2"⟩
    ] }

def snuck : Form Cell :=
  { id := "bybee1995_snuck"
    lexeme := Lexemes.sneak_past
    cell := ()
    form := "snuck"
    segments := ["s", "n", "ʌ", "k"]
    source := [
      ⟨"bybee-1995", "2"⟩
    ] }

def drag : Form Cell :=
  { id := "bybee1995_drag"
    lexeme := Lexemes.drag
    cell := ()
    form := "drag"
    segments := ["d", "ɹ", "æ", "ɡ"]
    source := [
      ⟨"bybee-1995", "2"⟩
    ] }

def drug : Form Cell :=
  { id := "bybee1995_drug"
    lexeme := Lexemes.drag_past
    cell := ()
    form := "drug"
    segments := ["d", "ɹ", "ʌ", "ɡ"]
    source := [
      ⟨"bybee-1995", "2"⟩
    ] }

def string : Form Cell :=
  { id := "bybee1995_string"
    lexeme := Lexemes.string
    cell := ()
    form := "string"
    segments := ["s", "t", "ɹ", "ɪ", "ŋ"]
    source := [
      ⟨"bybee-1995", "2"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .string_past => fun _ => [Wordlist.strung]
  | .sting_past => fun _ => [Wordlist.stung]
  | .fling_past => fun _ => [Wordlist.flung]
  | .hang_past => fun _ => [Wordlist.hung]
  | .strike => fun _ => [Wordlist.strike]
  | .strike_past => fun _ => [Wordlist.struck]
  | .sneak => fun _ => [Wordlist.sneak]
  | .sneak_past => fun _ => [Wordlist.snuck]
  | .drag => fun _ => [Wordlist.drag]
  | .drag_past => fun _ => [Wordlist.drug]
  | .string => fun _ => [Wordlist.string]

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- The relations the sources assert between forms. -/
inductive Relation where
  /-- The relation the source names `past`. -/
  | past
  deriving DecidableEq, Repr, Fintype

/-- The source's name for each relation. -/
def Relation.label : Relation → String
  | .past => "past"

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.string_past, Lexemes.sting_past,
  Lexemes.fling_past, Lexemes.hang_past, Lexemes.strike, Lexemes.strike_past, Lexemes.sneak,
  Lexemes.sneak_past, Lexemes.drag, Lexemes.drag_past, Lexemes.string]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [strung, stung, flung, hung, strike, struck, sneak, snuck, drag, drug,
  string]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- The rows of each relation, in the order of the data. -/
def Relation.rows : Relation → List (FormRelation Relation (Form Cell))
  | .past => [
    { id := "bybee1995_string_strung", form := Wordlist.string, target := Wordlist.strung,
      relation := .past, source := [
        ⟨"bybee-1995", "2"⟩
      ] },
    { id := "bybee1995_strike_struck", form := Wordlist.strike, target := Wordlist.struck,
      relation := .past, source := [
        ⟨"bybee-1995", "2"⟩
      ] },
    { id := "bybee1995_sneak_snuck", form := Wordlist.sneak, target := Wordlist.snuck,
      relation := .past, source := [
        ⟨"bybee-1995", "2"⟩
      ] },
    { id := "bybee1995_drag_drug", form := Wordlist.drag, target := Wordlist.drug, relation := .past,
      source := [
        ⟨"bybee-1995", "2"⟩
      ] }]

/-- Every relation the sources assert between forms, relation by relation. -/
def relations : List (FormRelation Relation (Form Cell)) :=
  [.past].flatMap Relation.rows

end Bybee1995.Wordlist
