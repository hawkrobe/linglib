module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Brodkin2026`: word forms

Auto-generated from `Linglib/Data/Wordlist/Brodkin2026.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Brodkin2026.Wordlist`.
-/

@[expose] public section

namespace Brodkin2026.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.this_in_hand : CLDF.Wordlist.Lexeme :=
  { id := "this_in_hand", languageId := "mand1442", parameterId := "this_in_hand" }

def Lexemes.this : CLDF.Wordlist.Lexeme :=
  { id := "this", languageId := "mand1442", parameterId := "this" }

def Lexemes.that : CLDF.Wordlist.Lexeme :=
  { id := "that", languageId := "mand1442", parameterId := "that" }

def Lexemes.neg : CLDF.Wordlist.Lexeme :=
  { id := "neg", languageId := "mand1442", parameterId := "neg" }

def Lexemes.what : CLDF.Wordlist.Lexeme :=
  { id := "what", languageId := "mand1442", parameterId := "what" }

def Lexemes.which : CLDF.Wordlist.Lexeme :=
  { id := "which", languageId := "mand1442", parameterId := "which" }

def Lexemes.who : CLDF.Wordlist.Lexeme :=
  { id := "who", languageId := "mand1442", parameterId := "who" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | this_in_hand
  | this
  | that
  | neg
  | what
  | which
  | who
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .this_in_hand => Lexemes.this_in_hand
  | .this => Lexemes.this
  | .that => Lexemes.that
  | .neg => Lexemes.neg
  | .what => Lexemes.what
  | .which => Lexemes.which
  | .who => Lexemes.who

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.this_in_hand, .this, .that, .neg, .what, .which, .who]

def this_in_hand_short : Form Cell :=
  { id := "brodkin2026_this_in_hand_short"
    lexeme := Lexemes.this_in_hand
    cell := ()
    form := "ndi"
    segments := ["n", "d", "i"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def this_in_hand_long : Form Cell :=
  { id := "brodkin2026_this_in_hand_long"
    lexeme := Lexemes.this_in_hand
    cell := ()
    form := "indi"
    segments := ["i", "n", "d", "i"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def this_short : Form Cell :=
  { id := "brodkin2026_this_short"
    lexeme := Lexemes.this
    cell := ()
    form := "de"
    segments := ["d", "e"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def this_long : Form Cell :=
  { id := "brodkin2026_this_long"
    lexeme := Lexemes.this
    cell := ()
    form := "diʔe"
    segments := ["d", "i", "ʔ", "e"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def that_short : Form Cell :=
  { id := "brodkin2026_that_short"
    lexeme := Lexemes.that
    cell := ()
    form := "do"
    segments := ["d", "o"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def that_long : Form Cell :=
  { id := "brodkin2026_that_long"
    lexeme := Lexemes.that
    cell := ()
    form := "diʔo"
    segments := ["d", "i", "ʔ", "o"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def neg_short : Form Cell :=
  { id := "brodkin2026_neg_short"
    lexeme := Lexemes.neg
    cell := ()
    form := "ndaŋ"
    segments := ["n", "d", "a", "ŋ"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def neg_long : Form Cell :=
  { id := "brodkin2026_neg_long"
    lexeme := Lexemes.neg
    cell := ()
    form := "andiaŋ"
    segments := ["a", "n", "d", "i", "a", "ŋ"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def what_short : Form Cell :=
  { id := "brodkin2026_what_short"
    lexeme := Lexemes.what
    cell := ()
    form := "a"
    segments := ["a"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def what_long : Form Cell :=
  { id := "brodkin2026_what_long"
    lexeme := Lexemes.what
    cell := ()
    form := "apa"
    segments := ["a", "p", "a"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def which_short : Form Cell :=
  { id := "brodkin2026_which_short"
    lexeme := Lexemes.which
    cell := ()
    form := "na"
    segments := ["n", "a"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def which_long : Form Cell :=
  { id := "brodkin2026_which_long"
    lexeme := Lexemes.which
    cell := ()
    form := "inna"
    segments := ["i", "n", "n", "a"]
    source := [
      ⟨"brodkin-2026", "(44)"⟩
    ] }

def who_short : Form Cell :=
  { id := "brodkin2026_who_short"
    lexeme := Lexemes.who
    cell := ()
    form := "ne"
    segments := ["n", "e"]
    source := [
      ⟨"brodkin-2026", "(42a)"⟩
    ] }

def who_long : Form Cell :=
  { id := "brodkin2026_who_long"
    lexeme := Lexemes.who
    cell := ()
    form := "inne"
    segments := ["i", "n", "n", "e"]
    source := [
      ⟨"brodkin-2026", "(42b)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .this_in_hand => fun _ => [Wordlist.this_in_hand_short, Wordlist.this_in_hand_long]
  | .this => fun _ => [Wordlist.this_short, Wordlist.this_long]
  | .that => fun _ => [Wordlist.that_short, Wordlist.that_long]
  | .neg => fun _ => [Wordlist.neg_short, Wordlist.neg_long]
  | .what => fun _ => [Wordlist.what_short, Wordlist.what_long]
  | .which => fun _ => [Wordlist.which_short, Wordlist.which_long]
  | .who => fun _ => [Wordlist.who_short, Wordlist.who_long]

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- The relations the sources assert between forms. -/
inductive Relation where
  /-- The relation the source names `top-down suppletion`. -/
  | topDownSuppletion
  deriving DecidableEq, Repr, Fintype

/-- The source's name for each relation. -/
def Relation.label : Relation → String
  | .topDownSuppletion => "top-down suppletion"

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.this_in_hand, Lexemes.this, Lexemes.that,
  Lexemes.neg, Lexemes.what, Lexemes.which, Lexemes.who]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [this_in_hand_short, this_in_hand_long, this_short, this_long,
  that_short, that_long, neg_short, neg_long, what_short, what_long, which_short, which_long,
  who_short, who_long]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- The rows of each relation, in the order of the data. -/
def Relation.rows : Relation → List (FormRelation Relation (Form Cell))
  | .topDownSuppletion => [
    { id := "brodkin2026_this_in_hand", form := Wordlist.this_in_hand_short,
      target := Wordlist.this_in_hand_long, relation := .topDownSuppletion, source := [
        ⟨"brodkin-2026", "(44)"⟩
      ] },
    { id := "brodkin2026_this", form := Wordlist.this_short, target := Wordlist.this_long,
      relation := .topDownSuppletion, source := [
        ⟨"brodkin-2026", "(44)"⟩
      ] },
    { id := "brodkin2026_that", form := Wordlist.that_short, target := Wordlist.that_long,
      relation := .topDownSuppletion, source := [
        ⟨"brodkin-2026", "(44)"⟩
      ] },
    { id := "brodkin2026_neg", form := Wordlist.neg_short, target := Wordlist.neg_long,
      relation := .topDownSuppletion, source := [
        ⟨"brodkin-2026", "(44)"⟩
      ] },
    { id := "brodkin2026_what", form := Wordlist.what_short, target := Wordlist.what_long,
      relation := .topDownSuppletion, source := [
        ⟨"brodkin-2026", "(44)"⟩
      ] },
    { id := "brodkin2026_which", form := Wordlist.which_short, target := Wordlist.which_long,
      relation := .topDownSuppletion, source := [
        ⟨"brodkin-2026", "(44)"⟩
      ] },
    { id := "brodkin2026_who", form := Wordlist.who_short, target := Wordlist.who_long,
      relation := .topDownSuppletion, source := [
        ⟨"brodkin-2026", "(44)"⟩
      ] }]

/-- Every relation the sources assert between forms, relation by relation. -/
def relations : List (FormRelation Relation (Form Cell)) :=
  [.topDownSuppletion].flatMap Relation.rows

end Brodkin2026.Wordlist
