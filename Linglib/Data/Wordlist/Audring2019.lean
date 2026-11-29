module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Audring2019`: word forms

Auto-generated from `Linglib/Data/Wordlist/Audring2019.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Audring2019.Wordlist`.
-/

@[expose] public section

namespace Audring2019.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.like_a_boy : CLDF.Wordlist.Lexeme :=
  { id := "like_a_boy", languageId := "stan1293", parameterId := "like_a_boy" }

def Lexemes.like_a_fool : CLDF.Wordlist.Lexeme :=
  { id := "like_a_fool", languageId := "stan1293", parameterId := "like_a_fool" }

def Lexemes.like_a_child : CLDF.Wordlist.Lexeme :=
  { id := "like_a_child", languageId := "stan1293", parameterId := "like_a_child" }

def Lexemes.like_trump : CLDF.Wordlist.Lexeme :=
  { id := "like_trump", languageId := "stan1293", parameterId := "like_trump" }

def Lexemes.careful : CLDF.Wordlist.Lexeme :=
  { id := "careful", languageId := "stan1293", parameterId := "careful" }

def Lexemes.careless : CLDF.Wordlist.Lexeme :=
  { id := "careless", languageId := "stan1293", parameterId := "careless" }

def Lexemes.clueless : CLDF.Wordlist.Lexeme :=
  { id := "clueless", languageId := "stan1293", parameterId := "clueless" }

def Lexemes.childless : CLDF.Wordlist.Lexeme :=
  { id := "childless", languageId := "stan1293", parameterId := "childless" }

def Lexemes.helpful : CLDF.Wordlist.Lexeme :=
  { id := "helpful", languageId := "stan1293", parameterId := "helpful" }

def Lexemes.helpless : CLDF.Wordlist.Lexeme :=
  { id := "helpless", languageId := "stan1293", parameterId := "helpless" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | like_a_boy
  | like_a_fool
  | like_a_child
  | like_trump
  | careful
  | careless
  | clueless
  | childless
  | helpful
  | helpless
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .like_a_boy => Lexemes.like_a_boy
  | .like_a_fool => Lexemes.like_a_fool
  | .like_a_child => Lexemes.like_a_child
  | .like_trump => Lexemes.like_trump
  | .careful => Lexemes.careful
  | .careless => Lexemes.careless
  | .clueless => Lexemes.clueless
  | .childless => Lexemes.childless
  | .helpful => Lexemes.helpful
  | .helpless => Lexemes.helpless

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.like_a_boy, .like_a_fool, .like_a_child, .like_trump, .careful,
  .careless, .clueless, .childless, .helpful, .helpless]

def boyish : Form Cell :=
  { id := "audring2019_boyish"
    lexeme := Lexemes.like_a_boy
    cell := ()
    form := "boyish"
    morphs := ["boy", "ish"]
    source := [
      ⟨"audring-2019", "(8)"⟩
    ] }

def foolish : Form Cell :=
  { id := "audring2019_foolish"
    lexeme := Lexemes.like_a_fool
    cell := ()
    form := "foolish"
    morphs := ["fool", "ish"]
    source := [
      ⟨"audring-2019", "(8)"⟩
    ] }

def childish : Form Cell :=
  { id := "audring2019_childish"
    lexeme := Lexemes.like_a_child
    cell := ()
    form := "childish"
    morphs := ["child", "ish"]
    source := [
      ⟨"audring-2019", "(8)"⟩
    ] }

def trumpish : Form Cell :=
  { id := "audring2019_trumpish"
    lexeme := Lexemes.like_trump
    cell := ()
    form := "Trumpish"
    morphs := ["Trump", "ish"]
    source := [
      ⟨"audring-2019", "4.1"⟩
    ] }

def careful : Form Cell :=
  { id := "audring2019_careful"
    lexeme := Lexemes.careful
    cell := ()
    form := "careful"
    morphs := ["care", "ful"]
    source := [
      ⟨"audring-2019", "5"⟩
    ] }

def careless : Form Cell :=
  { id := "audring2019_careless"
    lexeme := Lexemes.careless
    cell := ()
    form := "careless"
    morphs := ["care", "less"]
    source := [
      ⟨"audring-2019", "5"⟩
    ] }

def clueless : Form Cell :=
  { id := "audring2019_clueless"
    lexeme := Lexemes.clueless
    cell := ()
    form := "clueless"
    morphs := ["clue", "less"]
    source := [
      ⟨"audring-2019", "4.2.2"⟩
    ] }

def childless : Form Cell :=
  { id := "audring2019_childless"
    lexeme := Lexemes.childless
    cell := ()
    form := "childless"
    morphs := ["child", "less"]
    source := [
      ⟨"audring-2019", "(10)"⟩
    ] }

def helpful : Form Cell :=
  { id := "audring2019_helpful"
    lexeme := Lexemes.helpful
    cell := ()
    form := "helpful"
    morphs := ["help", "ful"]
    source := [
      ⟨"audring-2019", "(12)"⟩
    ] }

def helpless : Form Cell :=
  { id := "audring2019_helpless"
    lexeme := Lexemes.helpless
    cell := ()
    form := "helpless"
    morphs := ["help", "less"]
    source := [
      ⟨"audring-2019", "(12)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .like_a_boy => fun _ => [Wordlist.boyish]
  | .like_a_fool => fun _ => [Wordlist.foolish]
  | .like_a_child => fun _ => [Wordlist.childish]
  | .like_trump => fun _ => [Wordlist.trumpish]
  | .careful => fun _ => [Wordlist.careful]
  | .careless => fun _ => [Wordlist.careless]
  | .clueless => fun _ => [Wordlist.clueless]
  | .childless => fun _ => [Wordlist.childless]
  | .helpful => fun _ => [Wordlist.helpful]
  | .helpless => fun _ => [Wordlist.helpless]

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- The relations the sources assert between forms. -/
inductive Relation where
  /-- The relation the source names `same_affix`. -/
  | same_affix
  /-- The relation the source names `second_order_schema`. -/
  | second_order_schema
  /-- The relation the source names `same_stem`. -/
  | same_stem
  deriving DecidableEq, Repr, Fintype

/-- The source's name for each relation. -/
def Relation.label : Relation → String
  | .same_affix => "same_affix"
  | .second_order_schema => "second_order_schema"
  | .same_stem => "same_stem"

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.like_a_boy, Lexemes.like_a_fool,
  Lexemes.like_a_child, Lexemes.like_trump, Lexemes.careful, Lexemes.careless, Lexemes.clueless,
  Lexemes.childless, Lexemes.helpful, Lexemes.helpless]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [boyish, foolish, childish, trumpish, careful, careless, clueless,
  childless, helpful, helpless]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- The rows of each relation, in the order of the data. -/
def Relation.rows : Relation → List (FormRelation Relation (Form Cell))
  | .same_affix => [
    { id := "audring2019_boyish_foolish", form := Wordlist.boyish, target := Wordlist.foolish,
      relation := .same_affix, source := [
        ⟨"audring-2019", "(8)"⟩
      ] },
    { id := "audring2019_boyish_childish", form := Wordlist.boyish, target := Wordlist.childish,
      relation := .same_affix, source := [
        ⟨"audring-2019", "(8)"⟩
      ] },
    { id := "audring2019_foolish_childish", form := Wordlist.foolish, target := Wordlist.childish,
      relation := .same_affix, source := [
        ⟨"audring-2019", "(8)"⟩
      ] }]
  | .second_order_schema => [
    { id := "audring2019_careful_careless", form := Wordlist.careful, target := Wordlist.careless,
      relation := .second_order_schema, source := [
        ⟨"audring-2019", "5"⟩
      ] },
    { id := "audring2019_helpful_helpless", form := Wordlist.helpful, target := Wordlist.helpless,
      relation := .second_order_schema, source := [
        ⟨"audring-2019", "(12)"⟩
      ] }]
  | .same_stem => [
    { id := "audring2019_childish_childless", form := Wordlist.childish, target := Wordlist.childless,
      relation := .same_stem, source := [
        ⟨"audring-2019", "(10)"⟩
      ] }]

/-- Every relation the sources assert between forms, relation by relation. -/
def relations : List (FormRelation Relation (Form Cell)) :=
  [.same_affix, .second_order_schema, .same_stem].flatMap Relation.rows

end Audring2019.Wordlist
