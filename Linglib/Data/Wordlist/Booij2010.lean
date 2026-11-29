module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Booij2010`: word forms

Auto-generated from `Linglib/Data/Wordlist/Booij2010.json` by `scripts/gen_wordlist.py`. Do not edit
by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Booij2010.Wordlist`.
-/

@[expose] public section

namespace Booij2010.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.carlessness : CLDF.Wordlist.Lexeme :=
  { id := "carlessness", languageId := "stan1293", parameterId := "carlessness" }

def Lexemes.baldness : CLDF.Wordlist.Lexeme :=
  { id := "baldness", languageId := "stan1293", parameterId := "baldness" }

def Lexemes.bigness : CLDF.Wordlist.Lexeme :=
  { id := "bigness", languageId := "stan1293", parameterId := "bigness" }

def Lexemes.blackness : CLDF.Wordlist.Lexeme :=
  { id := "blackness", languageId := "stan1293", parameterId := "blackness" }

def Lexemes.britishness : CLDF.Wordlist.Lexeme :=
  { id := "britishness", languageId := "stan1293", parameterId := "britishness" }

def Lexemes.awareness : CLDF.Wordlist.Lexeme :=
  { id := "awareness", languageId := "stan1293", parameterId := "awareness" }

def Lexemes.readable : CLDF.Wordlist.Lexeme :=
  { id := "readable", languageId := "dutc1256", parameterId := "readable" }

def Lexemes.workable : CLDF.Wordlist.Lexeme :=
  { id := "workable", languageId := "dutc1256", parameterId := "workable" }

def Lexemes.unsuppressable : CLDF.Wordlist.Lexeme :=
  { id := "unsuppressable", languageId := "dutc1256", parameterId := "unsuppressable" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | carlessness
  | baldness
  | bigness
  | blackness
  | britishness
  | awareness
  | readable
  | workable
  | unsuppressable
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .carlessness => Lexemes.carlessness
  | .baldness => Lexemes.baldness
  | .bigness => Lexemes.bigness
  | .blackness => Lexemes.blackness
  | .britishness => Lexemes.britishness
  | .awareness => Lexemes.awareness
  | .readable => Lexemes.readable
  | .workable => Lexemes.workable
  | .unsuppressable => Lexemes.unsuppressable

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.carlessness, .baldness, .bigness, .blackness, .britishness,
  .awareness, .readable, .workable, .unsuppressable]

def carlessness : Form Cell :=
  { id := "booij2010_carlessness"
    lexeme := Lexemes.carlessness
    cell := ()
    form := "carlessness"
    morphs := ["carless", "ness"]
    source := [
      ⟨"booij-2010-compass", ""⟩
    ] }

def baldness : Form Cell :=
  { id := "booij2010_baldness"
    lexeme := Lexemes.baldness
    cell := ()
    form := "baldness"
    morphs := ["bald", "ness"]
    source := [
      ⟨"booij-2010-compass", "(1)"⟩
    ] }

def bigness : Form Cell :=
  { id := "booij2010_bigness"
    lexeme := Lexemes.bigness
    cell := ()
    form := "bigness"
    morphs := ["big", "ness"]
    source := [
      ⟨"booij-2010-compass", "(1)"⟩
    ] }

def blackness : Form Cell :=
  { id := "booij2010_blackness"
    lexeme := Lexemes.blackness
    cell := ()
    form := "blackness"
    morphs := ["black", "ness"]
    source := [
      ⟨"booij-2010-compass", "(1)"⟩
    ] }

def britishness : Form Cell :=
  { id := "booij2010_britishness"
    lexeme := Lexemes.britishness
    cell := ()
    form := "Britishness"
    morphs := ["British", "ness"]
    source := [
      ⟨"booij-2010-compass", "(1)"⟩
    ] }

def awareness : Form Cell :=
  { id := "booij2010_awareness"
    lexeme := Lexemes.awareness
    cell := ()
    form := "awareness"
    morphs := ["aware", "ness"]
    source := [
      ⟨"booij-2010-compass", "(2)"⟩
    ] }

def leesbaar : Form Cell :=
  { id := "booij2010_leesbaar"
    lexeme := Lexemes.readable
    cell := ()
    form := "leesbaar"
    morphs := ["lees", "baar"]
    source := [
      ⟨"booij-2010-compass", ""⟩
    ] }

def werkbaar : Form Cell :=
  { id := "booij2010_werkbaar"
    lexeme := Lexemes.workable
    cell := ()
    form := "werkbaar"
    morphs := ["werk", "baar"]
    source := [
      ⟨"booij-2010-compass", ""⟩
    ] }

def onbedwingbaar : Form Cell :=
  { id := "booij2010_onbedwingbaar"
    lexeme := Lexemes.unsuppressable
    cell := ()
    form := "onbedwingbaar"
    morphs := ["on", "bedwing", "baar"]
    source := [
      ⟨"booij-2010-compass", "(15)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .carlessness => fun _ => [Wordlist.carlessness]
  | .baldness => fun _ => [Wordlist.baldness]
  | .bigness => fun _ => [Wordlist.bigness]
  | .blackness => fun _ => [Wordlist.blackness]
  | .britishness => fun _ => [Wordlist.britishness]
  | .awareness => fun _ => [Wordlist.awareness]
  | .readable => fun _ => [Wordlist.leesbaar]
  | .workable => fun _ => [Wordlist.werkbaar]
  | .unsuppressable => fun _ => [Wordlist.onbedwingbaar]

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.carlessness, Lexemes.baldness, Lexemes.bigness,
  Lexemes.blackness, Lexemes.britishness, Lexemes.awareness, Lexemes.readable, Lexemes.workable,
  Lexemes.unsuppressable]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [carlessness, baldness, bigness, blackness, britishness, awareness,
  leesbaar, werkbaar, onbedwingbaar]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- Every relation the sources assert between forms. -/
def relations : List (FormRelation (Form Cell)) := []

end Booij2010.Wordlist
