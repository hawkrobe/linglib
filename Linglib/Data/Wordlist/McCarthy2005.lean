module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `McCarthy2005`: word forms

Auto-generated from `Linglib/Data/Wordlist/McCarthy2005.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
McCarthy2005.Wordlist`.
-/

@[expose] public section

namespace McCarthy2005.Wordlist

open CLDF.Wordlist

/-- The features of a cell, its Universal Dependencies features. -/
abbrev Features := UD.MorphFeatures

/-- The cells of the source's tables. -/
inductive Cell where
  /-- The singular cell, `Number=Sing`. -/
  | sg
  deriving DecidableEq, Repr, Fintype

/-- The features of each cell. -/
def Cell.features : Cell → Features
  | .sg => { number := ↑UD.Number.Sing }

/-- The cells, in the order of the data. -/
def Cell.all : List Cell := [.sg]

def Lexemes.dog : CLDF.Wordlist.Lexeme :=
  { id := "dog", languageId := "moro1292", parameterId := "dog", pos := ↑UD.UPOS.NOUN }

def Lexemes.wind : CLDF.Wordlist.Lexeme :=
  { id := "wind", languageId := "moro1292", parameterId := "wind", pos := ↑UD.UPOS.NOUN }

def Lexemes.sin : CLDF.Wordlist.Lexeme :=
  { id := "sin", languageId := "moro1292", parameterId := "sin", pos := ↑UD.UPOS.NOUN }

def Lexemes.sun : CLDF.Wordlist.Lexeme :=
  { id := "sun", languageId := "moro1292", parameterId := "sun", pos := ↑UD.UPOS.NOUN }

def Lexemes.game : CLDF.Wordlist.Lexeme :=
  { id := "game", languageId := "moro1292", parameterId := "game", pos := ↑UD.UPOS.NOUN }

def Lexemes.brain : CLDF.Wordlist.Lexeme :=
  { id := "brain", languageId := "moro1292", parameterId := "brain", pos := ↑UD.UPOS.NOUN }

def Lexemes.leg : CLDF.Wordlist.Lexeme :=
  { id := "leg", languageId := "moro1292", parameterId := "leg", pos := ↑UD.UPOS.NOUN }

def Lexemes.shoulder : CLDF.Wordlist.Lexeme :=
  { id := "shoulder", languageId := "moro1292", parameterId := "shoulder", pos := ↑UD.UPOS.NOUN }

def Lexemes.rope : CLDF.Wordlist.Lexeme :=
  { id := "rope", languageId := "moro1292", parameterId := "rope", pos := ↑UD.UPOS.NOUN }

def Lexemes.mule : CLDF.Wordlist.Lexeme :=
  { id := "mule", languageId := "moro1292", parameterId := "mule", pos := ↑UD.UPOS.NOUN }

def Lexemes.peg : CLDF.Wordlist.Lexeme :=
  { id := "peg", languageId := "moro1292", parameterId := "peg", pos := ↑UD.UPOS.NOUN }

def Lexemes.shroud : CLDF.Wordlist.Lexeme :=
  { id := "shroud", languageId := "moro1292", parameterId := "shroud", pos := ↑UD.UPOS.NOUN }

/-- The lexemes of the data. -/
inductive Lexeme where
  | dog
  | wind
  | sin
  | sun
  | game
  | brain
  | leg
  | shoulder
  | rope
  | mule
  | peg
  | shroud
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .dog => Lexemes.dog
  | .wind => Lexemes.wind
  | .sin => Lexemes.sin
  | .sun => Lexemes.sun
  | .game => Lexemes.game
  | .brain => Lexemes.brain
  | .leg => Lexemes.leg
  | .shoulder => Lexemes.shoulder
  | .rope => Lexemes.rope
  | .mule => Lexemes.mule
  | .peg => Lexemes.peg
  | .shroud => Lexemes.shroud

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.dog, .wind, .sin, .sun, .game, .brain, .leg, .shoulder, .rope,
  .mule, .peg, .shroud]

def dog_sg : Form Cell :=
  { id := "mccarthy2005_dog_sg"
    lexeme := Lexemes.dog
    cell := .sg
    form := "kəlb"
    segments := ["k", "ə", "l", "b"]
    source := [
      ⟨"mccarthy-2005", "p. 202"⟩
    ] }

def wind_sg : Form Cell :=
  { id := "mccarthy2005_wind_sg"
    lexeme := Lexemes.wind
    cell := .sg
    form := "bərd"
    segments := ["b", "ə", "r", "d"]
    source := [
      ⟨"mccarthy-2005", "p. 202"⟩
    ] }

def sin_sg : Form Cell :=
  { id := "mccarthy2005_sin_sg"
    lexeme := Lexemes.sin
    cell := .sg
    form := "dənb"
    segments := ["d", "ə", "n", "b"]
    source := [
      ⟨"mccarthy-2005", "p. 202"⟩
    ] }

def sun_sg : Form Cell :=
  { id := "mccarthy2005_sun_sg"
    lexeme := Lexemes.sun
    cell := .sg
    form := "ʃəmʃ"
    segments := ["ʃ", "ə", "m", "ʃ"]
    source := [
      ⟨"mccarthy-2005", "p. 202"⟩
    ] }

def game_sg : Form Cell :=
  { id := "mccarthy2005_game_sg"
    lexeme := Lexemes.game
    cell := .sg
    form := "ləʕb"
    segments := ["l", "ə", "ʕ", "b"]
    source := [
      ⟨"mccarthy-2005", "p. 202"⟩
    ] }

def brain_sg : Form Cell :=
  { id := "mccarthy2005_brain_sg"
    lexeme := Lexemes.brain
    cell := .sg
    form := "mʷəxx"
    segments := ["mʷ", "ə", "x", "x"]
    source := [
      ⟨"mccarthy-2005", "p. 202"⟩
    ] }

def leg_sg : Form Cell :=
  { id := "mccarthy2005_leg_sg"
    lexeme := Lexemes.leg
    cell := .sg
    form := "rʒəl"
    segments := ["r", "ʒ", "ə", "l"]
    source := [
      ⟨"mccarthy-2005", "p. 202"⟩
    ] }

def shoulder_sg : Form Cell :=
  { id := "mccarthy2005_shoulder_sg"
    lexeme := Lexemes.shoulder
    cell := .sg
    form := "ktəf"
    segments := ["k", "t", "ə", "f"]
    source := [
      ⟨"mccarthy-2005", "p. 202"⟩
    ] }

def rope_sg : Form Cell :=
  { id := "mccarthy2005_rope_sg"
    lexeme := Lexemes.rope
    cell := .sg
    form := "ħbəl"
    segments := ["ħ", "b", "ə", "l"]
    source := [
      ⟨"mccarthy-2005", "p. 202"⟩
    ] }

def mule_sg : Form Cell :=
  { id := "mccarthy2005_mule_sg"
    lexeme := Lexemes.mule
    cell := .sg
    form := "bɣəl"
    segments := ["b", "ɣ", "ə", "l"]
    source := [
      ⟨"mccarthy-2005", "p. 203"⟩
    ] }

def peg_sg : Form Cell :=
  { id := "mccarthy2005_peg_sg"
    lexeme := Lexemes.peg
    cell := .sg
    form := "wtəd"
    segments := ["w", "t", "ə", "d"]
    source := [
      ⟨"mccarthy-2005", "p. 203"⟩
    ] }

def shroud_sg : Form Cell :=
  { id := "mccarthy2005_shroud_sg"
    lexeme := Lexemes.shroud
    cell := .sg
    form := "kfən"
    segments := ["k", "f", "ə", "n"]
    source := [
      ⟨"mccarthy-2005", "p. 203"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .dog => fun
    | .sg => [Wordlist.dog_sg]
  | .wind => fun
    | .sg => [Wordlist.wind_sg]
  | .sin => fun
    | .sg => [Wordlist.sin_sg]
  | .sun => fun
    | .sg => [Wordlist.sun_sg]
  | .game => fun
    | .sg => [Wordlist.game_sg]
  | .brain => fun
    | .sg => [Wordlist.brain_sg]
  | .leg => fun
    | .sg => [Wordlist.leg_sg]
  | .shoulder => fun
    | .sg => [Wordlist.shoulder_sg]
  | .rope => fun
    | .sg => [Wordlist.rope_sg]
  | .mule => fun
    | .sg => [Wordlist.mule_sg]
  | .peg => fun
    | .sg => [Wordlist.peg_sg]
  | .shroud => fun
    | .sg => [Wordlist.shroud_sg]

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.dog, Lexemes.wind, Lexemes.sin, Lexemes.sun,
  Lexemes.game, Lexemes.brain, Lexemes.leg, Lexemes.shoulder, Lexemes.rope, Lexemes.mule,
  Lexemes.peg, Lexemes.shroud]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [dog_sg, wind_sg, sin_sg, sun_sg, game_sg, brain_sg, leg_sg,
  shoulder_sg, rope_sg, mule_sg, peg_sg, shroud_sg]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- Every relation the sources assert between forms. -/
def relations : List (FormRelation (Form Cell)) := []

end McCarthy2005.Wordlist
