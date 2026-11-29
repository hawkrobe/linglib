module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `HeinzLai2013`: word forms

Auto-generated from `Linglib/Data/Wordlist/HeinzLai2013.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
HeinzLai2013.Wordlist`.
-/

@[expose] public section

namespace HeinzLai2013.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.rope_gen : CLDF.Wordlist.Lexeme :=
  { id := "rope_gen", languageId := "nucl1301", parameterId := "rope_gen" }

def Lexemes.hand_gen : CLDF.Wordlist.Lexeme :=
  { id := "hand_gen", languageId := "nucl1301", parameterId := "hand_gen" }

def Lexemes.end_gen : CLDF.Wordlist.Lexeme :=
  { id := "end_gen", languageId := "nucl1301", parameterId := "end_gen" }

def Lexemes.stamp_gen : CLDF.Wordlist.Lexeme :=
  { id := "stamp_gen", languageId := "nucl1301", parameterId := "stamp_gen" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | rope_gen
  | hand_gen
  | end_gen
  | stamp_gen
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .rope_gen => Lexemes.rope_gen
  | .hand_gen => Lexemes.hand_gen
  | .end_gen => Lexemes.end_gen
  | .stamp_gen => Lexemes.stamp_gen

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.rope_gen, .hand_gen, .end_gen, .stamp_gen]

def ipin : Form Cell :=
  { id := "heinzlai2013_ipin"
    lexeme := Lexemes.rope_gen
    cell := ()
    form := "ipin"
    segments := ["i", "p", "i", "n"]
    source := [
      ⟨"heinz-lai-2013", "Table 1a"⟩,
      ⟨"heinz-lai-2013", "Table 2a"⟩
    ] }

def elin : Form Cell :=
  { id := "heinzlai2013_elin"
    lexeme := Lexemes.hand_gen
    cell := ()
    form := "elin"
    segments := ["e", "l", "i", "n"]
    source := [
      ⟨"heinz-lai-2013", "Table 1b"⟩,
      ⟨"heinz-lai-2013", "Table 2a"⟩
    ] }

def sonun : Form Cell :=
  { id := "heinzlai2013_sonun"
    lexeme := Lexemes.end_gen
    cell := ()
    form := "sonun"
    segments := ["s", "o", "n", "u", "n"]
    source := [
      ⟨"heinz-lai-2013", "Table 1c"⟩,
      ⟨"heinz-lai-2013", "Table 2a"⟩
    ] }

def pulun : Form Cell :=
  { id := "heinzlai2013_pulun"
    lexeme := Lexemes.stamp_gen
    cell := ()
    form := "pulun"
    segments := ["p", "u", "l", "u", "n"]
    source := [
      ⟨"heinz-lai-2013", "Table 1d"⟩,
      ⟨"heinz-lai-2013", "Table 2a"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .rope_gen => fun _ => [Wordlist.ipin]
  | .hand_gen => fun _ => [Wordlist.elin]
  | .end_gen => fun _ => [Wordlist.sonun]
  | .stamp_gen => fun _ => [Wordlist.pulun]

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- The source's analysis of a form, its parse rather than data. -/
structure Analysis where
  /-- The form analysed. -/
  form : Form Cell
  /-- The `Underlying` column. -/
  underlying : String
  deriving DecidableEq, Repr

def ipin.analysis : Analysis :=
  { form := ipin,
    underlying := "/ip-un/" }

def elin.analysis : Analysis :=
  { form := elin,
    underlying := "/el-un/" }

def sonun.analysis : Analysis :=
  { form := sonun,
    underlying := "/son-un/" }

def pulun.analysis : Analysis :=
  { form := pulun,
    underlying := "/pul-un/" }

/-- The source's analyses of the forms it accepts of a lexeme in a cell, in the order of
`Lexeme.forms`. -/
def Lexeme.analyses : Lexeme → Cell → List Analysis
  | .rope_gen => fun _ => [Wordlist.ipin.analysis]
  | .hand_gen => fun _ => [Wordlist.elin.analysis]
  | .end_gen => fun _ => [Wordlist.sonun.analysis]
  | .stamp_gen => fun _ => [Wordlist.pulun.analysis]

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.rope_gen, Lexemes.hand_gen, Lexemes.end_gen,
  Lexemes.stamp_gen]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [ipin, elin, sonun, pulun]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- Every relation the sources assert between forms. -/
def relations : List (FormRelation (Form Cell)) := []

/-- Every analysis of the data. -/
def analyses : List Analysis := [ipin.analysis, elin.analysis, sonun.analysis, pulun.analysis]

end HeinzLai2013.Wordlist
