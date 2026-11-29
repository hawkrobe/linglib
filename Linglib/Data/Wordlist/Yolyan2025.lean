module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Yolyan2025`: word forms

Auto-generated from `Linglib/Data/Wordlist/Yolyan2025.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Yolyan2025.Wordlist`.
-/

@[expose] public section

namespace Yolyan2025.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.they_will_arrive : CLDF.Wordlist.Lexeme :=
  { id := "they_will_arrive", languageId := "bemb1257", parameterId := "they_will_arrive" }

def Lexemes.they_will_introduce_him_her : CLDF.Wordlist.Lexeme :=
  { id := "they_will_introduce_him_her", languageId := "bemb1257",
    parameterId := "they_will_introduce_him_her" }

def Lexemes.they_will_hate : CLDF.Wordlist.Lexeme :=
  { id := "they_will_hate", languageId := "bemb1257", parameterId := "they_will_hate" }

def Lexemes.they_will_introduce_them : CLDF.Wordlist.Lexeme :=
  { id := "they_will_introduce_them", languageId := "bemb1257",
    parameterId := "they_will_introduce_them" }

def Lexemes.to_pierce : CLDF.Wordlist.Lexeme :=
  { id := "to_pierce", languageId := "bemb1257", parameterId := "to_pierce" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | they_will_arrive
  | they_will_introduce_him_her
  | they_will_hate
  | they_will_introduce_them
  | to_pierce
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .they_will_arrive => Lexemes.they_will_arrive
  | .they_will_introduce_him_her => Lexemes.they_will_introduce_him_her
  | .they_will_hate => Lexemes.they_will_hate
  | .they_will_introduce_them => Lexemes.they_will_introduce_them
  | .to_pierce => Lexemes.to_pierce

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.they_will_arrive, .they_will_introduce_him_her, .they_will_hate,
  .they_will_introduce_them, .to_pierce]

def f_2_11a_1 : Form Cell :=
  { id := "yolyan2025_2_11a_1"
    lexeme := Lexemes.they_will_arrive
    cell := ()
    form := "bá-ká-fík-á"
    segments := ["b", "á", "+", "k", "á", "+", "f", "í", "k", "+", "á"]
    source := [
      ⟨"yolyan-2025", "Example 2.11 (a)"⟩
    ] }

def f_2_11a_2 : Form Cell :=
  { id := "yolyan2025_2_11a_2"
    lexeme := Lexemes.they_will_introduce_him_her
    cell := ()
    form := "bá-ká-mú-lóndólól-á"
    segments := ["b", "á", "+", "k", "á", "+", "m", "ú", "+", "l", "ó", "n", "d", "ó", "l", "ó",
      "l", "+", "á"]
    source := [
      ⟨"yolyan-2025", "Example 2.11 (a)"⟩
    ] }

def f_2_11b_1 : Form Cell :=
  { id := "yolyan2025_2_11b_1"
    lexeme := Lexemes.they_will_hate
    cell := ()
    form := "bá-ká-pát-à kó"
    segments := ["b", "á", "+", "k", "á", "+", "p", "á", "t", "+", "à", "_", "k", "ó"]
    source := [
      ⟨"yolyan-2025", "Example 2.11 (b)"⟩
    ] }

def f_2_11b_2 : Form Cell :=
  { id := "yolyan2025_2_11b_2"
    lexeme := Lexemes.they_will_introduce_them
    cell := ()
    form := "bá-ká-ló-òndòlòl-à kó"
    segments := ["b", "á", "+", "k", "á", "+", "l", "ó", "+", "ò", "n", "d", "ò", "l", "ò", "l",
      "+", "à", "_", "k", "ó"]
    source := [
      ⟨"yolyan-2025", "Example 2.11 (b)"⟩
    ] }

def f_2_11c : Form Cell :=
  { id := "yolyan2025_2_11c"
    lexeme := Lexemes.to_pierce
    cell := ()
    form := "ù-kù-tùl-à"
    segments := ["ù", "+", "k", "ù", "+", "t", "ù", "l", "+", "à"]
    source := [
      ⟨"yolyan-2025", "Example 2.11 (c)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .they_will_arrive => fun _ => [Wordlist.f_2_11a_1]
  | .they_will_introduce_him_her => fun _ => [Wordlist.f_2_11a_2]
  | .they_will_hate => fun _ => [Wordlist.f_2_11b_1]
  | .they_will_introduce_them => fun _ => [Wordlist.f_2_11b_2]
  | .to_pierce => fun _ => [Wordlist.f_2_11c]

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

def f_2_11a_1.analysis : Analysis :=
  { form := f_2_11a_1,
    underlying := "/bá-ka-fik-a/" }

def f_2_11a_2.analysis : Analysis :=
  { form := f_2_11a_2,
    underlying := "/bá-ka-mu-londolol-a/" }

def f_2_11b_1.analysis : Analysis :=
  { form := f_2_11b_1,
    underlying := "/bá-ka-pat-a kó/" }

def f_2_11b_2.analysis : Analysis :=
  { form := f_2_11b_2,
    underlying := "/bá-ka-londolol-a kó/" }

def f_2_11c.analysis : Analysis :=
  { form := f_2_11c,
    underlying := "/u-ku-tul-a/" }

/-- The source's analyses of the forms it accepts of a lexeme in a cell, in the order of
`Lexeme.forms`. -/
def Lexeme.analyses : Lexeme → Cell → List Analysis
  | .they_will_arrive => fun _ => [Wordlist.f_2_11a_1.analysis]
  | .they_will_introduce_him_her => fun _ => [Wordlist.f_2_11a_2.analysis]
  | .they_will_hate => fun _ => [Wordlist.f_2_11b_1.analysis]
  | .they_will_introduce_them => fun _ => [Wordlist.f_2_11b_2.analysis]
  | .to_pierce => fun _ => [Wordlist.f_2_11c.analysis]

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.they_will_arrive,
  Lexemes.they_will_introduce_him_her, Lexemes.they_will_hate, Lexemes.they_will_introduce_them,
  Lexemes.to_pierce]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [f_2_11a_1, f_2_11a_2, f_2_11b_1, f_2_11b_2, f_2_11c]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- Every relation the sources assert between forms. -/
def relations : List (FormRelation (Form Cell)) := []

/-- Every analysis of the data. -/
def analyses : List Analysis := [f_2_11a_1.analysis, f_2_11a_2.analysis, f_2_11b_1.analysis,
  f_2_11b_2.analysis, f_2_11c.analysis]

end Yolyan2025.Wordlist
