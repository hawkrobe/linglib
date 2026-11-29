module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Svenonius2004`: word forms

Auto-generated from `Linglib/Data/Wordlist/Svenonius2004.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Svenonius2004.Wordlist`.
-/

@[expose] public section

namespace Svenonius2004.Wordlist

open CLDF.Wordlist

/-- The features of a cell, its Universal Dependencies features. -/
abbrev Features := UD.MorphFeatures

/-- The cells of the source's tables. -/
inductive Cell where
  /-- The infinitive cell, `VerbForm=Inf`. -/
  | inf
  /-- The 1sg.prs cell, `Tense=Pres|Number=Sing|Person=1`. -/
  | prs_1sg
  /-- The past cell, `Tense=Past`. -/
  | pst
  /-- The pst.pl cell, `Tense=Past|Number=Plur`. -/
  | pst_pl
  deriving DecidableEq, Repr, Fintype

/-- The features of each cell. -/
def Cell.features : Cell → Features
  | .inf => { verbForm := ↑UD.VerbForm.Inf }
  | .prs_1sg => { tense := ↑UD.Tense.Pres, number := ↑UD.Number.Sing, person := ↑UD.Person.first }
  | .pst => { tense := ↑UD.Tense.Past }
  | .pst_pl => { tense := ↑UD.Tense.Past, number := ↑UD.Number.Plur }

/-- The cells, in the order of the data. -/
def Cell.all : List Cell := [.inf, .prs_1sg, .pst, .pst_pl]

def Lexemes.zabrosil_throw_into : CLDF.Wordlist.Lexeme :=
  { id := "zabrosil_throw_into", languageId := "russ1263", parameterId := "throw_into",
    pos := ↑UD.UPOS.VERB }

def Lexemes.zabrosil_give_up : CLDF.Wordlist.Lexeme :=
  { id := "zabrosil_give_up", languageId := "russ1263", parameterId := "give_up",
    pos := ↑UD.UPOS.VERB }

def Lexemes.zabrosal_begin_to_throw : CLDF.Wordlist.Lexeme :=
  { id := "zabrosal_begin_to_throw", languageId := "russ1263", parameterId := "begin_to_throw",
    pos := ↑UD.UPOS.VERB }

def Lexemes.povybrasyvatj : CLDF.Wordlist.Lexeme :=
  { id := "povybrasyvatj", languageId := "russ1263", parameterId := "throw_out_one_by_one",
    pos := ↑UD.UPOS.VERB }

def Lexemes.powchodzili : CLDF.Wordlist.Lexeme :=
  { id := "powchodzili", languageId := "poli1260", parameterId := "walk_in_one_by_one",
    pos := ↑UD.UPOS.VERB }

def Lexemes.ponarazkaza : CLDF.Wordlist.Lexeme :=
  { id := "ponarazkaza", languageId := "bulg1262", parameterId := "tell_a_little_of_many",
    pos := ↑UD.UPOS.VERB }

def Lexemes.izponaprerazkaza : CLDF.Wordlist.Lexeme :=
  { id := "izponaprerazkaza", languageId := "bulg1262",
    parameterId := "renarrate_completely_one_by_one_of_many", pos := ↑UD.UPOS.VERB }

def Lexemes.zakuritj : CLDF.Wordlist.Lexeme :=
  { id := "zakuritj", languageId := "russ1263", parameterId := "start_smoking",
    pos := ↑UD.UPOS.VERB }

def Lexemes.pocitatj : CLDF.Wordlist.Lexeme :=
  { id := "pocitatj", languageId := "russ1263", parameterId := "read_for_a_little_while",
    pos := ↑UD.UPOS.VERB }

/-- The lexemes of the data. -/
inductive Lexeme where
  | zabrosil_throw_into
  | zabrosil_give_up
  | zabrosal_begin_to_throw
  | povybrasyvatj
  | powchodzili
  | ponarazkaza
  | izponaprerazkaza
  | zakuritj
  | pocitatj
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .zabrosil_throw_into => Lexemes.zabrosil_throw_into
  | .zabrosil_give_up => Lexemes.zabrosil_give_up
  | .zabrosal_begin_to_throw => Lexemes.zabrosal_begin_to_throw
  | .povybrasyvatj => Lexemes.povybrasyvatj
  | .powchodzili => Lexemes.powchodzili
  | .ponarazkaza => Lexemes.ponarazkaza
  | .izponaprerazkaza => Lexemes.izponaprerazkaza
  | .zakuritj => Lexemes.zakuritj
  | .pocitatj => Lexemes.pocitatj

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.zabrosil_throw_into, .zabrosil_give_up, .zabrosal_begin_to_throw,
  .povybrasyvatj, .powchodzili, .ponarazkaza, .izponaprerazkaza, .zakuritj, .pocitatj]

def f_1a : Form Cell :=
  { id := "svenonius2004_1a"
    lexeme := Lexemes.zabrosil_throw_into
    cell := .pst
    form := "zabrosil"
    morphs := ["za", "brosil"]
    source := [
      ⟨"svenonius-2004", "(1a)"⟩
    ] }

def f_1b : Form Cell :=
  { id := "svenonius2004_1b"
    lexeme := Lexemes.zabrosil_give_up
    cell := .pst
    form := "zabrosil"
    morphs := ["za", "brosil"]
    source := [
      ⟨"svenonius-2004", "(1b)"⟩
    ] }

def f_1c : Form Cell :=
  { id := "svenonius2004_1c"
    lexeme := Lexemes.zabrosal_begin_to_throw
    cell := .pst
    form := "zabrosal"
    morphs := ["za", "brosal"]
    source := [
      ⟨"svenonius-2004", "(1c)"⟩
    ] }

def f_4a : Form Cell :=
  { id := "svenonius2004_4a"
    lexeme := Lexemes.povybrasyvatj
    cell := .inf
    form := "povybrasyvatj"
    morphs := ["po", "vy", "brasyvatj"]
    source := [
      ⟨"svenonius-2004", "(4a)"⟩
    ] }

def f_4b : Form Cell :=
  { id := "svenonius2004_4b"
    lexeme := Lexemes.povybrasyvatj
    cell := .inf
    form := "vypobrasyvatj"
    morphs := ["vy", "po", "brasyvatj"]
    judgment := .ungrammatical
    source := [
      ⟨"svenonius-2004", "(4b)"⟩
    ] }

def f_4c : Form Cell :=
  { id := "svenonius2004_4c"
    lexeme := Lexemes.powchodzili
    cell := .pst_pl
    form := "powchodzili"
    morphs := ["po", "w", "chodzili"]
    source := [
      ⟨"svenonius-2004", "(4c)"⟩
    ] }

def f_4d : Form Cell :=
  { id := "svenonius2004_4d"
    lexeme := Lexemes.powchodzili
    cell := .pst_pl
    form := "wpochodzili"
    morphs := ["w", "po", "chodzili"]
    judgment := .ungrammatical
    source := [
      ⟨"svenonius-2004", "(4d)"⟩
    ] }

def f_3a : Form Cell :=
  { id := "svenonius2004_3a"
    lexeme := Lexemes.ponarazkaza
    cell := .prs_1sg
    form := "ponarazkaža"
    morphs := ["po", "na", "razkaža"]
    source := [
      ⟨"istratkova-2004", "Table 1"⟩,
      ⟨"svenonius-2004", "(3a)"⟩
    ] }

def f_3e : Form Cell :=
  { id := "svenonius2004_3e"
    lexeme := Lexemes.izponaprerazkaza
    cell := .prs_1sg
    form := "izponaprerazkaža"
    morphs := ["iz", "po", "na", "pre", "razkaža"]
    source := [
      ⟨"istratkova-2004", "Table 1"⟩,
      ⟨"svenonius-2004", "(3e)"⟩
    ] }

def f_58za : Form Cell :=
  { id := "svenonius2004_58za"
    lexeme := Lexemes.zakuritj
    cell := .inf
    form := "zakuritj"
    morphs := ["za", "kuritj"]
    source := [
      ⟨"svenonius-2004", "§4.1 (58) discussion"⟩
    ] }

def f_58za_alt : Form Cell :=
  { id := "svenonius2004_58za_alt"
    lexeme := Lexemes.zakuritj
    cell := .inf
    form := "zakurivatj"
    morphs := ["za", "kurivatj"]
    judgment := .ungrammatical
    source := [
      ⟨"svenonius-2004", "§4.1 (58) discussion"⟩
    ] }

def f_58po : Form Cell :=
  { id := "svenonius2004_58po"
    lexeme := Lexemes.pocitatj
    cell := .inf
    form := "počitatj"
    morphs := ["po", "čitatj"]
    source := [
      ⟨"svenonius-2004", "§4.1 (58) discussion"⟩
    ] }

def f_58po_alt : Form Cell :=
  { id := "svenonius2004_58po_alt"
    lexeme := Lexemes.pocitatj
    cell := .inf
    form := "počityvatj"
    morphs := ["po", "čityvatj"]
    source := [
      ⟨"svenonius-2004", "§4.1 (58) discussion"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .zabrosil_throw_into => fun
    | .pst => [Wordlist.f_1a]
    | _ => []
  | .zabrosil_give_up => fun
    | .pst => [Wordlist.f_1b]
    | _ => []
  | .zabrosal_begin_to_throw => fun
    | .pst => [Wordlist.f_1c]
    | _ => []
  | .povybrasyvatj => fun
    | .inf => [Wordlist.f_4a]
    | _ => []
  | .powchodzili => fun
    | .pst_pl => [Wordlist.f_4c]
    | _ => []
  | .ponarazkaza => fun
    | .prs_1sg => [Wordlist.f_3a]
    | _ => []
  | .izponaprerazkaza => fun
    | .prs_1sg => [Wordlist.f_3e]
    | _ => []
  | .zakuritj => fun
    | .inf => [Wordlist.f_58za]
    | _ => []
  | .pocitatj => fun
    | .inf => [Wordlist.f_58po, Wordlist.f_58po_alt]
    | _ => []

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | .povybrasyvatj => fun
    | .inf => [Wordlist.f_4b]
    | _ => []
  | .powchodzili => fun
    | .pst_pl => [Wordlist.f_4d]
    | _ => []
  | .zakuritj => fun
    | .inf => [Wordlist.f_58za_alt]
    | _ => []
  | _ => fun _ => []

/-- The relations the sources assert between forms. -/
inductive Relation where
  /-- The relation the source names `imperfective`. -/
  | imperfective
  deriving DecidableEq, Repr, Fintype

/-- The source's name for each relation. -/
def Relation.label : Relation → String
  | .imperfective => "imperfective"

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.zabrosil_throw_into, Lexemes.zabrosil_give_up,
  Lexemes.zabrosal_begin_to_throw, Lexemes.povybrasyvatj, Lexemes.powchodzili, Lexemes.ponarazkaza,
  Lexemes.izponaprerazkaza, Lexemes.zakuritj, Lexemes.pocitatj]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [f_1a, f_1b, f_1c, f_4a, f_4c, f_3a, f_3e, f_58za, f_58po, f_58po_alt]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := [f_4b, f_4d, f_58za_alt]

/-- The rows of each relation, in the order of the data. -/
def Relation.rows : Relation → List (FormRelation Relation (Form Cell))
  | .imperfective => [
    { id := "svenonius2004_r_58za_alt_imperfective", form := Wordlist.f_58za,
      target := Wordlist.f_58za_alt, relation := .imperfective, source := [
        ⟨"svenonius-2004", "§4.1 (58) discussion"⟩
      ] },
    { id := "svenonius2004_r_58po_alt_imperfective", form := Wordlist.f_58po,
      target := Wordlist.f_58po_alt, relation := .imperfective, source := [
        ⟨"svenonius-2004", "§4.1 (58) discussion"⟩
      ] }]

/-- Every relation the sources assert between forms, relation by relation. -/
def relations : List (FormRelation Relation (Form Cell)) :=
  [.imperfective].flatMap Relation.rows

end Svenonius2004.Wordlist
