module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Steriade1997`: word forms

Auto-generated from `Linglib/Data/Wordlist/Steriade1997.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Steriade1997.Wordlist`.
-/

@[expose] public section

namespace Steriade1997.Wordlist

open CLDF.Wordlist

/-- The values of `Sandhi` the source distinguishes. -/
inductive Sandhi where
  /-- The form a prenominal adjective takes before a vowel-initial noun (2), `liaison` in the
  source. -/
  | liaison
  deriving DecidableEq, Repr

/-- The values of `Category` the source distinguishes. -/
inductive Category where
  /-- The lexical category of a stem occurring in a verb ((17), p. 16), `verb` in the source. -/
  | verb
  /-- The lexical category of a stem occurring in an adjective ((17)), `adjective` in the source. -/
  | adjective
  deriving DecidableEq, Repr

/-- The features of a cell: its Universal Dependencies features and the features UD lacks. -/
structure Features extends UD.MorphFeatures where
  /-- The `Sandhi` feature. -/
  sandhi : Option Sandhi := none
  /-- The `Category` feature. -/
  category : Option Category := none
  deriving DecidableEq, Repr

/-- The cells of the source's tables. -/
inductive Cell where
  /-- The masculine cell, `Gender=Masc`. -/
  | masc
  /-- The feminine cell, `Gender=Fem`. -/
  | fem
  /-- The masculine liaison cell, `Gender=Masc|Sandhi=liaison`. -/
  | masc_liaison
  /-- The verbal stem cell, `Category=verb`. -/
  | verb
  /-- The adjectival stem cell, `Category=adjective`. -/
  | adj
  deriving DecidableEq, Repr, Fintype

/-- The features of each cell. -/
def Cell.features : Cell → Features
  | .masc => { gender := ↑UD.Gender.Masc }
  | .fem => { gender := ↑UD.Gender.Fem }
  | .masc_liaison => { gender := ↑UD.Gender.Masc, sandhi := ↑Sandhi.liaison }
  | .verb => { category := ↑Category.verb }
  | .adj => { category := ↑Category.adjective }

/-- The cells, in the order of the data. -/
def Cell.all : List Cell := [.masc, .fem, .masc_liaison, .verb, .adj]

def Lexemes.vain : CLDF.Wordlist.Lexeme :=
  { id := "vain", languageId := "stan1290", parameterId := "vain", label := "vain",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.joli : CLDF.Wordlist.Lexeme :=
  { id := "joli", languageId := "stan1290", parameterId := "pretty", label := "joli",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.remedy : CLDF.Wordlist.Lexeme :=
  { id := "remedy", languageId := "stan1293", parameterId := "remedy", label := "remedy",
    pos := ↑UD.UPOS.VERB }

def Lexemes.parody : CLDF.Wordlist.Lexeme :=
  { id := "parody", languageId := "stan1293", parameterId := "parody", label := "parody",
    pos := ↑UD.UPOS.VERB }

def Lexemes.remediable : CLDF.Wordlist.Lexeme :=
  { id := "remediable", languageId := "stan1293", parameterId := "remediable",
    label := "remediable", pos := ↑UD.UPOS.ADJ }

def Lexemes.parodiable : CLDF.Wordlist.Lexeme :=
  { id := "parodiable", languageId := "stan1293", parameterId := "parodiable",
    label := "parodiable", pos := ↑UD.UPOS.ADJ }

/-- The lexemes of the data. -/
inductive Lexeme where
  | vain
  | joli
  | remedy
  | parody
  | remediable
  | parodiable
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .vain => Lexemes.vain
  | .joli => Lexemes.joli
  | .remedy => Lexemes.remedy
  | .parody => Lexemes.parody
  | .remediable => Lexemes.remediable
  | .parodiable => Lexemes.parodiable

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.vain, .joli, .remedy, .parody, .remediable, .parodiable]

def vain_masc : Form (Option Cell) :=
  { id := "steriade1997_vain_masc"
    lexeme := Lexemes.vain
    cell := some .masc
    form := "vɛ̃"
    segments := ["v", "ɛ̃"]
    source := [
      ⟨"steriade-1997", "(3b)"⟩,
      ⟨"steriade-1997", "(8b)"⟩
    ] }

def vain_fem : Form (Option Cell) :=
  { id := "steriade1997_vain_fem"
    lexeme := Lexemes.vain
    cell := some .fem
    form := "vɛn"
    segments := ["v", "ɛ", "n"]
    source := [
      ⟨"steriade-1997", "(3b)"⟩,
      ⟨"steriade-1997", "(8b)"⟩
    ] }

def vain_espoir : Form (Option Cell) :=
  { id := "steriade1997_vain_espoir"
    lexeme := Lexemes.vain
    cell := some .masc_liaison
    form := "vɛ̃n ɛspwaʁ"
    segments := ["v", "ɛ̃", "n", "_", "ɛ", "s", "p", "w", "a", "ʁ"]
    source := [
      ⟨"steriade-1997", "(3b)"⟩,
      ⟨"steriade-1997", "(8b)"⟩,
      ⟨"steriade-1997", "(10)"⟩
    ] }

def vain_espoir_fem : Form (Option Cell) :=
  { id := "steriade1997_vain_espoir_fem"
    lexeme := Lexemes.vain
    cell := some .masc_liaison
    form := "vɛn ɛspwaʁ"
    segments := ["v", "ɛ", "n", "_", "ɛ", "s", "p", "w", "a", "ʁ"]
    source := [
      ⟨"steriade-1997", "(8b)"⟩,
      ⟨"steriade-1997", "(10)"⟩
    ] }

def joli_masc : Form (Option Cell) :=
  { id := "steriade1997_joli_masc"
    lexeme := Lexemes.joli
    cell := some .masc
    form := "ʒoli"
    segments := ["ʒ", "o", "l", "i"]
    source := [
      ⟨"steriade-1997", "(8a)"⟩
    ] }

def joli_fem : Form (Option Cell) :=
  { id := "steriade1997_joli_fem"
    lexeme := Lexemes.joli
    cell := some .fem
    form := "ʒoli"
    segments := ["ʒ", "o", "l", "i"]
    source := [
      ⟨"steriade-1997", "(8a)"⟩
    ] }

def joli_enfant : Form (Option Cell) :=
  { id := "steriade1997_joli_enfant"
    lexeme := Lexemes.joli
    cell := some .masc_liaison
    form := "ʒoli ɑ̃fɑ̃"
    segments := ["ʒ", "o", "l", "i", "_", "ɑ̃", "f", "ɑ̃"]
    source := [
      ⟨"steriade-1997", "(8a)"⟩
    ] }

def jolit_enfant : Form (Option Cell) :=
  { id := "steriade1997_jolit_enfant"
    lexeme := Lexemes.joli
    cell := some .masc_liaison
    form := "ʒolit ɑ̃fɑ̃"
    segments := ["ʒ", "o", "l", "i", "t", "_", "ɑ̃", "f", "ɑ̃"]
    judgment := .ungrammatical
    source := [
      ⟨"steriade-1997", "(8a)"⟩
    ] }

def remedy : Form (Option Cell) :=
  { id := "steriade1997_remedy"
    lexeme := Lexemes.remedy
    cell := some .verb
    form := "rɛ́məɾi"
    segments := ["r", "ɛ́", "m", "ə", "ɾ", "i"]
    source := [
      ⟨"steriade-1997", "(13)"⟩
    ] }

def remedial_stem : Form (Option Cell) :=
  { id := "steriade1997_remedial_stem"
    lexeme := Lexemes.remedy
    cell := some .adj
    form := "rəmídi-"
    segments := ["r", "ə", "m", "í", "d", "i"]
    source := [
      ⟨"steriade-1997", "(13)"⟩
    ] }

def parody : Form (Option Cell) :=
  { id := "steriade1997_parody"
    lexeme := Lexemes.parody
    cell := some .verb
    form := "pǽrəɾi"
    segments := ["p", "ǽ", "r", "ə", "ɾ", "i"]
    source := [
      ⟨"steriade-1997", "(13)"⟩
    ] }

def remediable : Form (Option Cell) :=
  { id := "steriade1997_remediable"
    lexeme := Lexemes.remediable
    cell := none
    form := "rəmídiəbl̩"
    segments := ["r", "ə", "m", "í", "d", "i", "+", "ə", "b", "l̩"]
    morphs := ["rəmídi", "əbl̩"]
    source := [
      ⟨"steriade-1997", "(14)"⟩
    ] }

def parodiable : Form (Option Cell) :=
  { id := "steriade1997_parodiable"
    lexeme := Lexemes.parodiable
    cell := none
    form := "pəródiəbl̩"
    segments := ["p", "ə", "r", "ó", "d", "i", "+", "ə", "b", "l̩"]
    morphs := ["pəródi", "əbl̩"]
    judgment := .ungrammatical
    source := [
      ⟨"steriade-1997", "(14)"⟩,
      ⟨"steriade-1997", "(16b)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → (Option Cell) → List (Form (Option Cell))
  | .vain => fun
    | some .masc => [Wordlist.vain_masc]
    | some .fem => [Wordlist.vain_fem]
    | some .masc_liaison => [Wordlist.vain_espoir, Wordlist.vain_espoir_fem]
    | _ => []
  | .joli => fun
    | some .masc => [Wordlist.joli_masc]
    | some .fem => [Wordlist.joli_fem]
    | some .masc_liaison => [Wordlist.joli_enfant]
    | _ => []
  | .remedy => fun
    | some .verb => [Wordlist.remedy]
    | some .adj => [Wordlist.remedial_stem]
    | _ => []
  | .parody => fun
    | some .verb => [Wordlist.parody]
    | _ => []
  | .remediable => fun
    | none => [Wordlist.remediable]
    | _ => []
  | _ => fun _ => []

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → (Option Cell) → List (Form (Option Cell))
  | .joli => fun
    | some .masc_liaison => [Wordlist.jolit_enfant]
    | _ => []
  | .parodiable => fun
    | none => [Wordlist.parodiable]
    | _ => []
  | _ => fun _ => []

/-- The relations the sources assert between forms. -/
inductive Relation where
  /-- The relation the source names `able`. -/
  | able
  deriving DecidableEq, Repr, Fintype

/-- The source's name for each relation. -/
def Relation.label : Relation → String
  | .able => "able"

def vain_listed.paradigm : Paradigm (Option Cell) :=
  { id := "vain_listed", lexeme := Lexemes.vain,
    forms := [vain_masc, vain_fem],
    source := [
      ⟨"steriade-1997", "(8b)"⟩,
      ⟨"steriade-1997", "(10)"⟩
    ] }

def joli_listed.paradigm : Paradigm (Option Cell) :=
  { id := "joli_listed", lexeme := Lexemes.joli,
    forms := [joli_masc, joli_fem],
    source := [
      ⟨"steriade-1997", "(8a)"⟩
    ] }

def remedy_listed.paradigm : Paradigm (Option Cell) :=
  { id := "remedy_listed", lexeme := Lexemes.remedy,
    forms := [remedy, remedial_stem],
    source := [
      ⟨"steriade-1997", "(13)"⟩,
      ⟨"steriade-1997", "(16a)"⟩,
      ⟨"steriade-1997", "(17)"⟩
    ] }

def parody_listed.paradigm : Paradigm (Option Cell) :=
  { id := "parody_listed", lexeme := Lexemes.parody,
    forms := [parody],
    source := [
      ⟨"steriade-1997", "(13)"⟩,
      ⟨"steriade-1997", "(16b)"⟩
    ] }

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.vain, Lexemes.joli, Lexemes.remedy,
  Lexemes.parody, Lexemes.remediable, Lexemes.parodiable]

/-- Every form the sources accept. -/
def all : List (Form (Option Cell)) := [vain_masc, vain_fem, vain_espoir, vain_espoir_fem,
  joli_masc, joli_fem, joli_enfant, remedy, remedial_stem, parody, remediable]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form (Option Cell)) := [jolit_enfant, parodiable]

/-- The rows of each relation, in the order of the data. -/
def Relation.rows : Relation → List (FormRelation Relation (Form (Option Cell)))
  | .able => [
    { id := "remedy_remediable", form := Wordlist.remedy, target := Wordlist.remediable,
      relation := .able, source := [
        ⟨"steriade-1997", "(14)"⟩
      ] },
    { id := "parody_parodiable", form := Wordlist.parody, target := Wordlist.parodiable,
      relation := .able, source := [
        ⟨"steriade-1997", "(14)"⟩,
        ⟨"steriade-1997", "(16b)"⟩
      ] }]

/-- Every relation the sources assert between forms, relation by relation. -/
def relations : List (FormRelation Relation (Form (Option Cell))) :=
  [.able].flatMap Relation.rows

/-- Every paradigm of the data. -/
def paradigms : List (Paradigm (Option Cell)) := [vain_listed.paradigm, joli_listed.paradigm,
  remedy_listed.paradigm, parody_listed.paradigm]

end Steriade1997.Wordlist
