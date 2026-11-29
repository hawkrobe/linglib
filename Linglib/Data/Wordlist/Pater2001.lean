module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Pater2001`: word forms

Auto-generated from `Linglib/Data/Wordlist/Pater2001.json` by `scripts/gen_wordlist.py`. Do not edit
by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Pater2001.Wordlist`.
-/

@[expose] public section

namespace Pater2001.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.paksa : CLDF.Wordlist.Lexeme :=
  { id := "paksa", languageId := "indo1316", parameterId := "paksa" }

def Lexemes.memaksa : CLDF.Wordlist.Lexeme :=
  { id := "memaksa", languageId := "indo1316", parameterId := "memaksa" }

def Lexemes.buat : CLDF.Wordlist.Lexeme :=
  { id := "buat", languageId := "indo1316", parameterId := "buat" }

def Lexemes.membuat : CLDF.Wordlist.Lexeme :=
  { id := "membuat", languageId := "indo1316", parameterId := "membuat" }

def Lexemes.empat : CLDF.Wordlist.Lexeme :=
  { id := "empat", languageId := "indo1316", parameterId := "empat" }

def Lexemes.pilih : CLDF.Wordlist.Lexeme :=
  { id := "pilih", languageId := "indo1316", parameterId := "pilih" }

def Lexemes.memilih : CLDF.Wordlist.Lexeme :=
  { id := "memilih", languageId := "indo1316", parameterId := "memilih" }

def Lexemes.beli : CLDF.Wordlist.Lexeme :=
  { id := "beli", languageId := "indo1316", parameterId := "beli" }

def Lexemes.membeli : CLDF.Wordlist.Lexeme :=
  { id := "membeli", languageId := "indo1316", parameterId := "membeli" }

def Lexemes.besar : CLDF.Wordlist.Lexeme :=
  { id := "besar", languageId := "indo1316", parameterId := "besar" }

def Lexemes.memperbesar : CLDF.Wordlist.Lexeme :=
  { id := "memperbesar", languageId := "indo1316", parameterId := "memperbesar" }

def Lexemes.baru : CLDF.Wordlist.Lexeme :=
  { id := "baru", languageId := "muna1247", parameterId := "baru" }

def Lexemes.baru_irr : CLDF.Wordlist.Lexeme :=
  { id := "baru_irr", languageId := "muna1247", parameterId := "baru_irr" }

def Lexemes.bala : CLDF.Wordlist.Lexeme :=
  { id := "bala", languageId := "muna1247", parameterId := "bala" }

def Lexemes.bala_irr : CLDF.Wordlist.Lexeme :=
  { id := "bala_irr", languageId := "muna1247", parameterId := "bala_irr" }

def Lexemes.pili : CLDF.Wordlist.Lexeme :=
  { id := "pili", languageId := "muna1247", parameterId := "pili" }

def Lexemes.mili : CLDF.Wordlist.Lexeme :=
  { id := "mili", languageId := "muna1247", parameterId := "mili" }

def Lexemes.futaa : CLDF.Wordlist.Lexeme :=
  { id := "futaa", languageId := "muna1247", parameterId := "futaa" }

def Lexemes.mutaa : CLDF.Wordlist.Lexeme :=
  { id := "mutaa", languageId := "muna1247", parameterId := "mutaa" }

def Lexemes.waa : CLDF.Wordlist.Lexeme :=
  { id := "waa", languageId := "muna1247", parameterId := "waa" }

def Lexemes.maa : CLDF.Wordlist.Lexeme :=
  { id := "maa", languageId := "muna1247", parameterId := "maa" }

def Lexemes.wanu : CLDF.Wordlist.Lexeme :=
  { id := "wanu", languageId := "muna1247", parameterId := "wanu" }

def Lexemes.wanu_irr : CLDF.Wordlist.Lexeme :=
  { id := "wanu_irr", languageId := "muna1247", parameterId := "wanu_irr" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | paksa
  | memaksa
  | buat
  | membuat
  | empat
  | pilih
  | memilih
  | beli
  | membeli
  | besar
  | memperbesar
  | baru
  | baru_irr
  | bala
  | bala_irr
  | pili
  | mili
  | futaa
  | mutaa
  | waa
  | maa
  | wanu
  | wanu_irr
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .paksa => Lexemes.paksa
  | .memaksa => Lexemes.memaksa
  | .buat => Lexemes.buat
  | .membuat => Lexemes.membuat
  | .empat => Lexemes.empat
  | .pilih => Lexemes.pilih
  | .memilih => Lexemes.memilih
  | .beli => Lexemes.beli
  | .membeli => Lexemes.membeli
  | .besar => Lexemes.besar
  | .memperbesar => Lexemes.memperbesar
  | .baru => Lexemes.baru
  | .baru_irr => Lexemes.baru_irr
  | .bala => Lexemes.bala
  | .bala_irr => Lexemes.bala_irr
  | .pili => Lexemes.pili
  | .mili => Lexemes.mili
  | .futaa => Lexemes.futaa
  | .mutaa => Lexemes.mutaa
  | .waa => Lexemes.waa
  | .maa => Lexemes.maa
  | .wanu => Lexemes.wanu
  | .wanu_irr => Lexemes.wanu_irr

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.paksa, .memaksa, .buat, .membuat, .empat, .pilih, .memilih, .beli,
  .membeli, .besar, .memperbesar, .baru, .baru_irr, .bala, .bala_irr, .pili, .mili, .futaa, .mutaa,
  .waa, .maa, .wanu, .wanu_irr]

def paksa : Form Cell :=
  { id := "pater2001_paksa"
    lexeme := Lexemes.paksa
    cell := ()
    form := "paksa"
    segments := ["p", "a", "k", "s", "a"]
    source := [
      ⟨"pater-2001", "(3)"⟩
    ] }

def memaksa : Form Cell :=
  { id := "pater2001_memaksa"
    lexeme := Lexemes.memaksa
    cell := ()
    form := "məmaksa"
    segments := ["m", "ə", "m", "a", "k", "s", "a"]
    source := [
      ⟨"pater-2001", "(3)"⟩
    ] }

def buat : Form Cell :=
  { id := "pater2001_buat"
    lexeme := Lexemes.buat
    cell := ()
    form := "buat"
    segments := ["b", "u", "a", "t"]
    source := [
      ⟨"pater-2001", "(3)"⟩
    ] }

def membuat : Form Cell :=
  { id := "pater2001_membuat"
    lexeme := Lexemes.membuat
    cell := ()
    form := "məmbuat"
    segments := ["m", "ə", "m", "b", "u", "a", "t"]
    source := [
      ⟨"pater-2001", "(3)"⟩
    ] }

def empat : Form Cell :=
  { id := "pater2001_empat"
    lexeme := Lexemes.empat
    cell := ()
    form := "əmpat"
    segments := ["ə", "m", "p", "a", "t"]
    source := [
      ⟨"pater-2001", "(4)"⟩
    ] }

def pilih : Form Cell :=
  { id := "pater2001_pilih"
    lexeme := Lexemes.pilih
    cell := ()
    form := "pilih"
    segments := ["p", "i", "l", "i", "h"]
    source := [
      ⟨"pater-2001", "(38)"⟩
    ] }

def memilih : Form Cell :=
  { id := "pater2001_memilih"
    lexeme := Lexemes.memilih
    cell := ()
    form := "məmilih"
    segments := ["m", "ə", "m", "i", "l", "i", "h"]
    source := [
      ⟨"pater-2001", "(38)"⟩
    ] }

def beli : Form Cell :=
  { id := "pater2001_beli"
    lexeme := Lexemes.beli
    cell := ()
    form := "bəli"
    segments := ["b", "ə", "l", "i"]
    source := [
      ⟨"pater-2001", "(37)"⟩
    ] }

def membeli : Form Cell :=
  { id := "pater2001_membeli"
    lexeme := Lexemes.membeli
    cell := ()
    form := "məmbəli"
    segments := ["m", "ə", "m", "b", "ə", "l", "i"]
    source := [
      ⟨"pater-2001", "(37)"⟩
    ] }

def besar : Form Cell :=
  { id := "pater2001_besar"
    lexeme := Lexemes.besar
    cell := ()
    form := "besar"
    segments := ["b", "ə", "s", "a", "r"]
    source := [
      ⟨"pater-2001", "(25a)"⟩
    ] }

def memperbesar : Form Cell :=
  { id := "pater2001_memperbesar"
    lexeme := Lexemes.memperbesar
    cell := ()
    form := "məmpərbesar"
    segments := ["m", "ə", "m", "p", "ə", "r", "b", "ə", "s", "a", "r"]
    source := [
      ⟨"pater-2001", "(25a)"⟩
    ] }

def baru : Form Cell :=
  { id := "pater2001_baru"
    lexeme := Lexemes.baru
    cell := ()
    form := "baru"
    segments := ["b", "a", "r", "u"]
    source := [
      ⟨"pater-2001", "(11a)"⟩
    ] }

def baru_irr : Form Cell :=
  { id := "pater2001_baru_irr"
    lexeme := Lexemes.baru_irr
    cell := ()
    form := "baru"
    segments := ["b", "a", "r", "u"]
    source := [
      ⟨"pater-2001", "(11a)"⟩
    ] }

def bala : Form Cell :=
  { id := "pater2001_bala"
    lexeme := Lexemes.bala
    cell := ()
    form := "ɓala"
    segments := ["ɓ", "a", "l", "a"]
    source := [
      ⟨"pater-2001", "(11b)"⟩
    ] }

def bala_irr : Form Cell :=
  { id := "pater2001_bala_irr"
    lexeme := Lexemes.bala_irr
    cell := ()
    form := "ɓala"
    segments := ["ɓ", "a", "l", "a"]
    source := [
      ⟨"pater-2001", "(11b)"⟩
    ] }

def pili : Form Cell :=
  { id := "pater2001_pili"
    lexeme := Lexemes.pili
    cell := ()
    form := "pili"
    segments := ["p", "i", "l", "i"]
    source := [
      ⟨"pater-2001", "(11c)"⟩
    ] }

def mili : Form Cell :=
  { id := "pater2001_mili"
    lexeme := Lexemes.mili
    cell := ()
    form := "mili"
    segments := ["m", "i", "l", "i"]
    source := [
      ⟨"pater-2001", "(11c)"⟩
    ] }

def futaa : Form Cell :=
  { id := "pater2001_futaa"
    lexeme := Lexemes.futaa
    cell := ()
    form := "futaa"
    segments := ["f", "u", "t", "a", "a"]
    source := [
      ⟨"pater-2001", "(11d)"⟩
    ] }

def mutaa : Form Cell :=
  { id := "pater2001_mutaa"
    lexeme := Lexemes.mutaa
    cell := ()
    form := "mutaa"
    segments := ["m", "u", "t", "a", "a"]
    source := [
      ⟨"pater-2001", "(11d)"⟩
    ] }

def waa : Form Cell :=
  { id := "pater2001_waa"
    lexeme := Lexemes.waa
    cell := ()
    form := "waa"
    segments := ["w", "a", "a"]
    source := [
      ⟨"pater-2001", "(11e)"⟩
    ] }

def maa : Form Cell :=
  { id := "pater2001_maa"
    lexeme := Lexemes.maa
    cell := ()
    form := "maa"
    segments := ["m", "a", "a"]
    source := [
      ⟨"pater-2001", "(11e)"⟩
    ] }

def wanu : Form Cell :=
  { id := "pater2001_wanu"
    lexeme := Lexemes.wanu
    cell := ()
    form := "wanu"
    segments := ["w", "a", "n", "u"]
    source := [
      ⟨"pater-2001", "(11f)"⟩
    ] }

def wanu_irr : Form Cell :=
  { id := "pater2001_wanu_irr"
    lexeme := Lexemes.wanu_irr
    cell := ()
    form := "wanu"
    segments := ["w", "a", "n", "u"]
    source := [
      ⟨"pater-2001", "(11f)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .paksa => fun _ => [Wordlist.paksa]
  | .memaksa => fun _ => [Wordlist.memaksa]
  | .buat => fun _ => [Wordlist.buat]
  | .membuat => fun _ => [Wordlist.membuat]
  | .empat => fun _ => [Wordlist.empat]
  | .pilih => fun _ => [Wordlist.pilih]
  | .memilih => fun _ => [Wordlist.memilih]
  | .beli => fun _ => [Wordlist.beli]
  | .membeli => fun _ => [Wordlist.membeli]
  | .besar => fun _ => [Wordlist.besar]
  | .memperbesar => fun _ => [Wordlist.memperbesar]
  | .baru => fun _ => [Wordlist.baru]
  | .baru_irr => fun _ => [Wordlist.baru_irr]
  | .bala => fun _ => [Wordlist.bala]
  | .bala_irr => fun _ => [Wordlist.bala_irr]
  | .pili => fun _ => [Wordlist.pili]
  | .mili => fun _ => [Wordlist.mili]
  | .futaa => fun _ => [Wordlist.futaa]
  | .mutaa => fun _ => [Wordlist.mutaa]
  | .waa => fun _ => [Wordlist.waa]
  | .maa => fun _ => [Wordlist.maa]
  | .wanu => fun _ => [Wordlist.wanu]
  | .wanu_irr => fun _ => [Wordlist.wanu_irr]

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- The relations the sources assert between forms. -/
inductive Relation where
  /-- The relation the source names `meN-`. -/
  | meN
  /-- The relation the source names `meN- per-`. -/
  | meNPer
  /-- The relation the source names `-um-`. -/
  | um
  deriving DecidableEq, Repr, Fintype

/-- The source's name for each relation. -/
def Relation.label : Relation → String
  | .meN => "meN-"
  | .meNPer => "meN- per-"
  | .um => "-um-"

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.paksa, Lexemes.memaksa, Lexemes.buat,
  Lexemes.membuat, Lexemes.empat, Lexemes.pilih, Lexemes.memilih, Lexemes.beli, Lexemes.membeli,
  Lexemes.besar, Lexemes.memperbesar, Lexemes.baru, Lexemes.baru_irr, Lexemes.bala,
  Lexemes.bala_irr, Lexemes.pili, Lexemes.mili, Lexemes.futaa, Lexemes.mutaa, Lexemes.waa,
  Lexemes.maa, Lexemes.wanu, Lexemes.wanu_irr]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [paksa, memaksa, buat, membuat, empat, pilih, memilih, beli, membeli,
  besar, memperbesar, baru, baru_irr, bala, bala_irr, pili, mili, futaa, mutaa, waa, maa, wanu,
  wanu_irr]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- The rows of each relation, in the order of the data. -/
def Relation.rows : Relation → List (FormRelation Relation (Form Cell))
  | .meN => [
    { id := "pater2001_paksa_memaksa", form := Wordlist.paksa, target := Wordlist.memaksa,
      relation := .meN, source := [
        ⟨"pater-2001", "(3)"⟩
      ] },
    { id := "pater2001_buat_membuat", form := Wordlist.buat, target := Wordlist.membuat,
      relation := .meN, source := [
        ⟨"pater-2001", "(3)"⟩
      ] },
    { id := "pater2001_pilih_memilih", form := Wordlist.pilih, target := Wordlist.memilih,
      relation := .meN, source := [
        ⟨"pater-2001", "(38)"⟩
      ] },
    { id := "pater2001_beli_membeli", form := Wordlist.beli, target := Wordlist.membeli,
      relation := .meN, source := [
        ⟨"pater-2001", "(37)"⟩
      ] }]
  | .meNPer => [
    { id := "pater2001_besar_memperbesar", form := Wordlist.besar, target := Wordlist.memperbesar,
      relation := .meNPer, source := [
        ⟨"pater-2001", "(25a)"⟩
      ] }]
  | .um => [
    { id := "pater2001_baru_baru_irr", form := Wordlist.baru, target := Wordlist.baru_irr,
      relation := .um, source := [
        ⟨"pater-2001", "(11a)"⟩
      ] },
    { id := "pater2001_bala_bala_irr", form := Wordlist.bala, target := Wordlist.bala_irr,
      relation := .um, source := [
        ⟨"pater-2001", "(11b)"⟩
      ] },
    { id := "pater2001_pili_mili", form := Wordlist.pili, target := Wordlist.mili, relation := .um,
      source := [
        ⟨"pater-2001", "(11c)"⟩
      ] },
    { id := "pater2001_futaa_mutaa", form := Wordlist.futaa, target := Wordlist.mutaa,
      relation := .um, source := [
        ⟨"pater-2001", "(11d)"⟩
      ] },
    { id := "pater2001_waa_maa", form := Wordlist.waa, target := Wordlist.maa, relation := .um,
      source := [
        ⟨"pater-2001", "(11e)"⟩
      ] },
    { id := "pater2001_wanu_wanu_irr", form := Wordlist.wanu, target := Wordlist.wanu_irr,
      relation := .um, source := [
        ⟨"pater-2001", "(11f)"⟩
      ] }]

/-- Every relation the sources assert between forms, relation by relation. -/
def relations : List (FormRelation Relation (Form Cell)) :=
  [.meN, .meNPer, .um].flatMap Relation.rows

end Pater2001.Wordlist
