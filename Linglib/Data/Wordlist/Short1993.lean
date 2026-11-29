module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Short1993`: word forms

Auto-generated from `Linglib/Data/Wordlist/Short1993.json` by `scripts/gen_wordlist.py`. Do not edit
by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Short1993.Wordlist`.
-/

@[expose] public section

namespace Short1993.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.dal : CLDF.Wordlist.Lexeme :=
  { id := "dal", languageId := "czec1258", parameterId := "dal" }

def Lexemes.dal_long : CLDF.Wordlist.Lexeme :=
  { id := "dal_long", languageId := "czec1258", parameterId := "dal_long" }

def Lexemes.dul : CLDF.Wordlist.Lexeme :=
  { id := "dul", languageId := "czec1258", parameterId := "dul" }

def Lexemes.dul_long : CLDF.Wordlist.Lexeme :=
  { id := "dul_long", languageId := "czec1258", parameterId := "dul_long" }

def Lexemes.ryby : CLDF.Wordlist.Lexeme :=
  { id := "ryby", languageId := "czec1258", parameterId := "ryby" }

def Lexemes.ryby_long : CLDF.Wordlist.Lexeme :=
  { id := "ryby_long", languageId := "czec1258", parameterId := "ryby_long" }

def Lexemes.sud : CLDF.Wordlist.Lexeme :=
  { id := "sud", languageId := "czec1258", parameterId := "sud" }

def Lexemes.soud : CLDF.Wordlist.Lexeme :=
  { id := "soud", languageId := "czec1258", parameterId := "soud" }

def Lexemes.pena : CLDF.Wordlist.Lexeme :=
  { id := "pena", languageId := "czec1258", parameterId := "pena" }

def Lexemes.veno : CLDF.Wordlist.Lexeme :=
  { id := "veno", languageId := "czec1258", parameterId := "veno" }

def Lexemes.harfe : CLDF.Wordlist.Lexeme :=
  { id := "harfe", languageId := "czec1258", parameterId := "harfe" }

def Lexemes.mesto : CLDF.Wordlist.Lexeme :=
  { id := "mesto", languageId := "czec1258", parameterId := "mesto" }

def Lexemes.obed : CLDF.Wordlist.Lexeme :=
  { id := "obed", languageId := "czec1258", parameterId := "obed" }

def Lexemes.dabel : CLDF.Wordlist.Lexeme :=
  { id := "dabel", languageId := "czec1258", parameterId := "dabel" }

def Lexemes.tuhyk : CLDF.Wordlist.Lexeme :=
  { id := "tuhyk", languageId := "czec1258", parameterId := "tuhyk" }

def Lexemes.mlady : CLDF.Wordlist.Lexeme :=
  { id := "mlady", languageId := "czec1258", parameterId := "mlady" }

def Lexemes.mladi : CLDF.Wordlist.Lexeme :=
  { id := "mladi", languageId := "czec1258", parameterId := "mladi" }

def Lexemes.mlade : CLDF.Wordlist.Lexeme :=
  { id := "mlade", languageId := "czec1258", parameterId := "mlade" }

def Lexemes.kruty : CLDF.Wordlist.Lexeme :=
  { id := "kruty", languageId := "czec1258", parameterId := "kruty" }

def Lexemes.kruti : CLDF.Wordlist.Lexeme :=
  { id := "kruti", languageId := "czec1258", parameterId := "kruti" }

def Lexemes.krute : CLDF.Wordlist.Lexeme :=
  { id := "krute", languageId := "czec1258", parameterId := "krute" }

def Lexemes.plny : CLDF.Wordlist.Lexeme :=
  { id := "plny", languageId := "czec1258", parameterId := "plny" }

def Lexemes.plne : CLDF.Wordlist.Lexeme :=
  { id := "plne", languageId := "czec1258", parameterId := "plne" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | dal
  | dal_long
  | dul
  | dul_long
  | ryby
  | ryby_long
  | sud
  | soud
  | pena
  | veno
  | harfe
  | mesto
  | obed
  | dabel
  | tuhyk
  | mlady
  | mladi
  | mlade
  | kruty
  | kruti
  | krute
  | plny
  | plne
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .dal => Lexemes.dal
  | .dal_long => Lexemes.dal_long
  | .dul => Lexemes.dul
  | .dul_long => Lexemes.dul_long
  | .ryby => Lexemes.ryby
  | .ryby_long => Lexemes.ryby_long
  | .sud => Lexemes.sud
  | .soud => Lexemes.soud
  | .pena => Lexemes.pena
  | .veno => Lexemes.veno
  | .harfe => Lexemes.harfe
  | .mesto => Lexemes.mesto
  | .obed => Lexemes.obed
  | .dabel => Lexemes.dabel
  | .tuhyk => Lexemes.tuhyk
  | .mlady => Lexemes.mlady
  | .mladi => Lexemes.mladi
  | .mlade => Lexemes.mlade
  | .kruty => Lexemes.kruty
  | .kruti => Lexemes.kruti
  | .krute => Lexemes.krute
  | .plny => Lexemes.plny
  | .plne => Lexemes.plne

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.dal, .dal_long, .dul, .dul_long, .ryby, .ryby_long, .sud, .soud,
  .pena, .veno, .harfe, .mesto, .obed, .dabel, .tuhyk, .mlady, .mladi, .mlade, .kruty, .kruti,
  .krute, .plny, .plne]

def dal : Form Cell :=
  { id := "short1993_dal"
    lexeme := Lexemes.dal
    cell := ()
    form := "dal"
    source := [
      ⟨"short-1993-czech", "p. 456"⟩
    ] }

def dal_long : Form Cell :=
  { id := "short1993_dal_long"
    lexeme := Lexemes.dal_long
    cell := ()
    form := "dál"
    source := [
      ⟨"short-1993-czech", "p. 456"⟩
    ] }

def dul : Form Cell :=
  { id := "short1993_dul"
    lexeme := Lexemes.dul
    cell := ()
    form := "dul"
    source := [
      ⟨"short-1993-czech", "p. 456"⟩
    ] }

def dul_long : Form Cell :=
  { id := "short1993_dul_long"
    lexeme := Lexemes.dul_long
    cell := ()
    form := "důl"
    source := [
      ⟨"short-1993-czech", "p. 456"⟩
    ] }

def ryby : Form Cell :=
  { id := "short1993_ryby"
    lexeme := Lexemes.ryby
    cell := ()
    form := "ryby"
    source := [
      ⟨"short-1993-czech", "p. 456"⟩
    ] }

def ryby_long : Form Cell :=
  { id := "short1993_ryby_long"
    lexeme := Lexemes.ryby_long
    cell := ()
    form := "rybí"
    source := [
      ⟨"short-1993-czech", "p. 456"⟩
    ] }

def sud : Form Cell :=
  { id := "short1993_sud"
    lexeme := Lexemes.sud
    cell := ()
    form := "sud"
    source := [
      ⟨"short-1993-czech", "p. 456"⟩
    ] }

def soud : Form Cell :=
  { id := "short1993_soud"
    lexeme := Lexemes.soud
    cell := ()
    form := "soud"
    source := [
      ⟨"short-1993-czech", "p. 456"⟩
    ] }

def pena : Form Cell :=
  { id := "short1993_pena"
    lexeme := Lexemes.pena
    cell := ()
    form := "pěna"
    segments := ["p", "j", "e", "n", "a"]
    source := [
      ⟨"short-1993-czech", "p. 459"⟩
    ] }

def veno : Form Cell :=
  { id := "short1993_veno"
    lexeme := Lexemes.veno
    cell := ()
    form := "věno"
    segments := ["v", "j", "e", "n", "o"]
    source := [
      ⟨"short-1993-czech", "p. 459"⟩
    ] }

def harfe : Form Cell :=
  { id := "short1993_harfe"
    lexeme := Lexemes.harfe
    cell := ()
    form := "harfě"
    segments := ["h", "a", "r", "f", "j", "e"]
    source := [
      ⟨"short-1993-czech", "p. 459"⟩
    ] }

def mesto : Form Cell :=
  { id := "short1993_mesto"
    lexeme := Lexemes.mesto
    cell := ()
    form := "město"
    segments := ["m", "ň", "e", "s", "t", "o"]
    source := [
      ⟨"short-1993-czech", "p. 459"⟩
    ] }

def obed : Form Cell :=
  { id := "short1993_obed"
    lexeme := Lexemes.obed
    cell := ()
    form := "oběd"
    segments := ["o", "b", "j", "e", "t"]
    source := [
      ⟨"short-1993-czech", "p. 459"⟩
    ] }

def dabel : Form Cell :=
  { id := "short1993_dabel"
    lexeme := Lexemes.dabel
    cell := ()
    form := "ďábel"
    source := [
      ⟨"short-1993-czech", "p. 459"⟩
    ] }

def tuhyk : Form Cell :=
  { id := "short1993_tuhyk"
    lexeme := Lexemes.tuhyk
    cell := ()
    form := "ťuhýk"
    source := [
      ⟨"short-1993-czech", "p. 459"⟩
    ] }

def mlady : Form Cell :=
  { id := "short1993_mlady"
    lexeme := Lexemes.mlady
    cell := ()
    form := "mladý"
    source := [
      ⟨"short-1993-czech", "p. 462"⟩
    ] }

def mladi : Form Cell :=
  { id := "short1993_mladi"
    lexeme := Lexemes.mladi
    cell := ()
    form := "mladí"
    source := [
      ⟨"short-1993-czech", "p. 462"⟩
    ] }

def mlade : Form Cell :=
  { id := "short1993_mlade"
    lexeme := Lexemes.mlade
    cell := ()
    form := "mladě"
    source := [
      ⟨"short-1993-czech", "p. 462"⟩
    ] }

def kruty : Form Cell :=
  { id := "short1993_kruty"
    lexeme := Lexemes.kruty
    cell := ()
    form := "krutý"
    source := [
      ⟨"short-1993-czech", "p. 462"⟩
    ] }

def kruti : Form Cell :=
  { id := "short1993_kruti"
    lexeme := Lexemes.kruti
    cell := ()
    form := "krutí"
    source := [
      ⟨"short-1993-czech", "p. 462"⟩
    ] }

def krute : Form Cell :=
  { id := "short1993_krute"
    lexeme := Lexemes.krute
    cell := ()
    form := "krutě"
    source := [
      ⟨"short-1993-czech", "p. 462"⟩
    ] }

def plny : Form Cell :=
  { id := "short1993_plny"
    lexeme := Lexemes.plny
    cell := ()
    form := "plný"
    source := [
      ⟨"short-1993-czech", "p. 462"⟩
    ] }

def plne : Form Cell :=
  { id := "short1993_plne"
    lexeme := Lexemes.plne
    cell := ()
    form := "plně"
    source := [
      ⟨"short-1993-czech", "p. 462"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .dal => fun _ => [Wordlist.dal]
  | .dal_long => fun _ => [Wordlist.dal_long]
  | .dul => fun _ => [Wordlist.dul]
  | .dul_long => fun _ => [Wordlist.dul_long]
  | .ryby => fun _ => [Wordlist.ryby]
  | .ryby_long => fun _ => [Wordlist.ryby_long]
  | .sud => fun _ => [Wordlist.sud]
  | .soud => fun _ => [Wordlist.soud]
  | .pena => fun _ => [Wordlist.pena]
  | .veno => fun _ => [Wordlist.veno]
  | .harfe => fun _ => [Wordlist.harfe]
  | .mesto => fun _ => [Wordlist.mesto]
  | .obed => fun _ => [Wordlist.obed]
  | .dabel => fun _ => [Wordlist.dabel]
  | .tuhyk => fun _ => [Wordlist.tuhyk]
  | .mlady => fun _ => [Wordlist.mlady]
  | .mladi => fun _ => [Wordlist.mladi]
  | .mlade => fun _ => [Wordlist.mlade]
  | .kruty => fun _ => [Wordlist.kruty]
  | .kruti => fun _ => [Wordlist.kruti]
  | .krute => fun _ => [Wordlist.krute]
  | .plny => fun _ => [Wordlist.plny]
  | .plne => fun _ => [Wordlist.plne]

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.dal, Lexemes.dal_long, Lexemes.dul,
  Lexemes.dul_long, Lexemes.ryby, Lexemes.ryby_long, Lexemes.sud, Lexemes.soud, Lexemes.pena,
  Lexemes.veno, Lexemes.harfe, Lexemes.mesto, Lexemes.obed, Lexemes.dabel, Lexemes.tuhyk,
  Lexemes.mlady, Lexemes.mladi, Lexemes.mlade, Lexemes.kruty, Lexemes.kruti, Lexemes.krute,
  Lexemes.plny, Lexemes.plne]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [dal, dal_long, dul, dul_long, ryby, ryby_long, sud, soud, pena, veno,
  harfe, mesto, obed, dabel, tuhyk, mlady, mladi, mlade, kruty, kruti, krute, plny, plne]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- Every relation the sources assert between forms. -/
def relations : List (FormRelation (Form Cell)) := []

end Short1993.Wordlist
