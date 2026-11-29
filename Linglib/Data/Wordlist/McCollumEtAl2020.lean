module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `McCollumEtAl2020`: word forms

Auto-generated from `Linglib/Data/Wordlist/McCollumEtAl2020.json` by `scripts/gen_wordlist.py`. Do
not edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
McCollumEtAl2020.Wordlist`.
-/

@[expose] public section

namespace McCollumEtAl2020.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.x_3sg_neg_fut_come : CLDF.Wordlist.Lexeme :=
  { id := "x_3sg_neg_fut_come", languageId := "nyan1302", parameterId := "3sg_neg_fut_come" }

def Lexemes.x_3sg_neg_fut_grow : CLDF.Wordlist.Lexeme :=
  { id := "x_3sg_neg_fut_grow", languageId := "nyan1302", parameterId := "3sg_neg_fut_grow" }

def Lexemes.x_1sg_neg_fut_come : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_neg_fut_come", languageId := "nyan1302", parameterId := "1sg_neg_fut_come" }

def Lexemes.x_1sg_neg_fut_grow : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_neg_fut_grow", languageId := "nyan1302", parameterId := "1sg_neg_fut_grow" }

def Lexemes.cl1_man : CLDF.Wordlist.Lexeme :=
  { id := "cl1_man", languageId := "nyan1302", parameterId := "cl1_man" }

def Lexemes.cl1_dog : CLDF.Wordlist.Lexeme :=
  { id := "cl1_dog", languageId := "nyan1302", parameterId := "cl1_dog" }

def Lexemes.cl3_copper : CLDF.Wordlist.Lexeme :=
  { id := "cl3_copper", languageId := "nyan1302", parameterId := "cl3_copper" }

def Lexemes.cl3_vulture : CLDF.Wordlist.Lexeme :=
  { id := "cl3_vulture", languageId := "nyan1302", parameterId := "cl3_vulture" }

def Lexemes.cl4_copper : CLDF.Wordlist.Lexeme :=
  { id := "cl4_copper", languageId := "nyan1302", parameterId := "cl4_copper" }

def Lexemes.cl4_vulture : CLDF.Wordlist.Lexeme :=
  { id := "cl4_vulture", languageId := "nyan1302", parameterId := "cl4_vulture" }

def Lexemes.cl8_axe : CLDF.Wordlist.Lexeme :=
  { id := "cl8_axe", languageId := "nyan1302", parameterId := "cl8_axe" }

def Lexemes.cl8_war : CLDF.Wordlist.Lexeme :=
  { id := "cl8_war", languageId := "nyan1302", parameterId := "cl8_war" }

def Lexemes.x_1sg_neg_come : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_neg_come", languageId := "nyan1302", parameterId := "1sg_neg_come" }

def Lexemes.x_1pl_neg_come : CLDF.Wordlist.Lexeme :=
  { id := "x_1pl_neg_come", languageId := "nyan1302", parameterId := "1pl_neg_come" }

def Lexemes.cl5_neg_come : CLDF.Wordlist.Lexeme :=
  { id := "cl5_neg_come", languageId := "nyan1302", parameterId := "cl5_neg_come" }

def Lexemes.x_1sg_neg_grow : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_neg_grow", languageId := "nyan1302", parameterId := "1sg_neg_grow" }

def Lexemes.x_1pl_neg_grow : CLDF.Wordlist.Lexeme :=
  { id := "x_1pl_neg_grow", languageId := "nyan1302", parameterId := "1pl_neg_grow" }

def Lexemes.cl5_neg_grow : CLDF.Wordlist.Lexeme :=
  { id := "cl5_neg_grow", languageId := "nyan1302", parameterId := "cl5_neg_grow" }

def Lexemes.x_3sg_fut_come : CLDF.Wordlist.Lexeme :=
  { id := "x_3sg_fut_come", languageId := "nyan1302", parameterId := "3sg_fut_come" }

def Lexemes.cl7_fut_come : CLDF.Wordlist.Lexeme :=
  { id := "cl7_fut_come", languageId := "nyan1302", parameterId := "cl7_fut_come" }

def Lexemes.x_2sg_fut_come : CLDF.Wordlist.Lexeme :=
  { id := "x_2sg_fut_come", languageId := "nyan1302", parameterId := "2sg_fut_come" }

def Lexemes.x_3sg_fut_grow : CLDF.Wordlist.Lexeme :=
  { id := "x_3sg_fut_grow", languageId := "nyan1302", parameterId := "3sg_fut_grow" }

def Lexemes.cl7_fut_grow : CLDF.Wordlist.Lexeme :=
  { id := "cl7_fut_grow", languageId := "nyan1302", parameterId := "cl7_fut_grow" }

def Lexemes.x_2sg_fut_grow : CLDF.Wordlist.Lexeme :=
  { id := "x_2sg_fut_grow", languageId := "nyan1302", parameterId := "2sg_fut_grow" }

def Lexemes.cl7_neg_fut_come : CLDF.Wordlist.Lexeme :=
  { id := "cl7_neg_fut_come", languageId := "nyan1302", parameterId := "cl7_neg_fut_come" }

def Lexemes.x_2sg_neg_fut_come : CLDF.Wordlist.Lexeme :=
  { id := "x_2sg_neg_fut_come", languageId := "nyan1302", parameterId := "2sg_neg_fut_come" }

def Lexemes.cl7_neg_fut_grow : CLDF.Wordlist.Lexeme :=
  { id := "cl7_neg_fut_grow", languageId := "nyan1302", parameterId := "cl7_neg_fut_grow" }

def Lexemes.x_2sg_neg_fut_grow : CLDF.Wordlist.Lexeme :=
  { id := "x_2sg_neg_fut_grow", languageId := "nyan1302", parameterId := "2sg_neg_fut_grow" }

def Lexemes.x_1sg_fut_come : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_fut_come", languageId := "nyan1302", parameterId := "1sg_fut_come" }

def Lexemes.x_1pl_fut_come : CLDF.Wordlist.Lexeme :=
  { id := "x_1pl_fut_come", languageId := "nyan1302", parameterId := "1pl_fut_come" }

def Lexemes.cl5_fut_come : CLDF.Wordlist.Lexeme :=
  { id := "cl5_fut_come", languageId := "nyan1302", parameterId := "cl5_fut_come" }

def Lexemes.x_1sg_fut_grow : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_fut_grow", languageId := "nyan1302", parameterId := "1sg_fut_grow" }

def Lexemes.x_1pl_fut_grow : CLDF.Wordlist.Lexeme :=
  { id := "x_1pl_fut_grow", languageId := "nyan1302", parameterId := "1pl_fut_grow" }

def Lexemes.cl5_fut_grow : CLDF.Wordlist.Lexeme :=
  { id := "cl5_fut_grow", languageId := "nyan1302", parameterId := "cl5_fut_grow" }

def Lexemes.x_1sg_itv_cook : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_itv_cook", languageId := "nyan1302", parameterId := "1sg_itv_cook" }

def Lexemes.x_1sg_itv_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_itv_climb", languageId := "nyan1302", parameterId := "1sg_itv_climb" }

def Lexemes.x_1sg_fut_itv_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_fut_itv_climb", languageId := "nyan1302", parameterId := "1sg_fut_itv_climb" }

def Lexemes.x_1pl_fut_itv_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_1pl_fut_itv_climb", languageId := "nyan1302", parameterId := "1pl_fut_itv_climb" }

def Lexemes.x_3sg_neg_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_3sg_neg_climb", languageId := "nyan1302", parameterId := "3sg_neg_climb" }

def Lexemes.x_1sg_neg_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_neg_climb", languageId := "nyan1302", parameterId := "1sg_neg_climb" }

def Lexemes.x_1sg_fut_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_fut_climb", languageId := "nyan1302", parameterId := "1sg_fut_climb" }

def Lexemes.x_1sg_neg_pfv_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_neg_pfv_climb", languageId := "nyan1302", parameterId := "1sg_neg_pfv_climb" }

def Lexemes.x_1sg_neg_pfv_prog_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_neg_pfv_prog_climb", languageId := "nyan1302",
    parameterId := "1sg_neg_pfv_prog_climb" }

def Lexemes.x_1sg_neg_pfv_prog_vent_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_neg_pfv_prog_vent_climb", languageId := "nyan1302",
    parameterId := "1sg_neg_pfv_prog_vent_climb" }

def Lexemes.x_1sg_neg_pfv_prog_vent_vent_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_1sg_neg_pfv_prog_vent_vent_climb", languageId := "nyan1302",
    parameterId := "1sg_neg_pfv_prog_vent_vent_climb" }

def Lexemes.x_3sg_neg_pfv_prog_vent_vent_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_3sg_neg_pfv_prog_vent_vent_climb", languageId := "nyan1302",
    parameterId := "3sg_neg_pfv_prog_vent_vent_climb" }

def Lexemes.x_3sg_fut_climb : CLDF.Wordlist.Lexeme :=
  { id := "x_3sg_fut_climb", languageId := "nyan1302", parameterId := "3sg_fut_climb" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | x_3sg_neg_fut_come
  | x_3sg_neg_fut_grow
  | x_1sg_neg_fut_come
  | x_1sg_neg_fut_grow
  | cl1_man
  | cl1_dog
  | cl3_copper
  | cl3_vulture
  | cl4_copper
  | cl4_vulture
  | cl8_axe
  | cl8_war
  | x_1sg_neg_come
  | x_1pl_neg_come
  | cl5_neg_come
  | x_1sg_neg_grow
  | x_1pl_neg_grow
  | cl5_neg_grow
  | x_3sg_fut_come
  | cl7_fut_come
  | x_2sg_fut_come
  | x_3sg_fut_grow
  | cl7_fut_grow
  | x_2sg_fut_grow
  | cl7_neg_fut_come
  | x_2sg_neg_fut_come
  | cl7_neg_fut_grow
  | x_2sg_neg_fut_grow
  | x_1sg_fut_come
  | x_1pl_fut_come
  | cl5_fut_come
  | x_1sg_fut_grow
  | x_1pl_fut_grow
  | cl5_fut_grow
  | x_1sg_itv_cook
  | x_1sg_itv_climb
  | x_1sg_fut_itv_climb
  | x_1pl_fut_itv_climb
  | x_3sg_neg_climb
  | x_1sg_neg_climb
  | x_1sg_fut_climb
  | x_1sg_neg_pfv_climb
  | x_1sg_neg_pfv_prog_climb
  | x_1sg_neg_pfv_prog_vent_climb
  | x_1sg_neg_pfv_prog_vent_vent_climb
  | x_3sg_neg_pfv_prog_vent_vent_climb
  | x_3sg_fut_climb
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .x_3sg_neg_fut_come => Lexemes.x_3sg_neg_fut_come
  | .x_3sg_neg_fut_grow => Lexemes.x_3sg_neg_fut_grow
  | .x_1sg_neg_fut_come => Lexemes.x_1sg_neg_fut_come
  | .x_1sg_neg_fut_grow => Lexemes.x_1sg_neg_fut_grow
  | .cl1_man => Lexemes.cl1_man
  | .cl1_dog => Lexemes.cl1_dog
  | .cl3_copper => Lexemes.cl3_copper
  | .cl3_vulture => Lexemes.cl3_vulture
  | .cl4_copper => Lexemes.cl4_copper
  | .cl4_vulture => Lexemes.cl4_vulture
  | .cl8_axe => Lexemes.cl8_axe
  | .cl8_war => Lexemes.cl8_war
  | .x_1sg_neg_come => Lexemes.x_1sg_neg_come
  | .x_1pl_neg_come => Lexemes.x_1pl_neg_come
  | .cl5_neg_come => Lexemes.cl5_neg_come
  | .x_1sg_neg_grow => Lexemes.x_1sg_neg_grow
  | .x_1pl_neg_grow => Lexemes.x_1pl_neg_grow
  | .cl5_neg_grow => Lexemes.cl5_neg_grow
  | .x_3sg_fut_come => Lexemes.x_3sg_fut_come
  | .cl7_fut_come => Lexemes.cl7_fut_come
  | .x_2sg_fut_come => Lexemes.x_2sg_fut_come
  | .x_3sg_fut_grow => Lexemes.x_3sg_fut_grow
  | .cl7_fut_grow => Lexemes.cl7_fut_grow
  | .x_2sg_fut_grow => Lexemes.x_2sg_fut_grow
  | .cl7_neg_fut_come => Lexemes.cl7_neg_fut_come
  | .x_2sg_neg_fut_come => Lexemes.x_2sg_neg_fut_come
  | .cl7_neg_fut_grow => Lexemes.cl7_neg_fut_grow
  | .x_2sg_neg_fut_grow => Lexemes.x_2sg_neg_fut_grow
  | .x_1sg_fut_come => Lexemes.x_1sg_fut_come
  | .x_1pl_fut_come => Lexemes.x_1pl_fut_come
  | .cl5_fut_come => Lexemes.cl5_fut_come
  | .x_1sg_fut_grow => Lexemes.x_1sg_fut_grow
  | .x_1pl_fut_grow => Lexemes.x_1pl_fut_grow
  | .cl5_fut_grow => Lexemes.cl5_fut_grow
  | .x_1sg_itv_cook => Lexemes.x_1sg_itv_cook
  | .x_1sg_itv_climb => Lexemes.x_1sg_itv_climb
  | .x_1sg_fut_itv_climb => Lexemes.x_1sg_fut_itv_climb
  | .x_1pl_fut_itv_climb => Lexemes.x_1pl_fut_itv_climb
  | .x_3sg_neg_climb => Lexemes.x_3sg_neg_climb
  | .x_1sg_neg_climb => Lexemes.x_1sg_neg_climb
  | .x_1sg_fut_climb => Lexemes.x_1sg_fut_climb
  | .x_1sg_neg_pfv_climb => Lexemes.x_1sg_neg_pfv_climb
  | .x_1sg_neg_pfv_prog_climb => Lexemes.x_1sg_neg_pfv_prog_climb
  | .x_1sg_neg_pfv_prog_vent_climb => Lexemes.x_1sg_neg_pfv_prog_vent_climb
  | .x_1sg_neg_pfv_prog_vent_vent_climb => Lexemes.x_1sg_neg_pfv_prog_vent_vent_climb
  | .x_3sg_neg_pfv_prog_vent_vent_climb => Lexemes.x_3sg_neg_pfv_prog_vent_vent_climb
  | .x_3sg_fut_climb => Lexemes.x_3sg_fut_climb

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.x_3sg_neg_fut_come, .x_3sg_neg_fut_grow, .x_1sg_neg_fut_come,
  .x_1sg_neg_fut_grow, .cl1_man, .cl1_dog, .cl3_copper, .cl3_vulture, .cl4_copper, .cl4_vulture,
  .cl8_axe, .cl8_war, .x_1sg_neg_come, .x_1pl_neg_come, .cl5_neg_come, .x_1sg_neg_grow,
  .x_1pl_neg_grow, .cl5_neg_grow, .x_3sg_fut_come, .cl7_fut_come, .x_2sg_fut_come, .x_3sg_fut_grow,
  .cl7_fut_grow, .x_2sg_fut_grow, .cl7_neg_fut_come, .x_2sg_neg_fut_come, .cl7_neg_fut_grow,
  .x_2sg_neg_fut_grow, .x_1sg_fut_come, .x_1pl_fut_come, .cl5_fut_come, .x_1sg_fut_grow,
  .x_1pl_fut_grow, .cl5_fut_grow, .x_1sg_itv_cook, .x_1sg_itv_climb, .x_1sg_fut_itv_climb,
  .x_1pl_fut_itv_climb, .x_3sg_neg_climb, .x_1sg_neg_climb, .x_1sg_fut_climb, .x_1sg_neg_pfv_climb,
  .x_1sg_neg_pfv_prog_climb, .x_1sg_neg_pfv_prog_vent_climb, .x_1sg_neg_pfv_prog_vent_vent_climb,
  .x_3sg_neg_pfv_prog_vent_vent_climb, .x_3sg_fut_climb]

def f_1a : Form Cell :=
  { id := "mccollumetal2020_1a"
    lexeme := Lexemes.x_3sg_neg_fut_come
    cell := ()
    form := "atɪ́babá"
    segments := ["a", "t", "ɪ́", "b", "a", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(1a)"⟩,
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(5a)"⟩,
      ⟨"yolyan-2025", "Example 2.12 (b)"⟩
    ] }

def f_1b : Form Cell :=
  { id := "mccollumetal2020_1b"
    lexeme := Lexemes.x_3sg_neg_fut_grow
    cell := ()
    form := "etíbeʃē"
    segments := ["e", "t", "í", "b", "e", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(1b)"⟩,
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(5d)"⟩,
      ⟨"yolyan-2025", "Example 2.12 (a)"⟩
    ] }

def f_1c : Form Cell :=
  { id := "mccollumetal2020_1c"
    lexeme := Lexemes.x_1sg_neg_fut_come
    cell := ()
    form := "ɪtɪ́babá"
    segments := ["ɪ", "t", "ɪ́", "b", "a", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(1c)"⟩
    ] }

def f_1d : Form Cell :=
  { id := "mccollumetal2020_1d"
    lexeme := Lexemes.x_1sg_neg_fut_grow
    cell := ()
    form := "ɪtɪ́baʃē"
    segments := ["ɪ", "t", "ɪ́", "b", "a", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(1d)"⟩
    ] }

def f_2a_man : Form Cell :=
  { id := "mccollumetal2020_2a_man"
    lexeme := Lexemes.cl1_man
    cell := ()
    form := "aɲɪ"
    segments := ["a", "ɲ", "ɪ"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(2a)"⟩
    ] }

def f_2a_dog : Form Cell :=
  { id := "mccollumetal2020_2a_dog"
    lexeme := Lexemes.cl1_dog
    cell := ()
    form := "ebú"
    segments := ["e", "b", "ú"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(2a)"⟩
    ] }

def f_2b_copper : Form Cell :=
  { id := "mccollumetal2020_2b_copper"
    lexeme := Lexemes.cl3_copper
    cell := ()
    form := "ɔda"
    segments := ["ɔ", "d", "a"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(2b)"⟩
    ] }

def f_2b_vulture : Form Cell :=
  { id := "mccollumetal2020_2b_vulture"
    lexeme := Lexemes.cl3_vulture
    cell := ()
    form := "opétē"
    segments := ["o", "p", "é", "t", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(2b)"⟩
    ] }

def f_2c_copper : Form Cell :=
  { id := "mccollumetal2020_2c_copper"
    lexeme := Lexemes.cl4_copper
    cell := ()
    form := "ɪda"
    segments := ["ɪ", "d", "a"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(2c)"⟩
    ] }

def f_2c_vulture : Form Cell :=
  { id := "mccollumetal2020_2c_vulture"
    lexeme := Lexemes.cl4_vulture
    cell := ()
    form := "ipétē"
    segments := ["i", "p", "é", "t", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(2c)"⟩
    ] }

def f_2d_axe : Form Cell :=
  { id := "mccollumetal2020_2d_axe"
    lexeme := Lexemes.cl8_axe
    cell := ()
    form := "bʊwɪ"
    segments := ["b", "ʊ", "w", "ɪ"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(2d)"⟩
    ] }

def f_2d_war : Form Cell :=
  { id := "mccollumetal2020_2d_war"
    lexeme := Lexemes.cl8_war
    cell := ()
    form := "buju"
    segments := ["b", "u", "j", "u"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(2d)"⟩
    ] }

def f_3a : Form Cell :=
  { id := "mccollumetal2020_3a"
    lexeme := Lexemes.x_1sg_neg_come
    cell := ()
    form := "ɪtɪ́bá"
    segments := ["ɪ", "t", "ɪ́", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(3a)"⟩
    ] }

def f_3b : Form Cell :=
  { id := "mccollumetal2020_3b"
    lexeme := Lexemes.x_1pl_neg_come
    cell := ()
    form := "bʊtɪ́bá"
    segments := ["b", "ʊ", "t", "ɪ́", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(3b)"⟩,
      ⟨"yolyan-2025", "Example 2.12 (b)"⟩
    ] }

def f_3c : Form Cell :=
  { id := "mccollumetal2020_3c"
    lexeme := Lexemes.cl5_neg_come
    cell := ()
    form := "kɪtɪ́bá"
    segments := ["k", "ɪ", "t", "ɪ́", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(3c)"⟩
    ] }

def f_3d : Form Cell :=
  { id := "mccollumetal2020_3d"
    lexeme := Lexemes.x_1sg_neg_grow
    cell := ()
    form := "itíʃē"
    segments := ["i", "t", "í", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(3d)"⟩
    ] }

def f_3e : Form Cell :=
  { id := "mccollumetal2020_3e"
    lexeme := Lexemes.x_1pl_neg_grow
    cell := ()
    form := "butíʃē"
    segments := ["b", "u", "t", "í", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(3e)"⟩,
      ⟨"yolyan-2025", "Example 2.12 (a)"⟩
    ] }

def f_3f : Form Cell :=
  { id := "mccollumetal2020_3f"
    lexeme := Lexemes.cl5_neg_grow
    cell := ()
    form := "kitíʃē"
    segments := ["k", "i", "t", "í", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(3f)"⟩
    ] }

def f_4a : Form Cell :=
  { id := "mccollumetal2020_4a"
    lexeme := Lexemes.x_3sg_fut_come
    cell := ()
    form := "ababá"
    segments := ["a", "b", "a", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(4a)"⟩
    ] }

def f_4b : Form Cell :=
  { id := "mccollumetal2020_4b"
    lexeme := Lexemes.cl7_fut_come
    cell := ()
    form := "kababá"
    segments := ["k", "a", "b", "a", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(4b)"⟩
    ] }

def f_4c : Form Cell :=
  { id := "mccollumetal2020_4c"
    lexeme := Lexemes.x_2sg_fut_come
    cell := ()
    form := "ɔbɔbá"
    segments := ["ɔ", "b", "ɔ", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(4c)"⟩
    ] }

def f_4d : Form Cell :=
  { id := "mccollumetal2020_4d"
    lexeme := Lexemes.x_3sg_fut_grow
    cell := ()
    form := "ebeʃē"
    segments := ["e", "b", "e", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(4d)"⟩
    ] }

def f_4e : Form Cell :=
  { id := "mccollumetal2020_4e"
    lexeme := Lexemes.cl7_fut_grow
    cell := ()
    form := "kebeʃē"
    segments := ["k", "e", "b", "e", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(4e)"⟩
    ] }

def f_4f : Form Cell :=
  { id := "mccollumetal2020_4f"
    lexeme := Lexemes.x_2sg_fut_grow
    cell := ()
    form := "oboʃē"
    segments := ["o", "b", "o", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(4f)"⟩
    ] }

def f_5b : Form Cell :=
  { id := "mccollumetal2020_5b"
    lexeme := Lexemes.cl7_neg_fut_come
    cell := ()
    form := "katɪ́babá"
    segments := ["k", "a", "t", "ɪ́", "b", "a", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(5b)"⟩
    ] }

def f_5c : Form Cell :=
  { id := "mccollumetal2020_5c"
    lexeme := Lexemes.x_2sg_neg_fut_come
    cell := ()
    form := "ɔtɪ́bɔbá"
    segments := ["ɔ", "t", "ɪ́", "b", "ɔ", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(5c)"⟩
    ] }

def f_5e : Form Cell :=
  { id := "mccollumetal2020_5e"
    lexeme := Lexemes.cl7_neg_fut_grow
    cell := ()
    form := "ketíbeʃē"
    segments := ["k", "e", "t", "í", "b", "e", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(5e)"⟩
    ] }

def f_5f : Form Cell :=
  { id := "mccollumetal2020_5f"
    lexeme := Lexemes.x_2sg_neg_fut_grow
    cell := ()
    form := "otíboʃē"
    segments := ["o", "t", "í", "b", "o", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(5f)"⟩
    ] }

def f_6a : Form Cell :=
  { id := "mccollumetal2020_6a"
    lexeme := Lexemes.x_1sg_fut_come
    cell := ()
    form := "ɪbabá"
    segments := ["ɪ", "b", "a", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(6a)"⟩
    ] }

def f_6b : Form Cell :=
  { id := "mccollumetal2020_6b"
    lexeme := Lexemes.x_1pl_fut_come
    cell := ()
    form := "bʊbabá"
    segments := ["b", "ʊ", "b", "a", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(6b)"⟩
    ] }

def f_6c : Form Cell :=
  { id := "mccollumetal2020_6c"
    lexeme := Lexemes.cl5_fut_come
    cell := ()
    form := "kɪbabá"
    segments := ["k", "ɪ", "b", "a", "b", "á"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(6c)"⟩
    ] }

def f_6d : Form Cell :=
  { id := "mccollumetal2020_6d"
    lexeme := Lexemes.x_1sg_fut_grow
    cell := ()
    form := "ɪbaʃē"
    segments := ["ɪ", "b", "a", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(6d)"⟩
    ] }

def f_6e : Form Cell :=
  { id := "mccollumetal2020_6e"
    lexeme := Lexemes.x_1pl_fut_grow
    cell := ()
    form := "bʊbaʃē"
    segments := ["b", "ʊ", "b", "a", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(6e)"⟩
    ] }

def f_6f : Form Cell :=
  { id := "mccollumetal2020_6f"
    lexeme := Lexemes.cl5_fut_grow
    cell := ()
    form := "kɪbaʃē"
    segments := ["k", "ɪ", "b", "a", "ʃ", "ē"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(6f)"⟩
    ] }

def f_7a : Form Cell :=
  { id := "mccollumetal2020_7a"
    lexeme := Lexemes.x_1sg_itv_cook
    cell := ()
    form := "ɪdɪtɔ́"
    segments := ["ɪ", "d", "ɪ", "t", "ɔ́"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(7a)"⟩
    ] }

def f_7b : Form Cell :=
  { id := "mccollumetal2020_7b"
    lexeme := Lexemes.x_1sg_itv_climb
    cell := ()
    form := "idiwu"
    segments := ["i", "d", "i", "w", "u"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(7b)"⟩
    ] }

def f_7c : Form Cell :=
  { id := "mccollumetal2020_7c"
    lexeme := Lexemes.x_1sg_fut_itv_climb
    cell := ()
    form := "ɪbadiwu"
    segments := ["ɪ", "b", "a", "d", "i", "w", "u"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(7c)"⟩
    ] }

def f_7d : Form Cell :=
  { id := "mccollumetal2020_7d"
    lexeme := Lexemes.x_1pl_fut_itv_climb
    cell := ()
    form := "bʊbadiwu"
    segments := ["b", "ʊ", "b", "a", "d", "i", "w", "u"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(7d)"⟩
    ] }

def f_8a : Form Cell :=
  { id := "mccollumetal2020_8a"
    lexeme := Lexemes.x_3sg_neg_climb
    cell := ()
    form := "etíwu"
    segments := ["e", "t", "í", "w", "u"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(8a)"⟩
    ] }

def f_8b : Form Cell :=
  { id := "mccollumetal2020_8b"
    lexeme := Lexemes.x_1sg_neg_climb
    cell := ()
    form := "itíwu"
    segments := ["i", "t", "í", "w", "u"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(8b)"⟩,
      ⟨"yolyan-2025", "Example 2.12 (c)"⟩
    ] }

def f_8c : Form Cell :=
  { id := "mccollumetal2020_8c"
    lexeme := Lexemes.x_1sg_fut_climb
    cell := ()
    form := "ɪbawu"
    segments := ["ɪ", "b", "a", "w", "u"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(8c)"⟩,
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(27b)"⟩,
      ⟨"yolyan-2025", "Example 2.12 (c)"⟩
    ] }

def f_8d : Form Cell :=
  { id := "mccollumetal2020_8d"
    lexeme := Lexemes.x_1sg_neg_pfv_climb
    cell := ()
    form := "ɪtɪ́kawu"
    segments := ["ɪ", "t", "ɪ́", "k", "a", "w", "u"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(8d)"⟩
    ] }

def f_8e : Form Cell :=
  { id := "mccollumetal2020_8e"
    lexeme := Lexemes.x_1sg_neg_pfv_prog_climb
    cell := ()
    form := "ɪtɪ́kaáwū"
    segments := ["ɪ", "t", "ɪ́", "k", "a", "á", "w", "ū"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(8e)"⟩
    ] }

def f_8f : Form Cell :=
  { id := "mccollumetal2020_8f"
    lexeme := Lexemes.x_1sg_neg_pfv_prog_vent_climb
    cell := ()
    form := "ɪtɪ́kaábāwū"
    segments := ["ɪ", "t", "ɪ́", "k", "a", "á", "b", "ā", "w", "ū"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(8f)"⟩
    ] }

def f_8g : Form Cell :=
  { id := "mccollumetal2020_8g"
    lexeme := Lexemes.x_1sg_neg_pfv_prog_vent_vent_climb
    cell := ()
    form := "ɪtɪ́kaábābāwū"
    segments := ["ɪ", "t", "ɪ́", "k", "a", "á", "b", "ā", "b", "ā", "w", "ū"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(8g)"⟩,
      ⟨"yolyan-2025", "Example 2.12 (c)"⟩
    ] }

def f_8h : Form Cell :=
  { id := "mccollumetal2020_8h"
    lexeme := Lexemes.x_3sg_neg_pfv_prog_vent_vent_climb
    cell := ()
    form := "etíkeébēbēwū"
    segments := ["e", "t", "í", "k", "e", "é", "b", "ē", "b", "ē", "w", "ū"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(8h)"⟩,
      ⟨"yolyan-2025", "Example 2.12 (c)"⟩
    ] }

def f_27a : Form Cell :=
  { id := "mccollumetal2020_27a"
    lexeme := Lexemes.x_3sg_fut_climb
    cell := ()
    form := "ebewu"
    segments := ["e", "b", "e", "w", "u"]
    source := [
      ⟨"mccollum-bakovic-mai-meinhardt-2020", "(27a)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .x_3sg_neg_fut_come => fun _ => [Wordlist.f_1a]
  | .x_3sg_neg_fut_grow => fun _ => [Wordlist.f_1b]
  | .x_1sg_neg_fut_come => fun _ => [Wordlist.f_1c]
  | .x_1sg_neg_fut_grow => fun _ => [Wordlist.f_1d]
  | .cl1_man => fun _ => [Wordlist.f_2a_man]
  | .cl1_dog => fun _ => [Wordlist.f_2a_dog]
  | .cl3_copper => fun _ => [Wordlist.f_2b_copper]
  | .cl3_vulture => fun _ => [Wordlist.f_2b_vulture]
  | .cl4_copper => fun _ => [Wordlist.f_2c_copper]
  | .cl4_vulture => fun _ => [Wordlist.f_2c_vulture]
  | .cl8_axe => fun _ => [Wordlist.f_2d_axe]
  | .cl8_war => fun _ => [Wordlist.f_2d_war]
  | .x_1sg_neg_come => fun _ => [Wordlist.f_3a]
  | .x_1pl_neg_come => fun _ => [Wordlist.f_3b]
  | .cl5_neg_come => fun _ => [Wordlist.f_3c]
  | .x_1sg_neg_grow => fun _ => [Wordlist.f_3d]
  | .x_1pl_neg_grow => fun _ => [Wordlist.f_3e]
  | .cl5_neg_grow => fun _ => [Wordlist.f_3f]
  | .x_3sg_fut_come => fun _ => [Wordlist.f_4a]
  | .cl7_fut_come => fun _ => [Wordlist.f_4b]
  | .x_2sg_fut_come => fun _ => [Wordlist.f_4c]
  | .x_3sg_fut_grow => fun _ => [Wordlist.f_4d]
  | .cl7_fut_grow => fun _ => [Wordlist.f_4e]
  | .x_2sg_fut_grow => fun _ => [Wordlist.f_4f]
  | .cl7_neg_fut_come => fun _ => [Wordlist.f_5b]
  | .x_2sg_neg_fut_come => fun _ => [Wordlist.f_5c]
  | .cl7_neg_fut_grow => fun _ => [Wordlist.f_5e]
  | .x_2sg_neg_fut_grow => fun _ => [Wordlist.f_5f]
  | .x_1sg_fut_come => fun _ => [Wordlist.f_6a]
  | .x_1pl_fut_come => fun _ => [Wordlist.f_6b]
  | .cl5_fut_come => fun _ => [Wordlist.f_6c]
  | .x_1sg_fut_grow => fun _ => [Wordlist.f_6d]
  | .x_1pl_fut_grow => fun _ => [Wordlist.f_6e]
  | .cl5_fut_grow => fun _ => [Wordlist.f_6f]
  | .x_1sg_itv_cook => fun _ => [Wordlist.f_7a]
  | .x_1sg_itv_climb => fun _ => [Wordlist.f_7b]
  | .x_1sg_fut_itv_climb => fun _ => [Wordlist.f_7c]
  | .x_1pl_fut_itv_climb => fun _ => [Wordlist.f_7d]
  | .x_3sg_neg_climb => fun _ => [Wordlist.f_8a]
  | .x_1sg_neg_climb => fun _ => [Wordlist.f_8b]
  | .x_1sg_fut_climb => fun _ => [Wordlist.f_8c]
  | .x_1sg_neg_pfv_climb => fun _ => [Wordlist.f_8d]
  | .x_1sg_neg_pfv_prog_climb => fun _ => [Wordlist.f_8e]
  | .x_1sg_neg_pfv_prog_vent_climb => fun _ => [Wordlist.f_8f]
  | .x_1sg_neg_pfv_prog_vent_vent_climb => fun _ => [Wordlist.f_8g]
  | .x_3sg_neg_pfv_prog_vent_vent_climb => fun _ => [Wordlist.f_8h]
  | .x_3sg_fut_climb => fun _ => [Wordlist.f_27a]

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

def f_1a.analysis : Analysis :=
  { form := f_1a,
    underlying := "/a-tɪ́-ba-bá/" }

def f_1b.analysis : Analysis :=
  { form := f_1b,
    underlying := "/a-tɪ́-ba-ʃē/" }

def f_1c.analysis : Analysis :=
  { form := f_1c,
    underlying := "/ɪ-tɪ́-ba-bá/" }

def f_1d.analysis : Analysis :=
  { form := f_1d,
    underlying := "/ɪ-tɪ́-ba-ʃē/" }

def f_2a_man.analysis : Analysis :=
  { form := f_2a_man,
    underlying := "/a-ɲɪ/" }

def f_2a_dog.analysis : Analysis :=
  { form := f_2a_dog,
    underlying := "/a-bú/" }

def f_2b_copper.analysis : Analysis :=
  { form := f_2b_copper,
    underlying := "/ɔ-da/" }

def f_2b_vulture.analysis : Analysis :=
  { form := f_2b_vulture,
    underlying := "/ɔ-pétē/" }

def f_2c_copper.analysis : Analysis :=
  { form := f_2c_copper,
    underlying := "/ɪ-da/" }

def f_2c_vulture.analysis : Analysis :=
  { form := f_2c_vulture,
    underlying := "/ɪ-pétē/" }

def f_2d_axe.analysis : Analysis :=
  { form := f_2d_axe,
    underlying := "/bʊ-wɪ/" }

def f_2d_war.analysis : Analysis :=
  { form := f_2d_war,
    underlying := "/bʊ-ju/" }

def f_3a.analysis : Analysis :=
  { form := f_3a,
    underlying := "/ɪ-tɪ́-bá/" }

def f_3b.analysis : Analysis :=
  { form := f_3b,
    underlying := "/bʊ-tɪ́-bá/" }

def f_3c.analysis : Analysis :=
  { form := f_3c,
    underlying := "/kɪ-tɪ́-bá/" }

def f_3d.analysis : Analysis :=
  { form := f_3d,
    underlying := "/ɪ-tɪ́-ʃē/" }

def f_3e.analysis : Analysis :=
  { form := f_3e,
    underlying := "/bʊ-tɪ́-ʃē/" }

def f_3f.analysis : Analysis :=
  { form := f_3f,
    underlying := "/kɪ-tɪ́-ʃē/" }

def f_4a.analysis : Analysis :=
  { form := f_4a,
    underlying := "/a-ba-bá/" }

def f_4b.analysis : Analysis :=
  { form := f_4b,
    underlying := "/ka-ba-bá/" }

def f_4c.analysis : Analysis :=
  { form := f_4c,
    underlying := "/ɔ-ba-bá/" }

def f_4d.analysis : Analysis :=
  { form := f_4d,
    underlying := "/a-ba-ʃē/" }

def f_4e.analysis : Analysis :=
  { form := f_4e,
    underlying := "/ka-ba-ʃē/" }

def f_4f.analysis : Analysis :=
  { form := f_4f,
    underlying := "/ɔ-ba-ʃē/" }

def f_5b.analysis : Analysis :=
  { form := f_5b,
    underlying := "/ka-tɪ́-ba-bá/" }

def f_5c.analysis : Analysis :=
  { form := f_5c,
    underlying := "/ɔ-tɪ́-ba-bá/" }

def f_5e.analysis : Analysis :=
  { form := f_5e,
    underlying := "/ka-tɪ́-ba-ʃē/" }

def f_5f.analysis : Analysis :=
  { form := f_5f,
    underlying := "/ɔ-tɪ́-ba-ʃē/" }

def f_6a.analysis : Analysis :=
  { form := f_6a,
    underlying := "/ɪ-ba-bá/" }

def f_6b.analysis : Analysis :=
  { form := f_6b,
    underlying := "/bʊ-ba-bá/" }

def f_6c.analysis : Analysis :=
  { form := f_6c,
    underlying := "/kɪ-ba-bá/" }

def f_6d.analysis : Analysis :=
  { form := f_6d,
    underlying := "/ɪ-ba-ʃē/" }

def f_6e.analysis : Analysis :=
  { form := f_6e,
    underlying := "/bʊ-ba-ʃē/" }

def f_6f.analysis : Analysis :=
  { form := f_6f,
    underlying := "/kɪ-ba-ʃē/" }

def f_7a.analysis : Analysis :=
  { form := f_7a,
    underlying := "/ɪ-dɪ-tɔ́/" }

def f_7b.analysis : Analysis :=
  { form := f_7b,
    underlying := "/ɪ-dɪ-wu/" }

def f_7c.analysis : Analysis :=
  { form := f_7c,
    underlying := "/ɪ-ba-dɪ-wu/" }

def f_7d.analysis : Analysis :=
  { form := f_7d,
    underlying := "/bʊ-ba-dɪ-wu/" }

def f_8a.analysis : Analysis :=
  { form := f_8a,
    underlying := "/a-tɪ́-wu/" }

def f_8b.analysis : Analysis :=
  { form := f_8b,
    underlying := "/ɪ-tɪ́-wu/" }

def f_8c.analysis : Analysis :=
  { form := f_8c,
    underlying := "/ɪ-ba-wu/" }

def f_8d.analysis : Analysis :=
  { form := f_8d,
    underlying := "/ɪ-tɪ́-ka-wu/" }

def f_8e.analysis : Analysis :=
  { form := f_8e,
    underlying := "/ɪ-tɪ́-ka-á-wu/" }

def f_8f.analysis : Analysis :=
  { form := f_8f,
    underlying := "/ɪ-tɪ́-ka-á-ba-wu/" }

def f_8g.analysis : Analysis :=
  { form := f_8g,
    underlying := "/ɪ-tɪ́-ka-á-ba-ba-wu/" }

def f_8h.analysis : Analysis :=
  { form := f_8h,
    underlying := "/a-tɪ́-ka-á-ba-ba-wu/" }

def f_27a.analysis : Analysis :=
  { form := f_27a,
    underlying := "/a-ba-wu/" }

/-- The source's analyses of the forms it accepts of a lexeme in a cell, in the order of
`Lexeme.forms`. -/
def Lexeme.analyses : Lexeme → Cell → List Analysis
  | .x_3sg_neg_fut_come => fun _ => [Wordlist.f_1a.analysis]
  | .x_3sg_neg_fut_grow => fun _ => [Wordlist.f_1b.analysis]
  | .x_1sg_neg_fut_come => fun _ => [Wordlist.f_1c.analysis]
  | .x_1sg_neg_fut_grow => fun _ => [Wordlist.f_1d.analysis]
  | .cl1_man => fun _ => [Wordlist.f_2a_man.analysis]
  | .cl1_dog => fun _ => [Wordlist.f_2a_dog.analysis]
  | .cl3_copper => fun _ => [Wordlist.f_2b_copper.analysis]
  | .cl3_vulture => fun _ => [Wordlist.f_2b_vulture.analysis]
  | .cl4_copper => fun _ => [Wordlist.f_2c_copper.analysis]
  | .cl4_vulture => fun _ => [Wordlist.f_2c_vulture.analysis]
  | .cl8_axe => fun _ => [Wordlist.f_2d_axe.analysis]
  | .cl8_war => fun _ => [Wordlist.f_2d_war.analysis]
  | .x_1sg_neg_come => fun _ => [Wordlist.f_3a.analysis]
  | .x_1pl_neg_come => fun _ => [Wordlist.f_3b.analysis]
  | .cl5_neg_come => fun _ => [Wordlist.f_3c.analysis]
  | .x_1sg_neg_grow => fun _ => [Wordlist.f_3d.analysis]
  | .x_1pl_neg_grow => fun _ => [Wordlist.f_3e.analysis]
  | .cl5_neg_grow => fun _ => [Wordlist.f_3f.analysis]
  | .x_3sg_fut_come => fun _ => [Wordlist.f_4a.analysis]
  | .cl7_fut_come => fun _ => [Wordlist.f_4b.analysis]
  | .x_2sg_fut_come => fun _ => [Wordlist.f_4c.analysis]
  | .x_3sg_fut_grow => fun _ => [Wordlist.f_4d.analysis]
  | .cl7_fut_grow => fun _ => [Wordlist.f_4e.analysis]
  | .x_2sg_fut_grow => fun _ => [Wordlist.f_4f.analysis]
  | .cl7_neg_fut_come => fun _ => [Wordlist.f_5b.analysis]
  | .x_2sg_neg_fut_come => fun _ => [Wordlist.f_5c.analysis]
  | .cl7_neg_fut_grow => fun _ => [Wordlist.f_5e.analysis]
  | .x_2sg_neg_fut_grow => fun _ => [Wordlist.f_5f.analysis]
  | .x_1sg_fut_come => fun _ => [Wordlist.f_6a.analysis]
  | .x_1pl_fut_come => fun _ => [Wordlist.f_6b.analysis]
  | .cl5_fut_come => fun _ => [Wordlist.f_6c.analysis]
  | .x_1sg_fut_grow => fun _ => [Wordlist.f_6d.analysis]
  | .x_1pl_fut_grow => fun _ => [Wordlist.f_6e.analysis]
  | .cl5_fut_grow => fun _ => [Wordlist.f_6f.analysis]
  | .x_1sg_itv_cook => fun _ => [Wordlist.f_7a.analysis]
  | .x_1sg_itv_climb => fun _ => [Wordlist.f_7b.analysis]
  | .x_1sg_fut_itv_climb => fun _ => [Wordlist.f_7c.analysis]
  | .x_1pl_fut_itv_climb => fun _ => [Wordlist.f_7d.analysis]
  | .x_3sg_neg_climb => fun _ => [Wordlist.f_8a.analysis]
  | .x_1sg_neg_climb => fun _ => [Wordlist.f_8b.analysis]
  | .x_1sg_fut_climb => fun _ => [Wordlist.f_8c.analysis]
  | .x_1sg_neg_pfv_climb => fun _ => [Wordlist.f_8d.analysis]
  | .x_1sg_neg_pfv_prog_climb => fun _ => [Wordlist.f_8e.analysis]
  | .x_1sg_neg_pfv_prog_vent_climb => fun _ => [Wordlist.f_8f.analysis]
  | .x_1sg_neg_pfv_prog_vent_vent_climb => fun _ => [Wordlist.f_8g.analysis]
  | .x_3sg_neg_pfv_prog_vent_vent_climb => fun _ => [Wordlist.f_8h.analysis]
  | .x_3sg_fut_climb => fun _ => [Wordlist.f_27a.analysis]

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.x_3sg_neg_fut_come, Lexemes.x_3sg_neg_fut_grow,
  Lexemes.x_1sg_neg_fut_come, Lexemes.x_1sg_neg_fut_grow, Lexemes.cl1_man, Lexemes.cl1_dog,
  Lexemes.cl3_copper, Lexemes.cl3_vulture, Lexemes.cl4_copper, Lexemes.cl4_vulture, Lexemes.cl8_axe,
  Lexemes.cl8_war, Lexemes.x_1sg_neg_come, Lexemes.x_1pl_neg_come, Lexemes.cl5_neg_come,
  Lexemes.x_1sg_neg_grow, Lexemes.x_1pl_neg_grow, Lexemes.cl5_neg_grow, Lexemes.x_3sg_fut_come,
  Lexemes.cl7_fut_come, Lexemes.x_2sg_fut_come, Lexemes.x_3sg_fut_grow, Lexemes.cl7_fut_grow,
  Lexemes.x_2sg_fut_grow, Lexemes.cl7_neg_fut_come, Lexemes.x_2sg_neg_fut_come,
  Lexemes.cl7_neg_fut_grow, Lexemes.x_2sg_neg_fut_grow, Lexemes.x_1sg_fut_come,
  Lexemes.x_1pl_fut_come, Lexemes.cl5_fut_come, Lexemes.x_1sg_fut_grow, Lexemes.x_1pl_fut_grow,
  Lexemes.cl5_fut_grow, Lexemes.x_1sg_itv_cook, Lexemes.x_1sg_itv_climb,
  Lexemes.x_1sg_fut_itv_climb, Lexemes.x_1pl_fut_itv_climb, Lexemes.x_3sg_neg_climb,
  Lexemes.x_1sg_neg_climb, Lexemes.x_1sg_fut_climb, Lexemes.x_1sg_neg_pfv_climb,
  Lexemes.x_1sg_neg_pfv_prog_climb, Lexemes.x_1sg_neg_pfv_prog_vent_climb,
  Lexemes.x_1sg_neg_pfv_prog_vent_vent_climb, Lexemes.x_3sg_neg_pfv_prog_vent_vent_climb,
  Lexemes.x_3sg_fut_climb]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [f_1a, f_1b, f_1c, f_1d, f_2a_man, f_2a_dog, f_2b_copper,
  f_2b_vulture, f_2c_copper, f_2c_vulture, f_2d_axe, f_2d_war, f_3a, f_3b, f_3c, f_3d, f_3e, f_3f,
  f_4a, f_4b, f_4c, f_4d, f_4e, f_4f, f_5b, f_5c, f_5e, f_5f, f_6a, f_6b, f_6c, f_6d, f_6e, f_6f,
  f_7a, f_7b, f_7c, f_7d, f_8a, f_8b, f_8c, f_8d, f_8e, f_8f, f_8g, f_8h, f_27a]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- Every relation the sources assert between forms. -/
def relations : List (FormRelation (Form Cell)) := []

/-- Every analysis of the data. -/
def analyses : List Analysis := [f_1a.analysis, f_1b.analysis, f_1c.analysis, f_1d.analysis,
  f_2a_man.analysis, f_2a_dog.analysis, f_2b_copper.analysis, f_2b_vulture.analysis,
  f_2c_copper.analysis, f_2c_vulture.analysis, f_2d_axe.analysis, f_2d_war.analysis, f_3a.analysis,
  f_3b.analysis, f_3c.analysis, f_3d.analysis, f_3e.analysis, f_3f.analysis, f_4a.analysis,
  f_4b.analysis, f_4c.analysis, f_4d.analysis, f_4e.analysis, f_4f.analysis, f_5b.analysis,
  f_5c.analysis, f_5e.analysis, f_5f.analysis, f_6a.analysis, f_6b.analysis, f_6c.analysis,
  f_6d.analysis, f_6e.analysis, f_6f.analysis, f_7a.analysis, f_7b.analysis, f_7c.analysis,
  f_7d.analysis, f_8a.analysis, f_8b.analysis, f_8c.analysis, f_8d.analysis, f_8e.analysis,
  f_8f.analysis, f_8g.analysis, f_8h.analysis, f_27a.analysis]

end McCollumEtAl2020.Wordlist
