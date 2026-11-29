module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Alderete2001`: word forms

Auto-generated from `Linglib/Data/Wordlist/Alderete2001.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Alderete2001.Wordlist`.
-/

@[expose] public section

namespace Alderete2001.Wordlist

open CLDF.Wordlist

/-- The values of `OORelation` the source distinguishes. -/
inductive OORelation where
  /-- OO_Dom, the relation of a dominant affix ((20), (54)), `dom` in the source. -/
  | dominant
  /-- OO_Rec, the relation of a recessive affix ((20), (54)), `rec` in the source. -/
  | recessive
  /-- OO_Ex, the relation of the Luo exchange-inducing plural (§2.2.2), `ex` in the source. -/
  | exchange
  deriving DecidableEq, Repr

/-- The features of a cell, its Universal Dependencies features. -/
abbrev Features := UD.MorphFeatures

/-- The cells of the source's tables. -/
inductive Cell where
  /-- The singular cell, `Number=Sing`. -/
  | sg
  /-- The plural cell, `Number=Plur`. -/
  | pl
  /-- The conditional cell, `Mood=Cnd`. -/
  | cnd
  /-- The masculine cell, `Gender=Masc`. -/
  | masc
  /-- The feminine cell, `Gender=Fem`. -/
  | fem
  /-- The comparative cell, `Degree=Cmp`. -/
  | cmp
  deriving DecidableEq, Repr, Fintype

/-- The features of each cell. -/
def Cell.features : Cell → Features
  | .sg => { number := ↑UD.Number.Sing }
  | .pl => { number := ↑UD.Number.Plur }
  | .cnd => { mood := ↑UD.Mood.Cnd }
  | .masc => { gender := ↑UD.Gender.Masc }
  | .fem => { gender := ↑UD.Gender.Fem }
  | .cmp => { degree := ↑UD.Degree.Cmp }

/-- The cells, in the order of the data. -/
def Cell.all : List Cell := [.sg, .pl, .cnd, .masc, .fem, .cmp]

def Lexemes.arm : CLDF.Wordlist.Lexeme :=
  { id := "arm", languageId := "luok1236", parameterId := "arm", pos := ↑UD.UPOS.NOUN }

def Lexemes.walking_stick : CLDF.Wordlist.Lexeme :=
  { id := "walking_stick", languageId := "luok1236", parameterId := "walking_stick",
    pos := ↑UD.UPOS.NOUN }

def Lexemes.bone : CLDF.Wordlist.Lexeme :=
  { id := "bone", languageId := "luok1236", parameterId := "bone", pos := ↑UD.UPOS.NOUN }

def Lexemes.brother : CLDF.Wordlist.Lexeme :=
  { id := "brother", languageId := "luok1236", parameterId := "brother", pos := ↑UD.UPOS.NOUN }

def Lexemes.read : CLDF.Wordlist.Lexeme :=
  { id := "read", languageId := "nucl1643", variety := "Tokyo", parameterId := "read",
    pos := ↑UD.UPOS.VERB }

def Lexemes.call : CLDF.Wordlist.Lexeme :=
  { id := "call", languageId := "nucl1643", variety := "Tokyo", parameterId := "call",
    pos := ↑UD.UPOS.VERB }

def Lexemes.oily : CLDF.Wordlist.Lexeme :=
  { id := "oily", languageId := "nucl1643", variety := "Tokyo", parameterId := "oily",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.sniffily : CLDF.Wordlist.Lexeme :=
  { id := "sniffily", languageId := "nucl1643", variety := "Tokyo", parameterId := "sniffily",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.childish : CLDF.Wordlist.Lexeme :=
  { id := "childish", languageId := "nucl1643", variety := "Tokyo", parameterId := "childish",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.coquettish : CLDF.Wordlist.Lexeme :=
  { id := "coquettish", languageId := "nucl1643", variety := "Tokyo", parameterId := "coquettish",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.zealous : CLDF.Wordlist.Lexeme :=
  { id := "zealous", languageId := "nucl1643", variety := "Tokyo", parameterId := "zealous",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.affected : CLDF.Wordlist.Lexeme :=
  { id := "affected", languageId := "nucl1643", variety := "Tokyo", parameterId := "affected",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.native_of_tokyo : CLDF.Wordlist.Lexeme :=
  { id := "native_of_tokyo", languageId := "nucl1643", variety := "Tokyo",
    parameterId := "native_of_tokyo", pos := ↑UD.UPOS.NOUN }

def Lexemes.native_of_nigata : CLDF.Wordlist.Lexeme :=
  { id := "native_of_nigata", languageId := "nucl1643", variety := "Tokyo",
    parameterId := "native_of_nigata", pos := ↑UD.UPOS.NOUN }

def Lexemes.native_of_osaka : CLDF.Wordlist.Lexeme :=
  { id := "native_of_osaka", languageId := "nucl1643", variety := "Tokyo",
    parameterId := "native_of_osaka", pos := ↑UD.UPOS.NOUN }

def Lexemes.native_of_kobe : CLDF.Wordlist.Lexeme :=
  { id := "native_of_kobe", languageId := "nucl1643", variety := "Tokyo",
    parameterId := "native_of_kobe", pos := ↑UD.UPOS.NOUN }

def Lexemes.native_of_nagoya : CLDF.Wordlist.Lexeme :=
  { id := "native_of_nagoya", languageId := "nucl1643", variety := "Tokyo",
    parameterId := "native_of_nagoya", pos := ↑UD.UPOS.NOUN }

def Lexemes.native_of_new_york : CLDF.Wordlist.Lexeme :=
  { id := "native_of_new_york", languageId := "nucl1643", variety := "Tokyo",
    parameterId := "native_of_new_york", pos := ↑UD.UPOS.NOUN }

def Lexemes.edge : CLDF.Wordlist.Lexeme :=
  { id := "edge", languageId := "nucl1643", variety := "Tokyo", parameterId := "edge",
    pos := ↑UD.UPOS.NOUN }

def Lexemes.wise : CLDF.Wordlist.Lexeme :=
  { id := "wise", languageId := "limb1263", variety := "Maasbracht", parameterId := "wise",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.stiff : CLDF.Wordlist.Lexeme :=
  { id := "stiff", languageId := "limb1263", variety := "Maasbracht", parameterId := "stiff",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.bald : CLDF.Wordlist.Lexeme :=
  { id := "bald", languageId := "limb1263", variety := "Maasbracht", parameterId := "bald",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.paralysed : CLDF.Wordlist.Lexeme :=
  { id := "paralysed", languageId := "limb1263", variety := "Maasbracht",
    parameterId := "paralysed", pos := ↑UD.UPOS.ADJ }

def Lexemes.refined : CLDF.Wordlist.Lexeme :=
  { id := "refined", languageId := "limb1263", variety := "Maasbracht", parameterId := "refined",
    pos := ↑UD.UPOS.ADJ }

def Lexemes.tough : CLDF.Wordlist.Lexeme :=
  { id := "tough", languageId := "limb1263", variety := "Maasbracht", parameterId := "tough",
    pos := ↑UD.UPOS.ADJ }

/-- The lexemes of the data. -/
inductive Lexeme where
  | arm
  | walking_stick
  | bone
  | brother
  | read
  | call
  | oily
  | sniffily
  | childish
  | coquettish
  | zealous
  | affected
  | native_of_tokyo
  | native_of_nigata
  | native_of_osaka
  | native_of_kobe
  | native_of_nagoya
  | native_of_new_york
  | edge
  | wise
  | stiff
  | bald
  | paralysed
  | refined
  | tough
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .arm => Lexemes.arm
  | .walking_stick => Lexemes.walking_stick
  | .bone => Lexemes.bone
  | .brother => Lexemes.brother
  | .read => Lexemes.read
  | .call => Lexemes.call
  | .oily => Lexemes.oily
  | .sniffily => Lexemes.sniffily
  | .childish => Lexemes.childish
  | .coquettish => Lexemes.coquettish
  | .zealous => Lexemes.zealous
  | .affected => Lexemes.affected
  | .native_of_tokyo => Lexemes.native_of_tokyo
  | .native_of_nigata => Lexemes.native_of_nigata
  | .native_of_osaka => Lexemes.native_of_osaka
  | .native_of_kobe => Lexemes.native_of_kobe
  | .native_of_nagoya => Lexemes.native_of_nagoya
  | .native_of_new_york => Lexemes.native_of_new_york
  | .edge => Lexemes.edge
  | .wise => Lexemes.wise
  | .stiff => Lexemes.stiff
  | .bald => Lexemes.bald
  | .paralysed => Lexemes.paralysed
  | .refined => Lexemes.refined
  | .tough => Lexemes.tough

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.arm, .walking_stick, .bone, .brother, .read, .call, .oily,
  .sniffily, .childish, .coquettish, .zealous, .affected, .native_of_tokyo, .native_of_nigata,
  .native_of_osaka, .native_of_kobe, .native_of_nagoya, .native_of_new_york, .edge, .wise, .stiff,
  .bald, .paralysed, .refined, .tough]

def arm_sg : Form (Option Cell) :=
  { id := "alderete2001_arm_sg"
    lexeme := Lexemes.arm
    cell := some .sg
    form := "bat"
    source := [
      ⟨"alderete-2001", "(6a)"⟩,
      ⟨"alderete-2001", "(7)"⟩,
      ⟨"alderete-2001", "(11a)"⟩
    ] }

def arm_pl : Form (Option Cell) :=
  { id := "alderete2001_arm_pl"
    lexeme := Lexemes.arm
    cell := some .pl
    form := "bed-e"
    source := [
      ⟨"alderete-2001", "(6a)"⟩,
      ⟨"alderete-2001", "(7)"⟩,
      ⟨"alderete-2001", "(11a)"⟩
    ] }

def walking_stick_sg : Form (Option Cell) :=
  { id := "alderete2001_walking_stick_sg"
    lexeme := Lexemes.walking_stick
    cell := some .sg
    form := "luθ"
    source := [
      ⟨"alderete-2001", "(6a)"⟩
    ] }

def walking_stick_pl : Form (Option Cell) :=
  { id := "alderete2001_walking_stick_pl"
    lexeme := Lexemes.walking_stick
    cell := some .pl
    form := "luð-e"
    source := [
      ⟨"alderete-2001", "(6a)"⟩
    ] }

def bone_sg : Form (Option Cell) :=
  { id := "alderete2001_bone_sg"
    lexeme := Lexemes.bone
    cell := some .sg
    form := "čogo"
    source := [
      ⟨"alderete-2001", "(6b)"⟩,
      ⟨"alderete-2001", "(7)"⟩,
      ⟨"alderete-2001", "(11b)"⟩
    ] }

def bone_pl : Form (Option Cell) :=
  { id := "alderete2001_bone_pl"
    lexeme := Lexemes.bone
    cell := some .pl
    form := "čok-e"
    source := [
      ⟨"alderete-2001", "(6b)"⟩,
      ⟨"alderete-2001", "(7)"⟩,
      ⟨"alderete-2001", "(11b)"⟩
    ] }

def brother_sg : Form (Option Cell) :=
  { id := "alderete2001_brother_sg"
    lexeme := Lexemes.brother
    cell := some .sg
    form := "owadu"
    source := [
      ⟨"alderete-2001", "(6b)"⟩
    ] }

def brother_pl : Form (Option Cell) :=
  { id := "alderete2001_brother_pl"
    lexeme := Lexemes.brother
    cell := some .pl
    form := "owet-e"
    source := [
      ⟨"alderete-2001", "(6b)"⟩
    ] }

def yondara : Form (Option Cell) :=
  { id := "alderete2001_yondara"
    lexeme := Lexemes.read
    cell := some .cnd
    form := "yón-dara"
    source := [
      ⟨"alderete-2001", "(1)"⟩
    ] }

def yondara_call : Form (Option Cell) :=
  { id := "alderete2001_yondara_call"
    lexeme := Lexemes.call
    cell := some .cnd
    form := "yon-dára"
    source := [
      ⟨"alderete-2001", "(1)"⟩
    ] }

def aburappoi : Form (Option Cell) :=
  { id := "alderete2001_aburappoi"
    lexeme := Lexemes.oily
    cell := none
    form := "abura-ppó-i"
    source := [
      ⟨"alderete-2001", "(17a)"⟩
    ] }

def kazeppoi : Form (Option Cell) :=
  { id := "alderete2001_kazeppoi"
    lexeme := Lexemes.sniffily
    cell := none
    form := "kaze-ppó-i"
    source := [
      ⟨"alderete-2001", "(2a)"⟩,
      ⟨"alderete-2001", "(17a)"⟩
    ] }

def kodomoppoi : Form (Option Cell) :=
  { id := "alderete2001_kodomoppoi"
    lexeme := Lexemes.childish
    cell := none
    form := "kodomo-ppó-i"
    source := [
      ⟨"alderete-2001", "(17a)"⟩
    ] }

def adappoi : Form (Option Cell) :=
  { id := "alderete2001_adappoi"
    lexeme := Lexemes.coquettish
    cell := none
    form := "ada-ppó-i"
    source := [
      ⟨"alderete-2001", "(2a)"⟩,
      ⟨"alderete-2001", "(17b)"⟩,
      ⟨"alderete-2001", "(21)"⟩
    ] }

def netuppoi : Form (Option Cell) :=
  { id := "alderete2001_netuppoi"
    lexeme := Lexemes.zealous
    cell := none
    form := "netu-ppó-i"
    source := [
      ⟨"alderete-2001", "(17b)"⟩
    ] }

def kizappoi : Form (Option Cell) :=
  { id := "alderete2001_kizappoi"
    lexeme := Lexemes.affected
    cell := none
    form := "kiza-ppó-i"
    source := [
      ⟨"alderete-2001", "(17b)"⟩
    ] }

def edokko : Form (Option Cell) :=
  { id := "alderete2001_edokko"
    lexeme := Lexemes.native_of_tokyo
    cell := none
    form := "edo-kko"
    source := [
      ⟨"alderete-2001", "(2b)"⟩,
      ⟨"alderete-2001", "(18a)"⟩
    ] }

def niigatakko : Form (Option Cell) :=
  { id := "alderete2001_niigatakko"
    lexeme := Lexemes.native_of_nigata
    cell := none
    form := "niigata-kko"
    source := [
      ⟨"alderete-2001", "(18a)"⟩
    ] }

def oosakakko : Form (Option Cell) :=
  { id := "alderete2001_oosakakko"
    lexeme := Lexemes.native_of_osaka
    cell := none
    form := "oosaka-kko"
    source := [
      ⟨"alderete-2001", "(18a)"⟩
    ] }

def koobekko : Form (Option Cell) :=
  { id := "alderete2001_koobekko"
    lexeme := Lexemes.native_of_kobe
    cell := none
    form := "koobe-kko"
    source := [
      ⟨"alderete-2001", "(2b)"⟩,
      ⟨"alderete-2001", "(18b)"⟩,
      ⟨"alderete-2001", "(23)"⟩,
      ⟨"alderete-2001", "(25a)"⟩,
      ⟨"alderete-2001", "(28)"⟩
    ] }

def nagoyakko : Form (Option Cell) :=
  { id := "alderete2001_nagoyakko"
    lexeme := Lexemes.native_of_nagoya
    cell := none
    form := "nagoya-kko"
    source := [
      ⟨"alderete-2001", "(18b)"⟩
    ] }

def nyuuyookukko : Form (Option Cell) :=
  { id := "alderete2001_nyuuyookukko"
    lexeme := Lexemes.native_of_new_york
    cell := none
    form := "nyuuyooku-kko"
    source := [
      ⟨"alderete-2001", "(18b)"⟩
    ] }

def hasi : Form (Option Cell) :=
  { id := "alderete2001_hasi"
    lexeme := Lexemes.edge
    cell := none
    form := "hasi"
    source := [
      ⟨"alderete-2001", "(12)"⟩,
      ⟨"alderete-2001", "(28)"⟩
    ] }

def wise : Form (Option Cell) :=
  { id := "alderete2001_wise"
    lexeme := Lexemes.wise
    cell := none
    form := "wíís"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def wise_masc : Form (Option Cell) :=
  { id := "alderete2001_wise_masc"
    lexeme := Lexemes.wise
    cell := some .masc
    form := "wíiz-ə"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def wise_fem : Form (Option Cell) :=
  { id := "alderete2001_wise_fem"
    lexeme := Lexemes.wise
    cell := some .fem
    form := "wíis"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def wise_cmp : Form (Option Cell) :=
  { id := "alderete2001_wise_cmp"
    lexeme := Lexemes.wise
    cell := some .cmp
    form := "wíiz-ər"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def stiff : Form (Option Cell) :=
  { id := "alderete2001_stiff"
    lexeme := Lexemes.stiff
    cell := none
    form := "stííf"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def stiff_masc : Form (Option Cell) :=
  { id := "alderete2001_stiff_masc"
    lexeme := Lexemes.stiff
    cell := some .masc
    form := "stíiv-ə"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def stiff_fem : Form (Option Cell) :=
  { id := "alderete2001_stiff_fem"
    lexeme := Lexemes.stiff
    cell := some .fem
    form := "stíif"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def stiff_cmp : Form (Option Cell) :=
  { id := "alderete2001_stiff_cmp"
    lexeme := Lexemes.stiff
    cell := some .cmp
    form := "stíiv-ər"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def bald : Form (Option Cell) :=
  { id := "alderete2001_bald"
    lexeme := Lexemes.bald
    cell := none
    form := "káál"
    source := [
      ⟨"alderete-2001", "(42)"⟩,
      ⟨"alderete-2001", "(48a)"⟩,
      ⟨"alderete-2001", "(50)"⟩,
      ⟨"alderete-2001", "(52)"⟩
    ] }

def bald_masc : Form (Option Cell) :=
  { id := "alderete2001_bald_masc"
    lexeme := Lexemes.bald
    cell := some .masc
    form := "káal-ə"
    source := [
      ⟨"alderete-2001", "(42)"⟩,
      ⟨"alderete-2001", "(48a)"⟩,
      ⟨"alderete-2001", "(50)"⟩,
      ⟨"alderete-2001", "(52)"⟩
    ] }

def bald_fem : Form (Option Cell) :=
  { id := "alderete2001_bald_fem"
    lexeme := Lexemes.bald
    cell := some .fem
    form := "káal"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def bald_cmp : Form (Option Cell) :=
  { id := "alderete2001_bald_cmp"
    lexeme := Lexemes.bald
    cell := some .cmp
    form := "káal-ər"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def paralysed : Form (Option Cell) :=
  { id := "alderete2001_paralysed"
    lexeme := Lexemes.paralysed
    cell := none
    form := "láám"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def paralysed_masc : Form (Option Cell) :=
  { id := "alderete2001_paralysed_masc"
    lexeme := Lexemes.paralysed
    cell := some .masc
    form := "láam-ə"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def paralysed_fem : Form (Option Cell) :=
  { id := "alderete2001_paralysed_fem"
    lexeme := Lexemes.paralysed
    cell := some .fem
    form := "láam"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def paralysed_cmp : Form (Option Cell) :=
  { id := "alderete2001_paralysed_cmp"
    lexeme := Lexemes.paralysed
    cell := some .cmp
    form := "láam-ər"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def refined : Form (Option Cell) :=
  { id := "alderete2001_refined"
    lexeme := Lexemes.refined
    cell := none
    form := "fíín"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def refined_masc : Form (Option Cell) :=
  { id := "alderete2001_refined_masc"
    lexeme := Lexemes.refined
    cell := some .masc
    form := "fíin-ə"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def refined_fem : Form (Option Cell) :=
  { id := "alderete2001_refined_fem"
    lexeme := Lexemes.refined
    cell := some .fem
    form := "fíin"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def refined_cmp : Form (Option Cell) :=
  { id := "alderete2001_refined_cmp"
    lexeme := Lexemes.refined
    cell := some .cmp
    form := "fíin-ər"
    source := [
      ⟨"alderete-2001", "(42)"⟩
    ] }

def tough : Form (Option Cell) :=
  { id := "alderete2001_tough"
    lexeme := Lexemes.tough
    cell := none
    form := "stúur"
    source := [
      ⟨"alderete-2001", "(48b)"⟩,
      ⟨"alderete-2001", "(53)"⟩
    ] }

def tough_masc : Form (Option Cell) :=
  { id := "alderete2001_tough_masc"
    lexeme := Lexemes.tough
    cell := some .masc
    form := "stúur-ə"
    source := [
      ⟨"alderete-2001", "(48b)"⟩,
      ⟨"alderete-2001", "(53)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → (Option Cell) → List (Form (Option Cell))
  | .arm => fun
    | some .sg => [Wordlist.arm_sg]
    | some .pl => [Wordlist.arm_pl]
    | _ => []
  | .walking_stick => fun
    | some .sg => [Wordlist.walking_stick_sg]
    | some .pl => [Wordlist.walking_stick_pl]
    | _ => []
  | .bone => fun
    | some .sg => [Wordlist.bone_sg]
    | some .pl => [Wordlist.bone_pl]
    | _ => []
  | .brother => fun
    | some .sg => [Wordlist.brother_sg]
    | some .pl => [Wordlist.brother_pl]
    | _ => []
  | .read => fun
    | some .cnd => [Wordlist.yondara]
    | _ => []
  | .call => fun
    | some .cnd => [Wordlist.yondara_call]
    | _ => []
  | .oily => fun
    | none => [Wordlist.aburappoi]
    | _ => []
  | .sniffily => fun
    | none => [Wordlist.kazeppoi]
    | _ => []
  | .childish => fun
    | none => [Wordlist.kodomoppoi]
    | _ => []
  | .coquettish => fun
    | none => [Wordlist.adappoi]
    | _ => []
  | .zealous => fun
    | none => [Wordlist.netuppoi]
    | _ => []
  | .affected => fun
    | none => [Wordlist.kizappoi]
    | _ => []
  | .native_of_tokyo => fun
    | none => [Wordlist.edokko]
    | _ => []
  | .native_of_nigata => fun
    | none => [Wordlist.niigatakko]
    | _ => []
  | .native_of_osaka => fun
    | none => [Wordlist.oosakakko]
    | _ => []
  | .native_of_kobe => fun
    | none => [Wordlist.koobekko]
    | _ => []
  | .native_of_nagoya => fun
    | none => [Wordlist.nagoyakko]
    | _ => []
  | .native_of_new_york => fun
    | none => [Wordlist.nyuuyookukko]
    | _ => []
  | .edge => fun
    | none => [Wordlist.hasi]
    | _ => []
  | .wise => fun
    | none => [Wordlist.wise]
    | some .masc => [Wordlist.wise_masc]
    | some .fem => [Wordlist.wise_fem]
    | some .cmp => [Wordlist.wise_cmp]
    | _ => []
  | .stiff => fun
    | none => [Wordlist.stiff]
    | some .masc => [Wordlist.stiff_masc]
    | some .fem => [Wordlist.stiff_fem]
    | some .cmp => [Wordlist.stiff_cmp]
    | _ => []
  | .bald => fun
    | none => [Wordlist.bald]
    | some .masc => [Wordlist.bald_masc]
    | some .fem => [Wordlist.bald_fem]
    | some .cmp => [Wordlist.bald_cmp]
    | _ => []
  | .paralysed => fun
    | none => [Wordlist.paralysed]
    | some .masc => [Wordlist.paralysed_masc]
    | some .fem => [Wordlist.paralysed_fem]
    | some .cmp => [Wordlist.paralysed_cmp]
    | _ => []
  | .refined => fun
    | none => [Wordlist.refined]
    | some .masc => [Wordlist.refined_masc]
    | some .fem => [Wordlist.refined_fem]
    | some .cmp => [Wordlist.refined_cmp]
    | _ => []
  | .tough => fun
    | none => [Wordlist.tough]
    | some .masc => [Wordlist.tough_masc]
    | _ => []

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → (Option Cell) → List (Form (Option Cell))
  | _ => fun _ => []

/-- The relations the sources assert between forms. -/
inductive Relation where
  /-- The relation the source names `plural`. -/
  | plural
  /-- The relation the source names `masculine`. -/
  | masculine
  /-- The relation the source names `feminine`. -/
  | feminine
  /-- The relation the source names `comparative`. -/
  | comparative
  deriving DecidableEq, Repr, Fintype

/-- The source's name for each relation. -/
def Relation.label : Relation → String
  | .plural => "plural"
  | .masculine => "masculine"
  | .feminine => "feminine"
  | .comparative => "comparative"

/-- The source's analysis of a form, its parse rather than data. -/
structure Analysis where
  /-- The form analysed. -/
  form : Form (Option Cell)
  /-- The `Underlying` column, the input the paper gives the form. -/
  underlying : Option String := none
  /-- The `Relation` column, the output-output correspondence relation the form's affix
  subcategorizes for. -/
  relation : Option OORelation := none
  deriving DecidableEq, Repr

def arm_sg.analysis : Analysis :=
  { form := arm_sg }

def arm_pl.analysis : Analysis :=
  { form := arm_pl,
    relation := some OORelation.exchange }

def walking_stick_sg.analysis : Analysis :=
  { form := walking_stick_sg }

def walking_stick_pl.analysis : Analysis :=
  { form := walking_stick_pl,
    relation := some OORelation.exchange }

def bone_sg.analysis : Analysis :=
  { form := bone_sg }

def bone_pl.analysis : Analysis :=
  { form := bone_pl,
    relation := some OORelation.exchange }

def brother_sg.analysis : Analysis :=
  { form := brother_sg }

def brother_pl.analysis : Analysis :=
  { form := brother_pl,
    relation := some OORelation.exchange }

def yondara.analysis : Analysis :=
  { form := yondara,
    underlying := some "/yóm+tára/",
    relation := some OORelation.recessive }

def yondara_call.analysis : Analysis :=
  { form := yondara_call,
    underlying := some "/yob+tára/",
    relation := some OORelation.recessive }

def aburappoi.analysis : Analysis :=
  { form := aburappoi,
    underlying := some "/abura+ppó+i/",
    relation := some OORelation.dominant }

def kazeppoi.analysis : Analysis :=
  { form := kazeppoi,
    underlying := some "/kaze+ppó+i/",
    relation := some OORelation.dominant }

def kodomoppoi.analysis : Analysis :=
  { form := kodomoppoi,
    underlying := some "/kodomo+ppó+i/",
    relation := some OORelation.dominant }

def adappoi.analysis : Analysis :=
  { form := adappoi,
    underlying := some "/adá+ppó+i/",
    relation := some OORelation.dominant }

def netuppoi.analysis : Analysis :=
  { form := netuppoi,
    underlying := some "/netú+ppó+i/",
    relation := some OORelation.dominant }

def kizappoi.analysis : Analysis :=
  { form := kizappoi,
    underlying := some "/kíza+ppó+i/",
    relation := some OORelation.dominant }

def edokko.analysis : Analysis :=
  { form := edokko,
    underlying := some "/edo+kko/",
    relation := some OORelation.dominant }

def niigatakko.analysis : Analysis :=
  { form := niigatakko,
    underlying := some "/niigata+kko/",
    relation := some OORelation.dominant }

def oosakakko.analysis : Analysis :=
  { form := oosakakko,
    underlying := some "/oosaka+kko/",
    relation := some OORelation.dominant }

def koobekko.analysis : Analysis :=
  { form := koobekko,
    underlying := some "/kóobe+kko/",
    relation := some OORelation.dominant }

def nagoyakko.analysis : Analysis :=
  { form := nagoyakko,
    underlying := some "/nágoya+kko/",
    relation := some OORelation.dominant }

def nyuuyookukko.analysis : Analysis :=
  { form := nyuuyookukko,
    underlying := some "/nyuuyóoku+kko/",
    relation := some OORelation.dominant }

def hasi.analysis : Analysis :=
  { form := hasi,
    underlying := some "/hasi/" }

def wise.analysis : Analysis :=
  { form := wise }

def wise_masc.analysis : Analysis :=
  { form := wise_masc,
    relation := some OORelation.dominant }

def wise_fem.analysis : Analysis :=
  { form := wise_fem,
    relation := some OORelation.dominant }

def wise_cmp.analysis : Analysis :=
  { form := wise_cmp,
    relation := some OORelation.dominant }

def stiff.analysis : Analysis :=
  { form := stiff }

def stiff_masc.analysis : Analysis :=
  { form := stiff_masc,
    relation := some OORelation.dominant }

def stiff_fem.analysis : Analysis :=
  { form := stiff_fem,
    relation := some OORelation.dominant }

def stiff_cmp.analysis : Analysis :=
  { form := stiff_cmp,
    relation := some OORelation.dominant }

def bald.analysis : Analysis :=
  { form := bald }

def bald_masc.analysis : Analysis :=
  { form := bald_masc,
    relation := some OORelation.dominant }

def bald_fem.analysis : Analysis :=
  { form := bald_fem,
    relation := some OORelation.dominant }

def bald_cmp.analysis : Analysis :=
  { form := bald_cmp,
    relation := some OORelation.dominant }

def paralysed.analysis : Analysis :=
  { form := paralysed }

def paralysed_masc.analysis : Analysis :=
  { form := paralysed_masc,
    relation := some OORelation.dominant }

def paralysed_fem.analysis : Analysis :=
  { form := paralysed_fem,
    relation := some OORelation.dominant }

def paralysed_cmp.analysis : Analysis :=
  { form := paralysed_cmp,
    relation := some OORelation.dominant }

def refined.analysis : Analysis :=
  { form := refined }

def refined_masc.analysis : Analysis :=
  { form := refined_masc,
    relation := some OORelation.dominant }

def refined_fem.analysis : Analysis :=
  { form := refined_fem,
    relation := some OORelation.dominant }

def refined_cmp.analysis : Analysis :=
  { form := refined_cmp,
    relation := some OORelation.dominant }

def tough.analysis : Analysis :=
  { form := tough }

def tough_masc.analysis : Analysis :=
  { form := tough_masc,
    relation := some OORelation.dominant }

/-- The source's analyses of the forms it accepts of a lexeme in a cell, in the order of
`Lexeme.forms`. -/
def Lexeme.analyses : Lexeme → (Option Cell) → List Analysis
  | .arm => fun
    | some .sg => [Wordlist.arm_sg.analysis]
    | some .pl => [Wordlist.arm_pl.analysis]
    | _ => []
  | .walking_stick => fun
    | some .sg => [Wordlist.walking_stick_sg.analysis]
    | some .pl => [Wordlist.walking_stick_pl.analysis]
    | _ => []
  | .bone => fun
    | some .sg => [Wordlist.bone_sg.analysis]
    | some .pl => [Wordlist.bone_pl.analysis]
    | _ => []
  | .brother => fun
    | some .sg => [Wordlist.brother_sg.analysis]
    | some .pl => [Wordlist.brother_pl.analysis]
    | _ => []
  | .read => fun
    | some .cnd => [Wordlist.yondara.analysis]
    | _ => []
  | .call => fun
    | some .cnd => [Wordlist.yondara_call.analysis]
    | _ => []
  | .oily => fun
    | none => [Wordlist.aburappoi.analysis]
    | _ => []
  | .sniffily => fun
    | none => [Wordlist.kazeppoi.analysis]
    | _ => []
  | .childish => fun
    | none => [Wordlist.kodomoppoi.analysis]
    | _ => []
  | .coquettish => fun
    | none => [Wordlist.adappoi.analysis]
    | _ => []
  | .zealous => fun
    | none => [Wordlist.netuppoi.analysis]
    | _ => []
  | .affected => fun
    | none => [Wordlist.kizappoi.analysis]
    | _ => []
  | .native_of_tokyo => fun
    | none => [Wordlist.edokko.analysis]
    | _ => []
  | .native_of_nigata => fun
    | none => [Wordlist.niigatakko.analysis]
    | _ => []
  | .native_of_osaka => fun
    | none => [Wordlist.oosakakko.analysis]
    | _ => []
  | .native_of_kobe => fun
    | none => [Wordlist.koobekko.analysis]
    | _ => []
  | .native_of_nagoya => fun
    | none => [Wordlist.nagoyakko.analysis]
    | _ => []
  | .native_of_new_york => fun
    | none => [Wordlist.nyuuyookukko.analysis]
    | _ => []
  | .edge => fun
    | none => [Wordlist.hasi.analysis]
    | _ => []
  | .wise => fun
    | none => [Wordlist.wise.analysis]
    | some .masc => [Wordlist.wise_masc.analysis]
    | some .fem => [Wordlist.wise_fem.analysis]
    | some .cmp => [Wordlist.wise_cmp.analysis]
    | _ => []
  | .stiff => fun
    | none => [Wordlist.stiff.analysis]
    | some .masc => [Wordlist.stiff_masc.analysis]
    | some .fem => [Wordlist.stiff_fem.analysis]
    | some .cmp => [Wordlist.stiff_cmp.analysis]
    | _ => []
  | .bald => fun
    | none => [Wordlist.bald.analysis]
    | some .masc => [Wordlist.bald_masc.analysis]
    | some .fem => [Wordlist.bald_fem.analysis]
    | some .cmp => [Wordlist.bald_cmp.analysis]
    | _ => []
  | .paralysed => fun
    | none => [Wordlist.paralysed.analysis]
    | some .masc => [Wordlist.paralysed_masc.analysis]
    | some .fem => [Wordlist.paralysed_fem.analysis]
    | some .cmp => [Wordlist.paralysed_cmp.analysis]
    | _ => []
  | .refined => fun
    | none => [Wordlist.refined.analysis]
    | some .masc => [Wordlist.refined_masc.analysis]
    | some .fem => [Wordlist.refined_fem.analysis]
    | some .cmp => [Wordlist.refined_cmp.analysis]
    | _ => []
  | .tough => fun
    | none => [Wordlist.tough.analysis]
    | some .masc => [Wordlist.tough_masc.analysis]
    | _ => []

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.arm, Lexemes.walking_stick, Lexemes.bone,
  Lexemes.brother, Lexemes.read, Lexemes.call, Lexemes.oily, Lexemes.sniffily, Lexemes.childish,
  Lexemes.coquettish, Lexemes.zealous, Lexemes.affected, Lexemes.native_of_tokyo,
  Lexemes.native_of_nigata, Lexemes.native_of_osaka, Lexemes.native_of_kobe,
  Lexemes.native_of_nagoya, Lexemes.native_of_new_york, Lexemes.edge, Lexemes.wise, Lexemes.stiff,
  Lexemes.bald, Lexemes.paralysed, Lexemes.refined, Lexemes.tough]

/-- Every form the sources accept. -/
def all : List (Form (Option Cell)) := [arm_sg, arm_pl, walking_stick_sg, walking_stick_pl, bone_sg,
  bone_pl, brother_sg, brother_pl, yondara, yondara_call, aburappoi, kazeppoi, kodomoppoi, adappoi,
  netuppoi, kizappoi, edokko, niigatakko, oosakakko, koobekko, nagoyakko, nyuuyookukko, hasi, wise,
  wise_masc, wise_fem, wise_cmp, stiff, stiff_masc, stiff_fem, stiff_cmp, bald, bald_masc, bald_fem,
  bald_cmp, paralysed, paralysed_masc, paralysed_fem, paralysed_cmp, refined, refined_masc,
  refined_fem, refined_cmp, tough, tough_masc]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form (Option Cell)) := []

/-- The rows of each relation, in the order of the data. -/
def Relation.rows : Relation → List (FormRelation Relation (Form (Option Cell)))
  | .plural => [
    { id := "alderete2001_r_arm_pl", form := Wordlist.arm_sg, target := Wordlist.arm_pl,
      relation := .plural, source := [
        ⟨"alderete-2001", "(6a)"⟩
      ] },
    { id := "alderete2001_r_walking_stick_pl", form := Wordlist.walking_stick_sg,
      target := Wordlist.walking_stick_pl, relation := .plural, source := [
        ⟨"alderete-2001", "(6a)"⟩
      ] },
    { id := "alderete2001_r_bone_pl", form := Wordlist.bone_sg, target := Wordlist.bone_pl,
      relation := .plural, source := [
        ⟨"alderete-2001", "(6b)"⟩
      ] },
    { id := "alderete2001_r_brother_pl", form := Wordlist.brother_sg, target := Wordlist.brother_pl,
      relation := .plural, source := [
        ⟨"alderete-2001", "(6b)"⟩
      ] }]
  | .masculine => [
    { id := "alderete2001_r_wise_masc", form := Wordlist.wise, target := Wordlist.wise_masc,
      relation := .masculine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_stiff_masc", form := Wordlist.stiff, target := Wordlist.stiff_masc,
      relation := .masculine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_bald_masc", form := Wordlist.bald, target := Wordlist.bald_masc,
      relation := .masculine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_paralysed_masc", form := Wordlist.paralysed,
      target := Wordlist.paralysed_masc, relation := .masculine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_refined_masc", form := Wordlist.refined, target := Wordlist.refined_masc,
      relation := .masculine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_tough_masc", form := Wordlist.tough, target := Wordlist.tough_masc,
      relation := .masculine, source := [
        ⟨"alderete-2001", "(48b)"⟩
      ] }]
  | .feminine => [
    { id := "alderete2001_r_wise_fem", form := Wordlist.wise, target := Wordlist.wise_fem,
      relation := .feminine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_stiff_fem", form := Wordlist.stiff, target := Wordlist.stiff_fem,
      relation := .feminine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_bald_fem", form := Wordlist.bald, target := Wordlist.bald_fem,
      relation := .feminine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_paralysed_fem", form := Wordlist.paralysed,
      target := Wordlist.paralysed_fem, relation := .feminine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_refined_fem", form := Wordlist.refined, target := Wordlist.refined_fem,
      relation := .feminine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] }]
  | .comparative => [
    { id := "alderete2001_r_wise_cmp", form := Wordlist.wise, target := Wordlist.wise_cmp,
      relation := .comparative, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_stiff_cmp", form := Wordlist.stiff, target := Wordlist.stiff_cmp,
      relation := .comparative, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_bald_cmp", form := Wordlist.bald, target := Wordlist.bald_cmp,
      relation := .comparative, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_paralysed_cmp", form := Wordlist.paralysed,
      target := Wordlist.paralysed_cmp, relation := .comparative, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_refined_cmp", form := Wordlist.refined, target := Wordlist.refined_cmp,
      relation := .comparative, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] }]

/-- Every relation the sources assert between forms, relation by relation. -/
def relations : List (FormRelation Relation (Form (Option Cell))) :=
  [.plural, .masculine, .feminine, .comparative].flatMap Relation.rows

/-- The rows of each relation, between the forms' analyses. -/
def Relation.analysisRows : Relation → List (FormRelation Relation Analysis)
  | .plural => [
    { id := "alderete2001_r_arm_pl", form := Wordlist.arm_sg.analysis,
      target := Wordlist.arm_pl.analysis, relation := .plural, source := [
        ⟨"alderete-2001", "(6a)"⟩
      ] },
    { id := "alderete2001_r_walking_stick_pl", form := Wordlist.walking_stick_sg.analysis,
      target := Wordlist.walking_stick_pl.analysis, relation := .plural, source := [
        ⟨"alderete-2001", "(6a)"⟩
      ] },
    { id := "alderete2001_r_bone_pl", form := Wordlist.bone_sg.analysis,
      target := Wordlist.bone_pl.analysis, relation := .plural, source := [
        ⟨"alderete-2001", "(6b)"⟩
      ] },
    { id := "alderete2001_r_brother_pl", form := Wordlist.brother_sg.analysis,
      target := Wordlist.brother_pl.analysis, relation := .plural, source := [
        ⟨"alderete-2001", "(6b)"⟩
      ] }]
  | .masculine => [
    { id := "alderete2001_r_wise_masc", form := Wordlist.wise.analysis,
      target := Wordlist.wise_masc.analysis, relation := .masculine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_stiff_masc", form := Wordlist.stiff.analysis,
      target := Wordlist.stiff_masc.analysis, relation := .masculine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_bald_masc", form := Wordlist.bald.analysis,
      target := Wordlist.bald_masc.analysis, relation := .masculine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_paralysed_masc", form := Wordlist.paralysed.analysis,
      target := Wordlist.paralysed_masc.analysis, relation := .masculine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_refined_masc", form := Wordlist.refined.analysis,
      target := Wordlist.refined_masc.analysis, relation := .masculine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_tough_masc", form := Wordlist.tough.analysis,
      target := Wordlist.tough_masc.analysis, relation := .masculine, source := [
        ⟨"alderete-2001", "(48b)"⟩
      ] }]
  | .feminine => [
    { id := "alderete2001_r_wise_fem", form := Wordlist.wise.analysis,
      target := Wordlist.wise_fem.analysis, relation := .feminine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_stiff_fem", form := Wordlist.stiff.analysis,
      target := Wordlist.stiff_fem.analysis, relation := .feminine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_bald_fem", form := Wordlist.bald.analysis,
      target := Wordlist.bald_fem.analysis, relation := .feminine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_paralysed_fem", form := Wordlist.paralysed.analysis,
      target := Wordlist.paralysed_fem.analysis, relation := .feminine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_refined_fem", form := Wordlist.refined.analysis,
      target := Wordlist.refined_fem.analysis, relation := .feminine, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] }]
  | .comparative => [
    { id := "alderete2001_r_wise_cmp", form := Wordlist.wise.analysis,
      target := Wordlist.wise_cmp.analysis, relation := .comparative, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_stiff_cmp", form := Wordlist.stiff.analysis,
      target := Wordlist.stiff_cmp.analysis, relation := .comparative, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_bald_cmp", form := Wordlist.bald.analysis,
      target := Wordlist.bald_cmp.analysis, relation := .comparative, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_paralysed_cmp", form := Wordlist.paralysed.analysis,
      target := Wordlist.paralysed_cmp.analysis, relation := .comparative, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] },
    { id := "alderete2001_r_refined_cmp", form := Wordlist.refined.analysis,
      target := Wordlist.refined_cmp.analysis, relation := .comparative, source := [
        ⟨"alderete-2001", "(42)"⟩
      ] }]

/-- Every relation the sources assert, between the forms' analyses. -/
def analysisRelations : List (FormRelation Relation Analysis) :=
  [.plural, .masculine, .feminine, .comparative].flatMap Relation.analysisRows

/-- Every analysis of the data. -/
def analyses : List Analysis := [arm_pl.analysis, walking_stick_pl.analysis, bone_pl.analysis,
  brother_pl.analysis, yondara.analysis, yondara_call.analysis, aburappoi.analysis,
  kazeppoi.analysis, kodomoppoi.analysis, adappoi.analysis, netuppoi.analysis, kizappoi.analysis,
  edokko.analysis, niigatakko.analysis, oosakakko.analysis, koobekko.analysis, nagoyakko.analysis,
  nyuuyookukko.analysis, hasi.analysis, wise_masc.analysis, wise_fem.analysis, wise_cmp.analysis,
  stiff_masc.analysis, stiff_fem.analysis, stiff_cmp.analysis, bald_masc.analysis,
  bald_fem.analysis, bald_cmp.analysis, paralysed_masc.analysis, paralysed_fem.analysis,
  paralysed_cmp.analysis, refined_masc.analysis, refined_fem.analysis, refined_cmp.analysis,
  tough_masc.analysis]

end Alderete2001.Wordlist
