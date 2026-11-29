module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `SiptarTorkenczy2000`: word forms

Auto-generated from `Linglib/Data/Wordlist/SiptarTorkenczy2000.json` by `scripts/gen_wordlist.py`.
Do not edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
SiptarTorkenczy2000.Wordlist`.
-/

@[expose] public section

namespace SiptarTorkenczy2000.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.house : CLDF.Wordlist.Lexeme :=
  { id := "house", languageId := "hung1274", parameterId := "house" }

def Lexemes.house_1pl : CLDF.Wordlist.Lexeme :=
  { id := "house_1pl", languageId := "hung1274", parameterId := "house_1pl" }

def Lexemes.house_abl : CLDF.Wordlist.Lexeme :=
  { id := "house_abl", languageId := "hung1274", parameterId := "house_abl" }

def Lexemes.house_dat : CLDF.Wordlist.Lexeme :=
  { id := "house_dat", languageId := "hung1274", parameterId := "house_dat" }

def Lexemes.house_all : CLDF.Wordlist.Lexeme :=
  { id := "house_all", languageId := "hung1274", parameterId := "house_all" }

def Lexemes.fire : CLDF.Wordlist.Lexeme :=
  { id := "fire", languageId := "hung1274", parameterId := "fire" }

def Lexemes.fire_1pl : CLDF.Wordlist.Lexeme :=
  { id := "fire_1pl", languageId := "hung1274", parameterId := "fire_1pl" }

def Lexemes.fire_abl : CLDF.Wordlist.Lexeme :=
  { id := "fire_abl", languageId := "hung1274", parameterId := "fire_abl" }

def Lexemes.fire_dat : CLDF.Wordlist.Lexeme :=
  { id := "fire_dat", languageId := "hung1274", parameterId := "fire_dat" }

def Lexemes.fire_all : CLDF.Wordlist.Lexeme :=
  { id := "fire_all", languageId := "hung1274", parameterId := "fire_all" }

def Lexemes.water : CLDF.Wordlist.Lexeme :=
  { id := "water", languageId := "hung1274", parameterId := "water" }

def Lexemes.water_1pl : CLDF.Wordlist.Lexeme :=
  { id := "water_1pl", languageId := "hung1274", parameterId := "water_1pl" }

def Lexemes.water_abl : CLDF.Wordlist.Lexeme :=
  { id := "water_abl", languageId := "hung1274", parameterId := "water_abl" }

def Lexemes.water_dat : CLDF.Wordlist.Lexeme :=
  { id := "water_dat", languageId := "hung1274", parameterId := "water_dat" }

def Lexemes.water_all : CLDF.Wordlist.Lexeme :=
  { id := "water_all", languageId := "hung1274", parameterId := "water_all" }

def Lexemes.red : CLDF.Wordlist.Lexeme :=
  { id := "red", languageId := "hung1274", parameterId := "red" }

def Lexemes.red_1pl : CLDF.Wordlist.Lexeme :=
  { id := "red_1pl", languageId := "hung1274", parameterId := "red_1pl" }

def Lexemes.red_abl : CLDF.Wordlist.Lexeme :=
  { id := "red_abl", languageId := "hung1274", parameterId := "red_abl" }

def Lexemes.red_dat : CLDF.Wordlist.Lexeme :=
  { id := "red_dat", languageId := "hung1274", parameterId := "red_dat" }

def Lexemes.red_all : CLDF.Wordlist.Lexeme :=
  { id := "red_all", languageId := "hung1274", parameterId := "red_all" }

def Lexemes.nuance : CLDF.Wordlist.Lexeme :=
  { id := "nuance", languageId := "hung1274", parameterId := "nuance" }

def Lexemes.nuance_1pl : CLDF.Wordlist.Lexeme :=
  { id := "nuance_1pl", languageId := "hung1274", parameterId := "nuance_1pl" }

def Lexemes.nuance_abl : CLDF.Wordlist.Lexeme :=
  { id := "nuance_abl", languageId := "hung1274", parameterId := "nuance_abl" }

def Lexemes.nuance_dat : CLDF.Wordlist.Lexeme :=
  { id := "nuance_dat", languageId := "hung1274", parameterId := "nuance_dat" }

def Lexemes.nuance_all : CLDF.Wordlist.Lexeme :=
  { id := "nuance_all", languageId := "hung1274", parameterId := "nuance_all" }

def Lexemes.old : CLDF.Wordlist.Lexeme :=
  { id := "old", languageId := "hung1274", parameterId := "old" }

def Lexemes.old_1pl : CLDF.Wordlist.Lexeme :=
  { id := "old_1pl", languageId := "hung1274", parameterId := "old_1pl" }

def Lexemes.old_abl : CLDF.Wordlist.Lexeme :=
  { id := "old_abl", languageId := "hung1274", parameterId := "old_abl" }

def Lexemes.old_dat : CLDF.Wordlist.Lexeme :=
  { id := "old_dat", languageId := "hung1274", parameterId := "old_dat" }

def Lexemes.old_all : CLDF.Wordlist.Lexeme :=
  { id := "old_all", languageId := "hung1274", parameterId := "old_all" }

def Lexemes.wart : CLDF.Wordlist.Lexeme :=
  { id := "wart", languageId := "hung1274", parameterId := "wart" }

def Lexemes.wart_1pl : CLDF.Wordlist.Lexeme :=
  { id := "wart_1pl", languageId := "hung1274", parameterId := "wart_1pl" }

def Lexemes.wart_abl : CLDF.Wordlist.Lexeme :=
  { id := "wart_abl", languageId := "hung1274", parameterId := "wart_abl" }

def Lexemes.wart_dat : CLDF.Wordlist.Lexeme :=
  { id := "wart_dat", languageId := "hung1274", parameterId := "wart_dat" }

def Lexemes.wart_all : CLDF.Wordlist.Lexeme :=
  { id := "wart_all", languageId := "hung1274", parameterId := "wart_all" }

def Lexemes.driver : CLDF.Wordlist.Lexeme :=
  { id := "driver", languageId := "hung1274", parameterId := "driver" }

def Lexemes.driver_1pl : CLDF.Wordlist.Lexeme :=
  { id := "driver_1pl", languageId := "hung1274", parameterId := "driver_1pl" }

def Lexemes.driver_abl : CLDF.Wordlist.Lexeme :=
  { id := "driver_abl", languageId := "hung1274", parameterId := "driver_abl" }

def Lexemes.driver_dat : CLDF.Wordlist.Lexeme :=
  { id := "driver_dat", languageId := "hung1274", parameterId := "driver_dat" }

def Lexemes.driver_all : CLDF.Wordlist.Lexeme :=
  { id := "driver_all", languageId := "hung1274", parameterId := "driver_all" }

def Lexemes.paper : CLDF.Wordlist.Lexeme :=
  { id := "paper", languageId := "hung1274", parameterId := "paper" }

def Lexemes.paper_1pl : CLDF.Wordlist.Lexeme :=
  { id := "paper_1pl", languageId := "hung1274", parameterId := "paper_1pl" }

def Lexemes.paper_abl : CLDF.Wordlist.Lexeme :=
  { id := "paper_abl", languageId := "hung1274", parameterId := "paper_abl" }

def Lexemes.paper_dat : CLDF.Wordlist.Lexeme :=
  { id := "paper_dat", languageId := "hung1274", parameterId := "paper_dat" }

def Lexemes.paper_all : CLDF.Wordlist.Lexeme :=
  { id := "paper_all", languageId := "hung1274", parameterId := "paper_all" }

def Lexemes.bridge : CLDF.Wordlist.Lexeme :=
  { id := "bridge", languageId := "hung1274", parameterId := "bridge" }

def Lexemes.bridge_1pl : CLDF.Wordlist.Lexeme :=
  { id := "bridge_1pl", languageId := "hung1274", parameterId := "bridge_1pl" }

def Lexemes.bridge_abl : CLDF.Wordlist.Lexeme :=
  { id := "bridge_abl", languageId := "hung1274", parameterId := "bridge_abl" }

def Lexemes.bridge_dat : CLDF.Wordlist.Lexeme :=
  { id := "bridge_dat", languageId := "hung1274", parameterId := "bridge_dat" }

def Lexemes.bridge_all : CLDF.Wordlist.Lexeme :=
  { id := "bridge_all", languageId := "hung1274", parameterId := "bridge_all" }

def Lexemes.codex : CLDF.Wordlist.Lexeme :=
  { id := "codex", languageId := "hung1274", parameterId := "codex" }

def Lexemes.codex_1pl : CLDF.Wordlist.Lexeme :=
  { id := "codex_1pl", languageId := "hung1274", parameterId := "codex_1pl" }

def Lexemes.codex_abl : CLDF.Wordlist.Lexeme :=
  { id := "codex_abl", languageId := "hung1274", parameterId := "codex_abl" }

def Lexemes.codex_dat : CLDF.Wordlist.Lexeme :=
  { id := "codex_dat", languageId := "hung1274", parameterId := "codex_dat" }

def Lexemes.codex_all : CLDF.Wordlist.Lexeme :=
  { id := "codex_all", languageId := "hung1274", parameterId := "codex_all" }

def Lexemes.jungle : CLDF.Wordlist.Lexeme :=
  { id := "jungle", languageId := "hung1274", parameterId := "jungle" }

def Lexemes.jungle_iness : CLDF.Wordlist.Lexeme :=
  { id := "jungle_iness", languageId := "hung1274", parameterId := "jungle_iness" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | house
  | house_1pl
  | house_abl
  | house_dat
  | house_all
  | fire
  | fire_1pl
  | fire_abl
  | fire_dat
  | fire_all
  | water
  | water_1pl
  | water_abl
  | water_dat
  | water_all
  | red
  | red_1pl
  | red_abl
  | red_dat
  | red_all
  | nuance
  | nuance_1pl
  | nuance_abl
  | nuance_dat
  | nuance_all
  | old
  | old_1pl
  | old_abl
  | old_dat
  | old_all
  | wart
  | wart_1pl
  | wart_abl
  | wart_dat
  | wart_all
  | driver
  | driver_1pl
  | driver_abl
  | driver_dat
  | driver_all
  | paper
  | paper_1pl
  | paper_abl
  | paper_dat
  | paper_all
  | bridge
  | bridge_1pl
  | bridge_abl
  | bridge_dat
  | bridge_all
  | codex
  | codex_1pl
  | codex_abl
  | codex_dat
  | codex_all
  | jungle
  | jungle_iness
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .house => Lexemes.house
  | .house_1pl => Lexemes.house_1pl
  | .house_abl => Lexemes.house_abl
  | .house_dat => Lexemes.house_dat
  | .house_all => Lexemes.house_all
  | .fire => Lexemes.fire
  | .fire_1pl => Lexemes.fire_1pl
  | .fire_abl => Lexemes.fire_abl
  | .fire_dat => Lexemes.fire_dat
  | .fire_all => Lexemes.fire_all
  | .water => Lexemes.water
  | .water_1pl => Lexemes.water_1pl
  | .water_abl => Lexemes.water_abl
  | .water_dat => Lexemes.water_dat
  | .water_all => Lexemes.water_all
  | .red => Lexemes.red
  | .red_1pl => Lexemes.red_1pl
  | .red_abl => Lexemes.red_abl
  | .red_dat => Lexemes.red_dat
  | .red_all => Lexemes.red_all
  | .nuance => Lexemes.nuance
  | .nuance_1pl => Lexemes.nuance_1pl
  | .nuance_abl => Lexemes.nuance_abl
  | .nuance_dat => Lexemes.nuance_dat
  | .nuance_all => Lexemes.nuance_all
  | .old => Lexemes.old
  | .old_1pl => Lexemes.old_1pl
  | .old_abl => Lexemes.old_abl
  | .old_dat => Lexemes.old_dat
  | .old_all => Lexemes.old_all
  | .wart => Lexemes.wart
  | .wart_1pl => Lexemes.wart_1pl
  | .wart_abl => Lexemes.wart_abl
  | .wart_dat => Lexemes.wart_dat
  | .wart_all => Lexemes.wart_all
  | .driver => Lexemes.driver
  | .driver_1pl => Lexemes.driver_1pl
  | .driver_abl => Lexemes.driver_abl
  | .driver_dat => Lexemes.driver_dat
  | .driver_all => Lexemes.driver_all
  | .paper => Lexemes.paper
  | .paper_1pl => Lexemes.paper_1pl
  | .paper_abl => Lexemes.paper_abl
  | .paper_dat => Lexemes.paper_dat
  | .paper_all => Lexemes.paper_all
  | .bridge => Lexemes.bridge
  | .bridge_1pl => Lexemes.bridge_1pl
  | .bridge_abl => Lexemes.bridge_abl
  | .bridge_dat => Lexemes.bridge_dat
  | .bridge_all => Lexemes.bridge_all
  | .codex => Lexemes.codex
  | .codex_1pl => Lexemes.codex_1pl
  | .codex_abl => Lexemes.codex_abl
  | .codex_dat => Lexemes.codex_dat
  | .codex_all => Lexemes.codex_all
  | .jungle => Lexemes.jungle
  | .jungle_iness => Lexemes.jungle_iness

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.house, .house_1pl, .house_abl, .house_dat, .house_all, .fire,
  .fire_1pl, .fire_abl, .fire_dat, .fire_all, .water, .water_1pl, .water_abl, .water_dat,
  .water_all, .red, .red_1pl, .red_abl, .red_dat, .red_all, .nuance, .nuance_1pl, .nuance_abl,
  .nuance_dat, .nuance_all, .old, .old_1pl, .old_abl, .old_dat, .old_all, .wart, .wart_1pl,
  .wart_abl, .wart_dat, .wart_all, .driver, .driver_1pl, .driver_abl, .driver_dat, .driver_all,
  .paper, .paper_1pl, .paper_abl, .paper_dat, .paper_all, .bridge, .bridge_1pl, .bridge_abl,
  .bridge_dat, .bridge_all, .codex, .codex_1pl, .codex_abl, .codex_dat, .codex_all, .jungle,
  .jungle_iness]

def haz : Form Cell :=
  { id := "siptartorkenczy2000_haz"
    lexeme := Lexemes.house
    cell := ()
    form := "ház"
    segments := ["h", "á", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(13)"⟩
    ] }

def hazunk : Form Cell :=
  { id := "siptartorkenczy2000_hazunk"
    lexeme := Lexemes.house_1pl
    cell := ()
    form := "házunk"
    segments := ["h", "á", "z", "u", "n", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(13a)"⟩
    ] }

def haztol : Form Cell :=
  { id := "siptartorkenczy2000_haztol"
    lexeme := Lexemes.house_abl
    cell := ()
    form := "háztól"
    segments := ["h", "á", "z", "t", "ó", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "(13b)"⟩
    ] }

def haznak : Form Cell :=
  { id := "siptartorkenczy2000_haznak"
    lexeme := Lexemes.house_dat
    cell := ()
    form := "háznak"
    segments := ["h", "á", "z", "n", "a", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(13c)"⟩
    ] }

def hazhoz : Form Cell :=
  { id := "siptartorkenczy2000_hazhoz"
    lexeme := Lexemes.house_all
    cell := ()
    form := "házhoz"
    segments := ["h", "á", "z", "h", "o", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(13d)"⟩
    ] }

def tuz : Form Cell :=
  { id := "siptartorkenczy2000_tuz"
    lexeme := Lexemes.fire
    cell := ()
    form := "tűz"
    segments := ["t", "ű", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(14)"⟩
    ] }

def tuzunk : Form Cell :=
  { id := "siptartorkenczy2000_tuzunk"
    lexeme := Lexemes.fire_1pl
    cell := ()
    form := "tüzünk"
    segments := ["t", "ü", "z", "ü", "n", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(14a)"⟩
    ] }

def tuztol : Form Cell :=
  { id := "siptartorkenczy2000_tuztol"
    lexeme := Lexemes.fire_abl
    cell := ()
    form := "tűztől"
    segments := ["t", "ű", "z", "t", "ő", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "(14b)"⟩
    ] }

def tuznek : Form Cell :=
  { id := "siptartorkenczy2000_tuznek"
    lexeme := Lexemes.fire_dat
    cell := ()
    form := "tűznek"
    segments := ["t", "ű", "z", "n", "e", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(14c)"⟩
    ] }

def tuzhoz : Form Cell :=
  { id := "siptartorkenczy2000_tuzhoz"
    lexeme := Lexemes.fire_all
    cell := ()
    form := "tűzhöz"
    segments := ["t", "ű", "z", "h", "ö", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(14d)"⟩
    ] }

def viz : Form Cell :=
  { id := "siptartorkenczy2000_viz"
    lexeme := Lexemes.water
    cell := ()
    form := "víz"
    segments := ["v", "í", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(15)"⟩
    ] }

def vizunk : Form Cell :=
  { id := "siptartorkenczy2000_vizunk"
    lexeme := Lexemes.water_1pl
    cell := ()
    form := "vizünk"
    segments := ["v", "i", "z", "ü", "n", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(15a)"⟩
    ] }

def viztol : Form Cell :=
  { id := "siptartorkenczy2000_viztol"
    lexeme := Lexemes.water_abl
    cell := ()
    form := "víztől"
    segments := ["v", "í", "z", "t", "ő", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "(15b)"⟩
    ] }

def viznek : Form Cell :=
  { id := "siptartorkenczy2000_viznek"
    lexeme := Lexemes.water_dat
    cell := ()
    form := "víznek"
    segments := ["v", "í", "z", "n", "e", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(15c)"⟩
    ] }

def vizhez : Form Cell :=
  { id := "siptartorkenczy2000_vizhez"
    lexeme := Lexemes.water_all
    cell := ()
    form := "vízhez"
    segments := ["v", "í", "z", "h", "e", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(15d)"⟩
    ] }

def piros : Form Cell :=
  { id := "siptartorkenczy2000_piros"
    lexeme := Lexemes.red
    cell := ()
    form := "piros"
    segments := ["p", "i", "r", "o", "s"]
    source := [
      ⟨"siptar-torkenczy-2000", "(16)"⟩
    ] }

def pirosunk : Form Cell :=
  { id := "siptartorkenczy2000_pirosunk"
    lexeme := Lexemes.red_1pl
    cell := ()
    form := "pirosunk"
    segments := ["p", "i", "r", "o", "s", "u", "n", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(16a)"⟩
    ] }

def pirostol : Form Cell :=
  { id := "siptartorkenczy2000_pirostol"
    lexeme := Lexemes.red_abl
    cell := ()
    form := "pirostól"
    segments := ["p", "i", "r", "o", "s", "t", "ó", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "(16b)"⟩
    ] }

def pirosnak : Form Cell :=
  { id := "siptartorkenczy2000_pirosnak"
    lexeme := Lexemes.red_dat
    cell := ()
    form := "pirosnak"
    segments := ["p", "i", "r", "o", "s", "n", "a", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(16c)"⟩
    ] }

def piroshoz : Form Cell :=
  { id := "siptartorkenczy2000_piroshoz"
    lexeme := Lexemes.red_all
    cell := ()
    form := "piroshoz"
    segments := ["p", "i", "r", "o", "s", "h", "o", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(16d)"⟩
    ] }

def nuansz : Form Cell :=
  { id := "siptartorkenczy2000_nuansz"
    lexeme := Lexemes.nuance
    cell := ()
    form := "nüansz"
    segments := ["n", "ü", "a", "n", "sz"]
    source := [
      ⟨"siptar-torkenczy-2000", "(17)"⟩
    ] }

def nuanszunk : Form Cell :=
  { id := "siptartorkenczy2000_nuanszunk"
    lexeme := Lexemes.nuance_1pl
    cell := ()
    form := "nüanszunk"
    segments := ["n", "ü", "a", "n", "sz", "u", "n", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(17a)"⟩
    ] }

def nuansztol : Form Cell :=
  { id := "siptartorkenczy2000_nuansztol"
    lexeme := Lexemes.nuance_abl
    cell := ()
    form := "nüansztól"
    segments := ["n", "ü", "a", "n", "sz", "t", "ó", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "(17b)"⟩
    ] }

def nuansznak : Form Cell :=
  { id := "siptartorkenczy2000_nuansznak"
    lexeme := Lexemes.nuance_dat
    cell := ()
    form := "nüansznak"
    segments := ["n", "ü", "a", "n", "sz", "n", "a", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(17c)"⟩
    ] }

def nuanszhoz : Form Cell :=
  { id := "siptartorkenczy2000_nuanszhoz"
    lexeme := Lexemes.nuance_all
    cell := ()
    form := "nüanszhoz"
    segments := ["n", "ü", "a", "n", "sz", "h", "o", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(17d)"⟩
    ] }

def oreg : Form Cell :=
  { id := "siptartorkenczy2000_oreg"
    lexeme := Lexemes.old
    cell := ()
    form := "öreg"
    segments := ["ö", "r", "e", "g"]
    source := [
      ⟨"siptar-torkenczy-2000", "(18)"⟩
    ] }

def oregunk : Form Cell :=
  { id := "siptartorkenczy2000_oregunk"
    lexeme := Lexemes.old_1pl
    cell := ()
    form := "öregünk"
    segments := ["ö", "r", "e", "g", "ü", "n", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(18a)"⟩
    ] }

def oregtol : Form Cell :=
  { id := "siptartorkenczy2000_oregtol"
    lexeme := Lexemes.old_abl
    cell := ()
    form := "öregtől"
    segments := ["ö", "r", "e", "g", "t", "ő", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "(18b)"⟩
    ] }

def oregnek : Form Cell :=
  { id := "siptartorkenczy2000_oregnek"
    lexeme := Lexemes.old_dat
    cell := ()
    form := "öregnek"
    segments := ["ö", "r", "e", "g", "n", "e", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(18c)"⟩
    ] }

def oreghez : Form Cell :=
  { id := "siptartorkenczy2000_oreghez"
    lexeme := Lexemes.old_all
    cell := ()
    form := "öreghez"
    segments := ["ö", "r", "e", "g", "h", "e", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(18d)"⟩
    ] }

def szemolcs : Form Cell :=
  { id := "siptartorkenczy2000_szemolcs"
    lexeme := Lexemes.wart
    cell := ()
    form := "szemölcs"
    segments := ["sz", "e", "m", "ö", "l", "cs"]
    source := [
      ⟨"siptar-torkenczy-2000", "(19)"⟩
    ] }

def szemolcsunk : Form Cell :=
  { id := "siptartorkenczy2000_szemolcsunk"
    lexeme := Lexemes.wart_1pl
    cell := ()
    form := "szemölcsünk"
    segments := ["sz", "e", "m", "ö", "l", "cs", "ü", "n", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(19a)"⟩
    ] }

def szemolcstol : Form Cell :=
  { id := "siptartorkenczy2000_szemolcstol"
    lexeme := Lexemes.wart_abl
    cell := ()
    form := "szemölcstől"
    segments := ["sz", "e", "m", "ö", "l", "cs", "t", "ő", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "(19b)"⟩
    ] }

def szemolcsnek : Form Cell :=
  { id := "siptartorkenczy2000_szemolcsnek"
    lexeme := Lexemes.wart_dat
    cell := ()
    form := "szemölcsnek"
    segments := ["sz", "e", "m", "ö", "l", "cs", "n", "e", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(19c)"⟩
    ] }

def szemolcshoz : Form Cell :=
  { id := "siptartorkenczy2000_szemolcshoz"
    lexeme := Lexemes.wart_all
    cell := ()
    form := "szemölcshöz"
    segments := ["sz", "e", "m", "ö", "l", "cs", "h", "ö", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(19d)"⟩
    ] }

def sofor : Form Cell :=
  { id := "siptartorkenczy2000_sofor"
    lexeme := Lexemes.driver
    cell := ()
    form := "sofőr"
    segments := ["s", "o", "f", "ő", "r"]
    source := [
      ⟨"siptar-torkenczy-2000", "(20)"⟩
    ] }

def soforunk : Form Cell :=
  { id := "siptartorkenczy2000_soforunk"
    lexeme := Lexemes.driver_1pl
    cell := ()
    form := "sofőrünk"
    segments := ["s", "o", "f", "ő", "r", "ü", "n", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(20a)"⟩
    ] }

def sofortol : Form Cell :=
  { id := "siptartorkenczy2000_sofortol"
    lexeme := Lexemes.driver_abl
    cell := ()
    form := "sofőrtől"
    segments := ["s", "o", "f", "ő", "r", "t", "ő", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "(20b)"⟩
    ] }

def sofornek : Form Cell :=
  { id := "siptartorkenczy2000_sofornek"
    lexeme := Lexemes.driver_dat
    cell := ()
    form := "sofőrnek"
    segments := ["s", "o", "f", "ő", "r", "n", "e", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(20c)"⟩
    ] }

def soforhoz : Form Cell :=
  { id := "siptartorkenczy2000_soforhoz"
    lexeme := Lexemes.driver_all
    cell := ()
    form := "sofőrhöz"
    segments := ["s", "o", "f", "ő", "r", "h", "ö", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(20d)"⟩
    ] }

def papir : Form Cell :=
  { id := "siptartorkenczy2000_papir"
    lexeme := Lexemes.paper
    cell := ()
    form := "papír"
    segments := ["p", "a", "p", "í", "r"]
    source := [
      ⟨"siptar-torkenczy-2000", "(21)"⟩
    ] }

def papirunk : Form Cell :=
  { id := "siptartorkenczy2000_papirunk"
    lexeme := Lexemes.paper_1pl
    cell := ()
    form := "papírunk"
    segments := ["p", "a", "p", "í", "r", "u", "n", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(21a)"⟩
    ] }

def papirtol : Form Cell :=
  { id := "siptartorkenczy2000_papirtol"
    lexeme := Lexemes.paper_abl
    cell := ()
    form := "papírtól"
    segments := ["p", "a", "p", "í", "r", "t", "ó", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "(21b)"⟩
    ] }

def papirnak : Form Cell :=
  { id := "siptartorkenczy2000_papirnak"
    lexeme := Lexemes.paper_dat
    cell := ()
    form := "papírnak"
    segments := ["p", "a", "p", "í", "r", "n", "a", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(21c)"⟩
    ] }

def papirhoz : Form Cell :=
  { id := "siptartorkenczy2000_papirhoz"
    lexeme := Lexemes.paper_all
    cell := ()
    form := "papírhoz"
    segments := ["p", "a", "p", "í", "r", "h", "o", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(21d)"⟩
    ] }

def hid : Form Cell :=
  { id := "siptartorkenczy2000_hid"
    lexeme := Lexemes.bridge
    cell := ()
    form := "híd"
    segments := ["h", "í", "d"]
    source := [
      ⟨"siptar-torkenczy-2000", "(22)"⟩
    ] }

def hidunk : Form Cell :=
  { id := "siptartorkenczy2000_hidunk"
    lexeme := Lexemes.bridge_1pl
    cell := ()
    form := "hidunk"
    segments := ["h", "i", "d", "u", "n", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(22a)"⟩
    ] }

def hidtol : Form Cell :=
  { id := "siptartorkenczy2000_hidtol"
    lexeme := Lexemes.bridge_abl
    cell := ()
    form := "hídtól"
    segments := ["h", "í", "d", "t", "ó", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "(22b)"⟩
    ] }

def hidnak : Form Cell :=
  { id := "siptartorkenczy2000_hidnak"
    lexeme := Lexemes.bridge_dat
    cell := ()
    form := "hídnak"
    segments := ["h", "í", "d", "n", "a", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(22c)"⟩
    ] }

def hidhoz : Form Cell :=
  { id := "siptartorkenczy2000_hidhoz"
    lexeme := Lexemes.bridge_all
    cell := ()
    form := "hídhoz"
    segments := ["h", "í", "d", "h", "o", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(22d)"⟩
    ] }

def kodex : Form Cell :=
  { id := "siptartorkenczy2000_kodex"
    lexeme := Lexemes.codex
    cell := ()
    form := "kódex"
    segments := ["k", "ó", "d", "e", "x"]
    source := [
      ⟨"siptar-torkenczy-2000", "(23)"⟩
    ] }

def kodexunk : Form Cell :=
  { id := "siptartorkenczy2000_kodexunk"
    lexeme := Lexemes.codex_1pl
    cell := ()
    form := "kódexünk"
    segments := ["k", "ó", "d", "e", "x", "ü", "n", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(23a)"⟩
    ] }

def kodextol : Form Cell :=
  { id := "siptartorkenczy2000_kodextol"
    lexeme := Lexemes.codex_abl
    cell := ()
    form := "kódextől"
    segments := ["k", "ó", "d", "e", "x", "t", "ő", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "(23b)"⟩
    ] }

def kodexnek : Form Cell :=
  { id := "siptartorkenczy2000_kodexnek"
    lexeme := Lexemes.codex_dat
    cell := ()
    form := "kódexnek"
    segments := ["k", "ó", "d", "e", "x", "n", "e", "k"]
    source := [
      ⟨"siptar-torkenczy-2000", "(23c)"⟩
    ] }

def kodexhez : Form Cell :=
  { id := "siptartorkenczy2000_kodexhez"
    lexeme := Lexemes.codex_all
    cell := ()
    form := "kódexhez"
    segments := ["k", "ó", "d", "e", "x", "h", "e", "z"]
    source := [
      ⟨"siptar-torkenczy-2000", "(23d)"⟩
    ] }

def dzsungel : Form Cell :=
  { id := "siptartorkenczy2000_dzsungel"
    lexeme := Lexemes.jungle
    cell := ()
    form := "dzsungel"
    segments := ["dzs", "u", "n", "g", "e", "l"]
    source := [
      ⟨"siptar-torkenczy-2000", "section 3.2.3.1"⟩
    ] }

def dzsungelban : Form Cell :=
  { id := "siptartorkenczy2000_dzsungelban"
    lexeme := Lexemes.jungle_iness
    cell := ()
    form := "dzsungelban"
    segments := ["dzs", "u", "n", "g", "e", "l", "b", "a", "n"]
    source := [
      ⟨"siptar-torkenczy-2000", "section 3.2.3.1"⟩
    ] }

def dzsungelben : Form Cell :=
  { id := "siptartorkenczy2000_dzsungelben"
    lexeme := Lexemes.jungle_iness
    cell := ()
    form := "dzsungelben"
    segments := ["dzs", "u", "n", "g", "e", "l", "b", "e", "n"]
    source := [
      ⟨"siptar-torkenczy-2000", "section 3.2.3.1"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .house => fun _ => [Wordlist.haz]
  | .house_1pl => fun _ => [Wordlist.hazunk]
  | .house_abl => fun _ => [Wordlist.haztol]
  | .house_dat => fun _ => [Wordlist.haznak]
  | .house_all => fun _ => [Wordlist.hazhoz]
  | .fire => fun _ => [Wordlist.tuz]
  | .fire_1pl => fun _ => [Wordlist.tuzunk]
  | .fire_abl => fun _ => [Wordlist.tuztol]
  | .fire_dat => fun _ => [Wordlist.tuznek]
  | .fire_all => fun _ => [Wordlist.tuzhoz]
  | .water => fun _ => [Wordlist.viz]
  | .water_1pl => fun _ => [Wordlist.vizunk]
  | .water_abl => fun _ => [Wordlist.viztol]
  | .water_dat => fun _ => [Wordlist.viznek]
  | .water_all => fun _ => [Wordlist.vizhez]
  | .red => fun _ => [Wordlist.piros]
  | .red_1pl => fun _ => [Wordlist.pirosunk]
  | .red_abl => fun _ => [Wordlist.pirostol]
  | .red_dat => fun _ => [Wordlist.pirosnak]
  | .red_all => fun _ => [Wordlist.piroshoz]
  | .nuance => fun _ => [Wordlist.nuansz]
  | .nuance_1pl => fun _ => [Wordlist.nuanszunk]
  | .nuance_abl => fun _ => [Wordlist.nuansztol]
  | .nuance_dat => fun _ => [Wordlist.nuansznak]
  | .nuance_all => fun _ => [Wordlist.nuanszhoz]
  | .old => fun _ => [Wordlist.oreg]
  | .old_1pl => fun _ => [Wordlist.oregunk]
  | .old_abl => fun _ => [Wordlist.oregtol]
  | .old_dat => fun _ => [Wordlist.oregnek]
  | .old_all => fun _ => [Wordlist.oreghez]
  | .wart => fun _ => [Wordlist.szemolcs]
  | .wart_1pl => fun _ => [Wordlist.szemolcsunk]
  | .wart_abl => fun _ => [Wordlist.szemolcstol]
  | .wart_dat => fun _ => [Wordlist.szemolcsnek]
  | .wart_all => fun _ => [Wordlist.szemolcshoz]
  | .driver => fun _ => [Wordlist.sofor]
  | .driver_1pl => fun _ => [Wordlist.soforunk]
  | .driver_abl => fun _ => [Wordlist.sofortol]
  | .driver_dat => fun _ => [Wordlist.sofornek]
  | .driver_all => fun _ => [Wordlist.soforhoz]
  | .paper => fun _ => [Wordlist.papir]
  | .paper_1pl => fun _ => [Wordlist.papirunk]
  | .paper_abl => fun _ => [Wordlist.papirtol]
  | .paper_dat => fun _ => [Wordlist.papirnak]
  | .paper_all => fun _ => [Wordlist.papirhoz]
  | .bridge => fun _ => [Wordlist.hid]
  | .bridge_1pl => fun _ => [Wordlist.hidunk]
  | .bridge_abl => fun _ => [Wordlist.hidtol]
  | .bridge_dat => fun _ => [Wordlist.hidnak]
  | .bridge_all => fun _ => [Wordlist.hidhoz]
  | .codex => fun _ => [Wordlist.kodex]
  | .codex_1pl => fun _ => [Wordlist.kodexunk]
  | .codex_abl => fun _ => [Wordlist.kodextol]
  | .codex_dat => fun _ => [Wordlist.kodexnek]
  | .codex_all => fun _ => [Wordlist.kodexhez]
  | .jungle => fun _ => [Wordlist.dzsungel]
  | .jungle_iness => fun _ => [Wordlist.dzsungelban, Wordlist.dzsungelben]

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- The relations the sources assert between forms. -/
inductive Relation where
  /-- The relation the source names `1pl`. -/
  | «1pl»
  /-- The relation the source names `ablative`. -/
  | ablative
  /-- The relation the source names `dative`. -/
  | dative
  /-- The relation the source names `allative`. -/
  | allative
  /-- The relation the source names `inessive`. -/
  | inessive
  deriving DecidableEq, Repr, Fintype

/-- The source's name for each relation. -/
def Relation.label : Relation → String
  | .«1pl» => "1pl"
  | .ablative => "ablative"
  | .dative => "dative"
  | .allative => "allative"
  | .inessive => "inessive"

/-- The source's analysis of a form, its parse rather than data. -/
structure Analysis where
  /-- The form analysed. -/
  form : Form Cell
  /-- The `Class` column. -/
  stemClass : Option String := none
  deriving DecidableEq, Repr

def haz.analysis : Analysis :=
  { form := haz,
    stemClass := some "IA-b" }

def hazunk.analysis : Analysis :=
  { form := hazunk }

def haztol.analysis : Analysis :=
  { form := haztol }

def haznak.analysis : Analysis :=
  { form := haznak }

def hazhoz.analysis : Analysis :=
  { form := hazhoz }

def tuz.analysis : Analysis :=
  { form := tuz,
    stemClass := some "IA-f" }

def tuzunk.analysis : Analysis :=
  { form := tuzunk }

def tuztol.analysis : Analysis :=
  { form := tuztol }

def tuznek.analysis : Analysis :=
  { form := tuznek }

def tuzhoz.analysis : Analysis :=
  { form := tuzhoz }

def viz.analysis : Analysis :=
  { form := viz,
    stemClass := some "IIA-f" }

def vizunk.analysis : Analysis :=
  { form := vizunk }

def viztol.analysis : Analysis :=
  { form := viztol }

def viznek.analysis : Analysis :=
  { form := viznek }

def vizhez.analysis : Analysis :=
  { form := vizhez }

def piros.analysis : Analysis :=
  { form := piros,
    stemClass := some "IA-b" }

def pirosunk.analysis : Analysis :=
  { form := pirosunk }

def pirostol.analysis : Analysis :=
  { form := pirostol }

def pirosnak.analysis : Analysis :=
  { form := pirosnak }

def piroshoz.analysis : Analysis :=
  { form := piroshoz }

def nuansz.analysis : Analysis :=
  { form := nuansz,
    stemClass := some "IB-b" }

def nuanszunk.analysis : Analysis :=
  { form := nuanszunk }

def nuansztol.analysis : Analysis :=
  { form := nuansztol }

def nuansznak.analysis : Analysis :=
  { form := nuansznak }

def nuanszhoz.analysis : Analysis :=
  { form := nuanszhoz }

def oreg.analysis : Analysis :=
  { form := oreg,
    stemClass := some "IIB-f" }

def oregunk.analysis : Analysis :=
  { form := oregunk }

def oregtol.analysis : Analysis :=
  { form := oregtol }

def oregnek.analysis : Analysis :=
  { form := oregnek }

def oreghez.analysis : Analysis :=
  { form := oreghez }

def szemolcs.analysis : Analysis :=
  { form := szemolcs,
    stemClass := some "IA-f" }

def szemolcsunk.analysis : Analysis :=
  { form := szemolcsunk }

def szemolcstol.analysis : Analysis :=
  { form := szemolcstol }

def szemolcsnek.analysis : Analysis :=
  { form := szemolcsnek }

def szemolcshoz.analysis : Analysis :=
  { form := szemolcshoz }

def sofor.analysis : Analysis :=
  { form := sofor,
    stemClass := some "IB-f" }

def soforunk.analysis : Analysis :=
  { form := soforunk }

def sofortol.analysis : Analysis :=
  { form := sofortol }

def sofornek.analysis : Analysis :=
  { form := sofornek }

def soforhoz.analysis : Analysis :=
  { form := soforhoz }

def papir.analysis : Analysis :=
  { form := papir,
    stemClass := some "IIB-b" }

def papirunk.analysis : Analysis :=
  { form := papirunk }

def papirtol.analysis : Analysis :=
  { form := papirtol }

def papirnak.analysis : Analysis :=
  { form := papirnak }

def papirhoz.analysis : Analysis :=
  { form := papirhoz }

def hid.analysis : Analysis :=
  { form := hid,
    stemClass := some "IIA-b" }

def hidunk.analysis : Analysis :=
  { form := hidunk }

def hidtol.analysis : Analysis :=
  { form := hidtol }

def hidnak.analysis : Analysis :=
  { form := hidnak }

def hidhoz.analysis : Analysis :=
  { form := hidhoz }

def kodex.analysis : Analysis :=
  { form := kodex,
    stemClass := some "IB-f" }

def kodexunk.analysis : Analysis :=
  { form := kodexunk }

def kodextol.analysis : Analysis :=
  { form := kodextol }

def kodexnek.analysis : Analysis :=
  { form := kodexnek }

def kodexhez.analysis : Analysis :=
  { form := kodexhez }

def dzsungel.analysis : Analysis :=
  { form := dzsungel,
    stemClass := some "IIB-b/IB-f" }

def dzsungelban.analysis : Analysis :=
  { form := dzsungelban }

def dzsungelben.analysis : Analysis :=
  { form := dzsungelben }

/-- The source's analyses of the forms it accepts of a lexeme in a cell, in the order of
`Lexeme.forms`. -/
def Lexeme.analyses : Lexeme → Cell → List Analysis
  | .house => fun _ => [Wordlist.haz.analysis]
  | .house_1pl => fun _ => [Wordlist.hazunk.analysis]
  | .house_abl => fun _ => [Wordlist.haztol.analysis]
  | .house_dat => fun _ => [Wordlist.haznak.analysis]
  | .house_all => fun _ => [Wordlist.hazhoz.analysis]
  | .fire => fun _ => [Wordlist.tuz.analysis]
  | .fire_1pl => fun _ => [Wordlist.tuzunk.analysis]
  | .fire_abl => fun _ => [Wordlist.tuztol.analysis]
  | .fire_dat => fun _ => [Wordlist.tuznek.analysis]
  | .fire_all => fun _ => [Wordlist.tuzhoz.analysis]
  | .water => fun _ => [Wordlist.viz.analysis]
  | .water_1pl => fun _ => [Wordlist.vizunk.analysis]
  | .water_abl => fun _ => [Wordlist.viztol.analysis]
  | .water_dat => fun _ => [Wordlist.viznek.analysis]
  | .water_all => fun _ => [Wordlist.vizhez.analysis]
  | .red => fun _ => [Wordlist.piros.analysis]
  | .red_1pl => fun _ => [Wordlist.pirosunk.analysis]
  | .red_abl => fun _ => [Wordlist.pirostol.analysis]
  | .red_dat => fun _ => [Wordlist.pirosnak.analysis]
  | .red_all => fun _ => [Wordlist.piroshoz.analysis]
  | .nuance => fun _ => [Wordlist.nuansz.analysis]
  | .nuance_1pl => fun _ => [Wordlist.nuanszunk.analysis]
  | .nuance_abl => fun _ => [Wordlist.nuansztol.analysis]
  | .nuance_dat => fun _ => [Wordlist.nuansznak.analysis]
  | .nuance_all => fun _ => [Wordlist.nuanszhoz.analysis]
  | .old => fun _ => [Wordlist.oreg.analysis]
  | .old_1pl => fun _ => [Wordlist.oregunk.analysis]
  | .old_abl => fun _ => [Wordlist.oregtol.analysis]
  | .old_dat => fun _ => [Wordlist.oregnek.analysis]
  | .old_all => fun _ => [Wordlist.oreghez.analysis]
  | .wart => fun _ => [Wordlist.szemolcs.analysis]
  | .wart_1pl => fun _ => [Wordlist.szemolcsunk.analysis]
  | .wart_abl => fun _ => [Wordlist.szemolcstol.analysis]
  | .wart_dat => fun _ => [Wordlist.szemolcsnek.analysis]
  | .wart_all => fun _ => [Wordlist.szemolcshoz.analysis]
  | .driver => fun _ => [Wordlist.sofor.analysis]
  | .driver_1pl => fun _ => [Wordlist.soforunk.analysis]
  | .driver_abl => fun _ => [Wordlist.sofortol.analysis]
  | .driver_dat => fun _ => [Wordlist.sofornek.analysis]
  | .driver_all => fun _ => [Wordlist.soforhoz.analysis]
  | .paper => fun _ => [Wordlist.papir.analysis]
  | .paper_1pl => fun _ => [Wordlist.papirunk.analysis]
  | .paper_abl => fun _ => [Wordlist.papirtol.analysis]
  | .paper_dat => fun _ => [Wordlist.papirnak.analysis]
  | .paper_all => fun _ => [Wordlist.papirhoz.analysis]
  | .bridge => fun _ => [Wordlist.hid.analysis]
  | .bridge_1pl => fun _ => [Wordlist.hidunk.analysis]
  | .bridge_abl => fun _ => [Wordlist.hidtol.analysis]
  | .bridge_dat => fun _ => [Wordlist.hidnak.analysis]
  | .bridge_all => fun _ => [Wordlist.hidhoz.analysis]
  | .codex => fun _ => [Wordlist.kodex.analysis]
  | .codex_1pl => fun _ => [Wordlist.kodexunk.analysis]
  | .codex_abl => fun _ => [Wordlist.kodextol.analysis]
  | .codex_dat => fun _ => [Wordlist.kodexnek.analysis]
  | .codex_all => fun _ => [Wordlist.kodexhez.analysis]
  | .jungle => fun _ => [Wordlist.dzsungel.analysis]
  | .jungle_iness => fun _ => [Wordlist.dzsungelban.analysis, Wordlist.dzsungelben.analysis]

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.house, Lexemes.house_1pl, Lexemes.house_abl,
  Lexemes.house_dat, Lexemes.house_all, Lexemes.fire, Lexemes.fire_1pl, Lexemes.fire_abl,
  Lexemes.fire_dat, Lexemes.fire_all, Lexemes.water, Lexemes.water_1pl, Lexemes.water_abl,
  Lexemes.water_dat, Lexemes.water_all, Lexemes.red, Lexemes.red_1pl, Lexemes.red_abl,
  Lexemes.red_dat, Lexemes.red_all, Lexemes.nuance, Lexemes.nuance_1pl, Lexemes.nuance_abl,
  Lexemes.nuance_dat, Lexemes.nuance_all, Lexemes.old, Lexemes.old_1pl, Lexemes.old_abl,
  Lexemes.old_dat, Lexemes.old_all, Lexemes.wart, Lexemes.wart_1pl, Lexemes.wart_abl,
  Lexemes.wart_dat, Lexemes.wart_all, Lexemes.driver, Lexemes.driver_1pl, Lexemes.driver_abl,
  Lexemes.driver_dat, Lexemes.driver_all, Lexemes.paper, Lexemes.paper_1pl, Lexemes.paper_abl,
  Lexemes.paper_dat, Lexemes.paper_all, Lexemes.bridge, Lexemes.bridge_1pl, Lexemes.bridge_abl,
  Lexemes.bridge_dat, Lexemes.bridge_all, Lexemes.codex, Lexemes.codex_1pl, Lexemes.codex_abl,
  Lexemes.codex_dat, Lexemes.codex_all, Lexemes.jungle, Lexemes.jungle_iness]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [haz, hazunk, haztol, haznak, hazhoz, tuz, tuzunk, tuztol, tuznek,
  tuzhoz, viz, vizunk, viztol, viznek, vizhez, piros, pirosunk, pirostol, pirosnak, piroshoz,
  nuansz, nuanszunk, nuansztol, nuansznak, nuanszhoz, oreg, oregunk, oregtol, oregnek, oreghez,
  szemolcs, szemolcsunk, szemolcstol, szemolcsnek, szemolcshoz, sofor, soforunk, sofortol, sofornek,
  soforhoz, papir, papirunk, papirtol, papirnak, papirhoz, hid, hidunk, hidtol, hidnak, hidhoz,
  kodex, kodexunk, kodextol, kodexnek, kodexhez, dzsungel, dzsungelban, dzsungelben]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- The rows of each relation, in the order of the data. -/
def Relation.rows : Relation → List (FormRelation Relation (Form Cell))
  | .«1pl» => [
    { id := "siptartorkenczy2000_haz_siptartorkenczy2000_hazunk", form := Wordlist.haz,
      target := Wordlist.hazunk, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(13a)"⟩
      ] },
    { id := "siptartorkenczy2000_tuz_siptartorkenczy2000_tuzunk", form := Wordlist.tuz,
      target := Wordlist.tuzunk, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(14a)"⟩
      ] },
    { id := "siptartorkenczy2000_viz_siptartorkenczy2000_vizunk", form := Wordlist.viz,
      target := Wordlist.vizunk, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(15a)"⟩
      ] },
    { id := "siptartorkenczy2000_piros_siptartorkenczy2000_pirosunk", form := Wordlist.piros,
      target := Wordlist.pirosunk, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(16a)"⟩
      ] },
    { id := "siptartorkenczy2000_nuansz_siptartorkenczy2000_nuanszunk", form := Wordlist.nuansz,
      target := Wordlist.nuanszunk, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(17a)"⟩
      ] },
    { id := "siptartorkenczy2000_oreg_siptartorkenczy2000_oregunk", form := Wordlist.oreg,
      target := Wordlist.oregunk, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(18a)"⟩
      ] },
    { id := "siptartorkenczy2000_szemolcs_siptartorkenczy2000_szemolcsunk", form := Wordlist.szemolcs,
      target := Wordlist.szemolcsunk, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(19a)"⟩
      ] },
    { id := "siptartorkenczy2000_sofor_siptartorkenczy2000_soforunk", form := Wordlist.sofor,
      target := Wordlist.soforunk, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(20a)"⟩
      ] },
    { id := "siptartorkenczy2000_papir_siptartorkenczy2000_papirunk", form := Wordlist.papir,
      target := Wordlist.papirunk, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(21a)"⟩
      ] },
    { id := "siptartorkenczy2000_hid_siptartorkenczy2000_hidunk", form := Wordlist.hid,
      target := Wordlist.hidunk, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(22a)"⟩
      ] },
    { id := "siptartorkenczy2000_kodex_siptartorkenczy2000_kodexunk", form := Wordlist.kodex,
      target := Wordlist.kodexunk, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(23a)"⟩
      ] }]
  | .ablative => [
    { id := "siptartorkenczy2000_haz_siptartorkenczy2000_haztol", form := Wordlist.haz,
      target := Wordlist.haztol, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(13b)"⟩
      ] },
    { id := "siptartorkenczy2000_tuz_siptartorkenczy2000_tuztol", form := Wordlist.tuz,
      target := Wordlist.tuztol, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(14b)"⟩
      ] },
    { id := "siptartorkenczy2000_viz_siptartorkenczy2000_viztol", form := Wordlist.viz,
      target := Wordlist.viztol, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(15b)"⟩
      ] },
    { id := "siptartorkenczy2000_piros_siptartorkenczy2000_pirostol", form := Wordlist.piros,
      target := Wordlist.pirostol, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(16b)"⟩
      ] },
    { id := "siptartorkenczy2000_nuansz_siptartorkenczy2000_nuansztol", form := Wordlist.nuansz,
      target := Wordlist.nuansztol, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(17b)"⟩
      ] },
    { id := "siptartorkenczy2000_oreg_siptartorkenczy2000_oregtol", form := Wordlist.oreg,
      target := Wordlist.oregtol, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(18b)"⟩
      ] },
    { id := "siptartorkenczy2000_szemolcs_siptartorkenczy2000_szemolcstol", form := Wordlist.szemolcs,
      target := Wordlist.szemolcstol, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(19b)"⟩
      ] },
    { id := "siptartorkenczy2000_sofor_siptartorkenczy2000_sofortol", form := Wordlist.sofor,
      target := Wordlist.sofortol, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(20b)"⟩
      ] },
    { id := "siptartorkenczy2000_papir_siptartorkenczy2000_papirtol", form := Wordlist.papir,
      target := Wordlist.papirtol, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(21b)"⟩
      ] },
    { id := "siptartorkenczy2000_hid_siptartorkenczy2000_hidtol", form := Wordlist.hid,
      target := Wordlist.hidtol, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(22b)"⟩
      ] },
    { id := "siptartorkenczy2000_kodex_siptartorkenczy2000_kodextol", form := Wordlist.kodex,
      target := Wordlist.kodextol, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(23b)"⟩
      ] }]
  | .dative => [
    { id := "siptartorkenczy2000_haz_siptartorkenczy2000_haznak", form := Wordlist.haz,
      target := Wordlist.haznak, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(13c)"⟩
      ] },
    { id := "siptartorkenczy2000_tuz_siptartorkenczy2000_tuznek", form := Wordlist.tuz,
      target := Wordlist.tuznek, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(14c)"⟩
      ] },
    { id := "siptartorkenczy2000_viz_siptartorkenczy2000_viznek", form := Wordlist.viz,
      target := Wordlist.viznek, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(15c)"⟩
      ] },
    { id := "siptartorkenczy2000_piros_siptartorkenczy2000_pirosnak", form := Wordlist.piros,
      target := Wordlist.pirosnak, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(16c)"⟩
      ] },
    { id := "siptartorkenczy2000_nuansz_siptartorkenczy2000_nuansznak", form := Wordlist.nuansz,
      target := Wordlist.nuansznak, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(17c)"⟩
      ] },
    { id := "siptartorkenczy2000_oreg_siptartorkenczy2000_oregnek", form := Wordlist.oreg,
      target := Wordlist.oregnek, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(18c)"⟩
      ] },
    { id := "siptartorkenczy2000_szemolcs_siptartorkenczy2000_szemolcsnek", form := Wordlist.szemolcs,
      target := Wordlist.szemolcsnek, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(19c)"⟩
      ] },
    { id := "siptartorkenczy2000_sofor_siptartorkenczy2000_sofornek", form := Wordlist.sofor,
      target := Wordlist.sofornek, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(20c)"⟩
      ] },
    { id := "siptartorkenczy2000_papir_siptartorkenczy2000_papirnak", form := Wordlist.papir,
      target := Wordlist.papirnak, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(21c)"⟩
      ] },
    { id := "siptartorkenczy2000_hid_siptartorkenczy2000_hidnak", form := Wordlist.hid,
      target := Wordlist.hidnak, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(22c)"⟩
      ] },
    { id := "siptartorkenczy2000_kodex_siptartorkenczy2000_kodexnek", form := Wordlist.kodex,
      target := Wordlist.kodexnek, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(23c)"⟩
      ] }]
  | .allative => [
    { id := "siptartorkenczy2000_haz_siptartorkenczy2000_hazhoz", form := Wordlist.haz,
      target := Wordlist.hazhoz, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(13d)"⟩
      ] },
    { id := "siptartorkenczy2000_tuz_siptartorkenczy2000_tuzhoz", form := Wordlist.tuz,
      target := Wordlist.tuzhoz, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(14d)"⟩
      ] },
    { id := "siptartorkenczy2000_viz_siptartorkenczy2000_vizhez", form := Wordlist.viz,
      target := Wordlist.vizhez, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(15d)"⟩
      ] },
    { id := "siptartorkenczy2000_piros_siptartorkenczy2000_piroshoz", form := Wordlist.piros,
      target := Wordlist.piroshoz, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(16d)"⟩
      ] },
    { id := "siptartorkenczy2000_nuansz_siptartorkenczy2000_nuanszhoz", form := Wordlist.nuansz,
      target := Wordlist.nuanszhoz, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(17d)"⟩
      ] },
    { id := "siptartorkenczy2000_oreg_siptartorkenczy2000_oreghez", form := Wordlist.oreg,
      target := Wordlist.oreghez, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(18d)"⟩
      ] },
    { id := "siptartorkenczy2000_szemolcs_siptartorkenczy2000_szemolcshoz", form := Wordlist.szemolcs,
      target := Wordlist.szemolcshoz, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(19d)"⟩
      ] },
    { id := "siptartorkenczy2000_sofor_siptartorkenczy2000_soforhoz", form := Wordlist.sofor,
      target := Wordlist.soforhoz, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(20d)"⟩
      ] },
    { id := "siptartorkenczy2000_papir_siptartorkenczy2000_papirhoz", form := Wordlist.papir,
      target := Wordlist.papirhoz, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(21d)"⟩
      ] },
    { id := "siptartorkenczy2000_hid_siptartorkenczy2000_hidhoz", form := Wordlist.hid,
      target := Wordlist.hidhoz, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(22d)"⟩
      ] },
    { id := "siptartorkenczy2000_kodex_siptartorkenczy2000_kodexhez", form := Wordlist.kodex,
      target := Wordlist.kodexhez, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(23d)"⟩
      ] }]
  | .inessive => [
    { id := "siptartorkenczy2000_dzsungel_siptartorkenczy2000_dzsungelban", form := Wordlist.dzsungel,
      target := Wordlist.dzsungelban, relation := .inessive, source := [
        ⟨"siptar-torkenczy-2000", "section 3.2.3.1"⟩
      ] },
    { id := "siptartorkenczy2000_dzsungel_siptartorkenczy2000_dzsungelben", form := Wordlist.dzsungel,
      target := Wordlist.dzsungelben, relation := .inessive, source := [
        ⟨"siptar-torkenczy-2000", "section 3.2.3.1"⟩
      ] }]

/-- Every relation the sources assert between forms, relation by relation. -/
def relations : List (FormRelation Relation (Form Cell)) :=
  [.«1pl», .ablative, .dative, .allative, .inessive].flatMap Relation.rows

/-- The rows of each relation, between the forms' analyses. -/
def Relation.analysisRows : Relation → List (FormRelation Relation Analysis)
  | .«1pl» => [
    { id := "siptartorkenczy2000_haz_siptartorkenczy2000_hazunk", form := Wordlist.haz.analysis,
      target := Wordlist.hazunk.analysis, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(13a)"⟩
      ] },
    { id := "siptartorkenczy2000_tuz_siptartorkenczy2000_tuzunk", form := Wordlist.tuz.analysis,
      target := Wordlist.tuzunk.analysis, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(14a)"⟩
      ] },
    { id := "siptartorkenczy2000_viz_siptartorkenczy2000_vizunk", form := Wordlist.viz.analysis,
      target := Wordlist.vizunk.analysis, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(15a)"⟩
      ] },
    { id := "siptartorkenczy2000_piros_siptartorkenczy2000_pirosunk", form := Wordlist.piros.analysis,
      target := Wordlist.pirosunk.analysis, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(16a)"⟩
      ] },
    { id := "siptartorkenczy2000_nuansz_siptartorkenczy2000_nuanszunk",
      form := Wordlist.nuansz.analysis, target := Wordlist.nuanszunk.analysis, relation := .«1pl»,
      source := [
        ⟨"siptar-torkenczy-2000", "(17a)"⟩
      ] },
    { id := "siptartorkenczy2000_oreg_siptartorkenczy2000_oregunk", form := Wordlist.oreg.analysis,
      target := Wordlist.oregunk.analysis, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(18a)"⟩
      ] },
    { id := "siptartorkenczy2000_szemolcs_siptartorkenczy2000_szemolcsunk",
      form := Wordlist.szemolcs.analysis, target := Wordlist.szemolcsunk.analysis, relation := .«1pl»,
      source := [
        ⟨"siptar-torkenczy-2000", "(19a)"⟩
      ] },
    { id := "siptartorkenczy2000_sofor_siptartorkenczy2000_soforunk", form := Wordlist.sofor.analysis,
      target := Wordlist.soforunk.analysis, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(20a)"⟩
      ] },
    { id := "siptartorkenczy2000_papir_siptartorkenczy2000_papirunk", form := Wordlist.papir.analysis,
      target := Wordlist.papirunk.analysis, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(21a)"⟩
      ] },
    { id := "siptartorkenczy2000_hid_siptartorkenczy2000_hidunk", form := Wordlist.hid.analysis,
      target := Wordlist.hidunk.analysis, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(22a)"⟩
      ] },
    { id := "siptartorkenczy2000_kodex_siptartorkenczy2000_kodexunk", form := Wordlist.kodex.analysis,
      target := Wordlist.kodexunk.analysis, relation := .«1pl», source := [
        ⟨"siptar-torkenczy-2000", "(23a)"⟩
      ] }]
  | .ablative => [
    { id := "siptartorkenczy2000_haz_siptartorkenczy2000_haztol", form := Wordlist.haz.analysis,
      target := Wordlist.haztol.analysis, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(13b)"⟩
      ] },
    { id := "siptartorkenczy2000_tuz_siptartorkenczy2000_tuztol", form := Wordlist.tuz.analysis,
      target := Wordlist.tuztol.analysis, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(14b)"⟩
      ] },
    { id := "siptartorkenczy2000_viz_siptartorkenczy2000_viztol", form := Wordlist.viz.analysis,
      target := Wordlist.viztol.analysis, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(15b)"⟩
      ] },
    { id := "siptartorkenczy2000_piros_siptartorkenczy2000_pirostol", form := Wordlist.piros.analysis,
      target := Wordlist.pirostol.analysis, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(16b)"⟩
      ] },
    { id := "siptartorkenczy2000_nuansz_siptartorkenczy2000_nuansztol",
      form := Wordlist.nuansz.analysis, target := Wordlist.nuansztol.analysis, relation := .ablative,
      source := [
        ⟨"siptar-torkenczy-2000", "(17b)"⟩
      ] },
    { id := "siptartorkenczy2000_oreg_siptartorkenczy2000_oregtol", form := Wordlist.oreg.analysis,
      target := Wordlist.oregtol.analysis, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(18b)"⟩
      ] },
    { id := "siptartorkenczy2000_szemolcs_siptartorkenczy2000_szemolcstol",
      form := Wordlist.szemolcs.analysis, target := Wordlist.szemolcstol.analysis,
      relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(19b)"⟩
      ] },
    { id := "siptartorkenczy2000_sofor_siptartorkenczy2000_sofortol", form := Wordlist.sofor.analysis,
      target := Wordlist.sofortol.analysis, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(20b)"⟩
      ] },
    { id := "siptartorkenczy2000_papir_siptartorkenczy2000_papirtol", form := Wordlist.papir.analysis,
      target := Wordlist.papirtol.analysis, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(21b)"⟩
      ] },
    { id := "siptartorkenczy2000_hid_siptartorkenczy2000_hidtol", form := Wordlist.hid.analysis,
      target := Wordlist.hidtol.analysis, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(22b)"⟩
      ] },
    { id := "siptartorkenczy2000_kodex_siptartorkenczy2000_kodextol", form := Wordlist.kodex.analysis,
      target := Wordlist.kodextol.analysis, relation := .ablative, source := [
        ⟨"siptar-torkenczy-2000", "(23b)"⟩
      ] }]
  | .dative => [
    { id := "siptartorkenczy2000_haz_siptartorkenczy2000_haznak", form := Wordlist.haz.analysis,
      target := Wordlist.haznak.analysis, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(13c)"⟩
      ] },
    { id := "siptartorkenczy2000_tuz_siptartorkenczy2000_tuznek", form := Wordlist.tuz.analysis,
      target := Wordlist.tuznek.analysis, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(14c)"⟩
      ] },
    { id := "siptartorkenczy2000_viz_siptartorkenczy2000_viznek", form := Wordlist.viz.analysis,
      target := Wordlist.viznek.analysis, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(15c)"⟩
      ] },
    { id := "siptartorkenczy2000_piros_siptartorkenczy2000_pirosnak", form := Wordlist.piros.analysis,
      target := Wordlist.pirosnak.analysis, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(16c)"⟩
      ] },
    { id := "siptartorkenczy2000_nuansz_siptartorkenczy2000_nuansznak",
      form := Wordlist.nuansz.analysis, target := Wordlist.nuansznak.analysis, relation := .dative,
      source := [
        ⟨"siptar-torkenczy-2000", "(17c)"⟩
      ] },
    { id := "siptartorkenczy2000_oreg_siptartorkenczy2000_oregnek", form := Wordlist.oreg.analysis,
      target := Wordlist.oregnek.analysis, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(18c)"⟩
      ] },
    { id := "siptartorkenczy2000_szemolcs_siptartorkenczy2000_szemolcsnek",
      form := Wordlist.szemolcs.analysis, target := Wordlist.szemolcsnek.analysis,
      relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(19c)"⟩
      ] },
    { id := "siptartorkenczy2000_sofor_siptartorkenczy2000_sofornek", form := Wordlist.sofor.analysis,
      target := Wordlist.sofornek.analysis, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(20c)"⟩
      ] },
    { id := "siptartorkenczy2000_papir_siptartorkenczy2000_papirnak", form := Wordlist.papir.analysis,
      target := Wordlist.papirnak.analysis, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(21c)"⟩
      ] },
    { id := "siptartorkenczy2000_hid_siptartorkenczy2000_hidnak", form := Wordlist.hid.analysis,
      target := Wordlist.hidnak.analysis, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(22c)"⟩
      ] },
    { id := "siptartorkenczy2000_kodex_siptartorkenczy2000_kodexnek", form := Wordlist.kodex.analysis,
      target := Wordlist.kodexnek.analysis, relation := .dative, source := [
        ⟨"siptar-torkenczy-2000", "(23c)"⟩
      ] }]
  | .allative => [
    { id := "siptartorkenczy2000_haz_siptartorkenczy2000_hazhoz", form := Wordlist.haz.analysis,
      target := Wordlist.hazhoz.analysis, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(13d)"⟩
      ] },
    { id := "siptartorkenczy2000_tuz_siptartorkenczy2000_tuzhoz", form := Wordlist.tuz.analysis,
      target := Wordlist.tuzhoz.analysis, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(14d)"⟩
      ] },
    { id := "siptartorkenczy2000_viz_siptartorkenczy2000_vizhez", form := Wordlist.viz.analysis,
      target := Wordlist.vizhez.analysis, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(15d)"⟩
      ] },
    { id := "siptartorkenczy2000_piros_siptartorkenczy2000_piroshoz", form := Wordlist.piros.analysis,
      target := Wordlist.piroshoz.analysis, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(16d)"⟩
      ] },
    { id := "siptartorkenczy2000_nuansz_siptartorkenczy2000_nuanszhoz",
      form := Wordlist.nuansz.analysis, target := Wordlist.nuanszhoz.analysis, relation := .allative,
      source := [
        ⟨"siptar-torkenczy-2000", "(17d)"⟩
      ] },
    { id := "siptartorkenczy2000_oreg_siptartorkenczy2000_oreghez", form := Wordlist.oreg.analysis,
      target := Wordlist.oreghez.analysis, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(18d)"⟩
      ] },
    { id := "siptartorkenczy2000_szemolcs_siptartorkenczy2000_szemolcshoz",
      form := Wordlist.szemolcs.analysis, target := Wordlist.szemolcshoz.analysis,
      relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(19d)"⟩
      ] },
    { id := "siptartorkenczy2000_sofor_siptartorkenczy2000_soforhoz", form := Wordlist.sofor.analysis,
      target := Wordlist.soforhoz.analysis, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(20d)"⟩
      ] },
    { id := "siptartorkenczy2000_papir_siptartorkenczy2000_papirhoz", form := Wordlist.papir.analysis,
      target := Wordlist.papirhoz.analysis, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(21d)"⟩
      ] },
    { id := "siptartorkenczy2000_hid_siptartorkenczy2000_hidhoz", form := Wordlist.hid.analysis,
      target := Wordlist.hidhoz.analysis, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(22d)"⟩
      ] },
    { id := "siptartorkenczy2000_kodex_siptartorkenczy2000_kodexhez", form := Wordlist.kodex.analysis,
      target := Wordlist.kodexhez.analysis, relation := .allative, source := [
        ⟨"siptar-torkenczy-2000", "(23d)"⟩
      ] }]
  | .inessive => [
    { id := "siptartorkenczy2000_dzsungel_siptartorkenczy2000_dzsungelban",
      form := Wordlist.dzsungel.analysis, target := Wordlist.dzsungelban.analysis,
      relation := .inessive, source := [
        ⟨"siptar-torkenczy-2000", "section 3.2.3.1"⟩
      ] },
    { id := "siptartorkenczy2000_dzsungel_siptartorkenczy2000_dzsungelben",
      form := Wordlist.dzsungel.analysis, target := Wordlist.dzsungelben.analysis,
      relation := .inessive, source := [
        ⟨"siptar-torkenczy-2000", "section 3.2.3.1"⟩
      ] }]

/-- Every relation the sources assert, between the forms' analyses. -/
def analysisRelations : List (FormRelation Relation Analysis) :=
  [.«1pl», .ablative, .dative, .allative, .inessive].flatMap Relation.analysisRows

/-- Every analysis of the data. -/
def analyses : List Analysis := [haz.analysis, tuz.analysis, viz.analysis, piros.analysis,
  nuansz.analysis, oreg.analysis, szemolcs.analysis, sofor.analysis, papir.analysis, hid.analysis,
  kodex.analysis, dzsungel.analysis]

end SiptarTorkenczy2000.Wordlist
