module

public import Linglib.Morphology.Exponence.SupersetRule
public import Linglib.Morphology.Inflection.Paradigm.Basic
public import Linglib.Languages.Slavic.Czech.Nouns
public import Studies.Blake1994
public import Linglib.Data.Wordlist.Caha2009
public import Linglib.Data.Languages
public import Linglib.Morphology.Word.UD
public import Mathlib.Data.Fin.VecNotation

/-!
# Caha (2009): The Nanosyntax of Case

Universal Contiguity says that non-accidental case syncretism targets contiguous regions of a
sequence of cases that is the same in every language: nominative, accusative, genitive, dative,
instrumental, comitative. A paradigm is a function from the places of the sequence to forms, and
it is contiguous when each of its fibres, the places that share a form, is an interval.

Contiguity is what the Superset Principle generates. A lexical entry stores an initial span of
the sequence and spells out every case the span contains, the entry storing least winning; a
paradigm is spelled out in full by such a lexicon with no two entries alike in form exactly when
it is contiguous.

The evidence formalized here is the Slavic declensions of chapter 8, each a column of one of the
tables, read along the Slavic sequence, which has the prepositional between the genitive and the
dative. Of the 103 columns, 88 are contiguous, and so generated. Fifteen are not. Thirteen of
them have a syncretism that the dissertation accounts for as a phonological conflation of
distinct underlying endings or as an accidental homophony of distinct entries. One is a variant
of a Ukrainian paradigm whose status it leaves open, and one is the Slovene 'lady', whose
accusative and instrumental coincide.

A conflation is a map on endings that is not injective. The Czech adjectival endings are the
pronominal endings with the initial vowel lengthened, and lengthening merges the prepositional
and the instrumental of the masculine and neuter singular, and the accusative and the
instrumental of the feminine. The adjectival paradigms with those syncretisms are the images
under lengthening of pronominal paradigms that are contiguous, and the possessive, which takes
the same endings without lengthening, keeps the two cases apart. Likewise an underlying *-y* is
*-i* after a soft consonant, which makes the instrumental plural of a soft-stem masculine the
same as its nominative plural; after a hard stem the two differ, and in the tables an
instrumental plural in *-i* is found only after a soft stem.

The summary of the Czech syncretisms calls non-accidental exactly the syncretisms of adjacent
cases. The literary Czech noun paradigms of the tables are forms that the declension of the
Czech language file gives its nouns.

## Main definitions

* `sequence`, `slavicCase`: the Case sequence and the Slavic sequence
* `form`: a paradigm's forms along the Slavic sequence, read from `Data/Wordlist/Caha2009`
* `accounts`, `analyses`: the account of each paradigm with an offending syncretism, and the
  underlying endings of those the dissertation analyses
* `lengthen`: the lengthening of an ending's initial vowel
* `Declines`: a noun of the Czech language file declining a paradigm of the tables at a place

## Implementation notes

* Two cells are syncretic when their forms are identical, whatever the tables shade.
* The dissertation gives the Slavic sequence language by language, and for Serbian it leaves the
  order of the prepositional and the dative open, the two being always syncretic there. One
  order is used for every language.
* The data records the segmentation each table prints, and a cell has the number and gender that
  the column's heading states. Where the tables decline a word in two ways, the second
  paradigm's identifier ends in `_2`.

## TODO

* Two conflations are recorded by their underlying endings and not derived: the Slovene
  instrumental under tone and the Ukrainian vowel after a soft consonant. Each wants the rule
  stated as the Czech ones are.
* The accusative–instrumental syncretism of feminine singulars is accounted for as an accidental
  homophony on the paradigm of 'this'; whether the account is meant to cover 'lady' as well is
  not settled by the text, and the paradigm is listed without an account.

## References

* [caha-2009]
* [blake-1994]
* [short-1993-czech]
* [komarek-etal-1986]
-/

@[expose] public section

namespace Caha2009

open CLDF.Wordlist (Paradigm)
open Wordlist

/-! ### The Case sequence -/

/-- `sequence` is the Case sequence (10b): nominative, accusative, genitive, dative,
instrumental, comitative. -/
def sequence : Fin 6 → Case := ![.nom, .acc, .gen, .dat, .inst, .com]

-- (48)
theorem exists_position_lt {i j : Fin 6} (h : i < j) :
    ∃ p q, Blake1994.position (sequence i) = some p ∧ Blake1994.position (sequence j) = some q ∧
      p < q := by
  revert i j; decide

/-! ### The Slavic tables

Caha's paradigms are the columns of the tables of chapter 8, read from `Data/Wordlist/Caha2009`
with the segmentation and the locator each table prints. A paradigm's form at a place of the
Slavic sequence is its form in the cell of that case. -/

/-- `slavicCase i` is the case at the place `i` of the Slavic sequence, (6) for Russian and (13)
for Slovene: nominative, accusative, genitive, prepositional, dative, instrumental, the
prepositional as the locative. -/
def slavicCase : Fin 6 → Case := ![.nom, .acc, .gen, .loc, .dat, .inst]

/-- The row of the paradigm `p` at the place `i` of the Slavic sequence, the one in a cell of
that case. -/
def row (p : Paradigm Wordlist.Cell) (i : Fin 6) : Option (CLDF.Wordlist.Form Wordlist.Cell) :=
  p.forms.find? (Word.Features.ofUD ·.cell.features .case = ↑(slavicCase i))

/-- `form p i` is the form the paradigm `p` gives the case at the place `i` of the Slavic
sequence. -/
def form (p : Paradigm Wordlist.Cell) : Morphology.Paradigm 6 String := fun i ↦
  ((row p i).map (·.form)).getD ""

/-- `ending p i` is the ending that the table segments off the form of `p` at the place `i`, its
morphs after the first, none where the form is printed whole. -/
def ending (p : Paradigm Wordlist.Cell) : Morphology.Paradigm 6 (List String) := fun i ↦
  ((row p i).map (·.morphs.tail)).getD []

/-- `stem p i` is the stem that the table segments off the form of `p` at the place `i`, its first
morph. -/
def stem (p : Paradigm Wordlist.Cell) : Morphology.Paradigm 6 String := fun i ↦
  ((row p i).bind (·.morphs.head?)).getD ""

-- every paradigm of the tables has a row at each place of the sequence
theorem isSome_row : ∀ p ∈ Wordlist.paradigms, ∀ i, (row p i).isSome := by
  decide +kernel

/-- `number p` is the number of the paradigm's cells. -/
def number (p : Paradigm Wordlist.Cell) : Option Number :=
  p.forms.head?.bind fun f ↦ Word.Features.ofUD f.cell.features .number

/-! ### Contiguity -/

/-- An offending syncretism is accounted for as a phonological conflation of distinct forms or as
an accidental homophony of distinct lexical entries. -/
inductive Account
  | conflation
  | accidental
  deriving DecidableEq, Repr

/-- `accounts` pairs each paradigm that has an account with the account. -/
def accounts : List (Paradigm Wordlist.Cell × Account) :=
  [(slv_ta_n.paradigm, .conflation), (slv_potnik_pl.paradigm, .conflation),
    (slv_ta_f.paradigm, .accidental), (ukr_bezkrajij_msg_2.paradigm, .conflation),
    (ces_ulice_sg.paradigm, .accidental), (ces_muz_pl.paradigm, .conflation),
    (ces_dobry_fsg.paradigm, .conflation), (ces_vetsi_msg.paradigm, .conflation),
    (ces_vetsi_nsg.paradigm, .conflation), (ces_vul_pl.paradigm, .conflation),
    (ces_hoch_pl.paradigm, .conflation), (ces_hoch_pl_2.paradigm, .conflation),
    (ces_kluk_pl.paradigm, .conflation)]

/-- `offenders` lists the paradigms with an account, the Ukrainian variant of 'region' whose
status is left open (70), and the Slovene 'lady' of (16), whose accusative and instrumental are
both *gospó*. -/
def offenders : List (Paradigm Wordlist.Cell) :=
  accounts.map Prod.fst ++ [ukr_kraj_sg_2.paradigm, slv_gospa_sg.paradigm]

/-- A paradigm of the tables is not contiguous exactly when it is an offender. -/
theorem not_isContiguous_iff :
    ∀ p ∈ Wordlist.paradigms, ¬ IsContiguous (form p) ↔ p ∈ offenders := by
  decide +kernel

/-- Every paradigm of the tables but the offenders is spelled out in full by a lexicon of entries
that each store an initial span of the sequence, no two with the same form: the Superset
Principle generates the contiguous paradigms, and only those. -/
theorem generable_form {p : Paradigm Wordlist.Cell} (hp : p ∈ Wordlist.paradigms)
    (h : p ∉ offenders) : Morphology.SupersetRule.Generable (form p) :=
  (Morphology.SupersetRule.isContiguous_iff_generable _).1 <|
    not_not.1 fun hc ↦ h ((not_isContiguous_iff p hp).1 hc)

theorem not_generable_form {p : Paradigm Wordlist.Cell} (hp : p ∈ Wordlist.paradigms)
    (h : p ∈ offenders) : ¬ Morphology.SupersetRule.Generable (form p) :=
  fun hg ↦ (not_isContiguous_iff p hp).2 h
    ((Morphology.SupersetRule.isContiguous_iff_generable _).2 hg)

/-- `analyses` pairs a paradigm with the underlying ending or lexical index given for each cell,
or `""`: the indexed endings of 'street' (40), the underlying ending of (19), and
those of the Ukrainian soft adjective, set against the hard one of (72). The adjectival
paradigms are derived below and not listed. -/
def analyses : List (Paradigm Wordlist.Cell × Morphology.Paradigm 6 String) :=
  [(ces_ulice_sg.paradigm, !["e1", "i1", "e2", "i2", "i2", "í"]),
    (slv_ta_n.paradigm, !["", "", "", "", "", "îm"]),
    (ukr_bezkrajij_msg_2.paradigm, !["", "", "", "im", "", "ım"])]

theorem isContiguous_analysis :
    ∀ a ∈ analyses, a.1 ∈ offenders ∧ IsContiguous fun i ↦ (form a.1 i, a.2 i) := by
  decide +kernel

/-! ### Adjectival lengthening

The adjectival inflection of Czech is the pronominal ending with its initial vowel lengthened,
(59). Lengthening is not injective: it sends the prepositional *-em* and the instrumental *-ím*
of the pronominal declension to one ending, and the accusative *-u* and the instrumental *-ou*
of the feminine to one. The adjectival paradigms with a syncretism of non-adjacent cases are
images under lengthening of pronominal paradigms that have none. -/

/-- `lengthen e` is the ending `e` with its initial vowel lengthened: *a* to *á*, *u* to *ou*, and
*e* and *i* to *í*, the lengthening of *e* being accompanied by raising. A long vowel is
unchanged. -/
def lengthen (e : String) : String :=
  match e.toList with
  | 'a' :: r => String.ofList ('á' :: r)
  | 'e' :: r => String.ofList ('í' :: r)
  | 'i' :: r => String.ofList ('í' :: r)
  | 'u' :: r => String.ofList ('o' :: 'u' :: r)
  | _ => e

/-- An ending with the initial vowel of its first morph lengthened. -/
def lengthenEnding : List String → List String
  | [] => []
  | e :: r => lengthen e :: r

/-- The endings of the neuter comparative are the lengthened endings of 'it' (58), those of the
feminine 'good' the lengthened endings of 'that' (note 26), and those of the neuter plural
comparative the lengthened endings of 'they' (63), (64), outside the nominative, where the
pronouns are suppletive. -/
theorem ending_eq_lengthen :
    (∀ i, i ≠ 0 → ending ces_vetsi_nsg.paradigm i = lengthenEnding (ending ces_ono.paradigm i)) ∧
      (∀ i, ending ces_dobry_fsg.paradigm i = lengthenEnding (ending ces_ta.paradigm i)) ∧
      ∀ i, i ≠ 0 →
        ending ces_vetsi_npl.paradigm i = lengthenEnding (ending ces_ona_npl.paradigm i) := by
  decide +kernel

-- the pronominal paradigms are contiguous, and lengthening merges two of their endings
theorem isContiguous_pronominal :
    IsContiguous (form ces_ono.paradigm) ∧ IsContiguous (form ces_ta.paradigm) ∧
      IsContiguous (form ces_ona_npl.paradigm) := by
  decide +kernel

theorem lengthen_conflates :
    lengthen "em" = lengthen "ím" ∧ lengthen "u" = lengthen "ou" := by
  decide +kernel

-- (62): the possessive takes the pronominal endings without lengthening, and its prepositional
-- and instrumental differ
theorem ending_nase :
    (∀ i, i ≠ 0 → ending ces_nase_nsg.paradigm i = ending ces_ono.paradigm i) ∧
      ending ces_nase_nsg.paradigm 3 ≠ ending ces_nase_nsg.paradigm 5 := by
  decide +kernel

/-! ### The Czech *y* after a soft consonant

An underlying *-y* is *-i* after a soft consonant. The process is seen where one declension has
stems of both kinds, (31), and it makes the instrumental plural *-y* of the masculines the same
as the nominative plural *-i* after a soft stem, (32). The two endings stay apart after a hard
stem, (35), and the instrumental plural in *-i* is found only after a soft one, (33). -/

/-- The soft consonants, after which *y* is *i*. -/
def softConsonants : List Char := ['ž', 'š', 'č', 'ř', 'c', 'j', 'ď', 'ť', 'ň']

/-- A stem is soft when it ends in a soft consonant. -/
def IsSoft (stem : String) : Prop :=
  match stem.toList.getLast? with
  | some c => c ∈ softConsonants
  | none => False

instance : DecidablePred IsSoft := fun stem ↦ by
  unfold IsSoft; split <;> infer_instance

/-- `soften stem e` is the ending `e` after `stem`: an initial *y* is *i* after a soft stem. -/
def soften (stem : String) : List String → List String
  | [] => []
  | e :: r =>
    (if IsSoft stem then
      match e.toList with
      | 'y' :: t => String.ofList ('i' :: t)
      | _ => e
    else e) :: r

/-- The endings of *Míša* are those of *vila* after its soft stem, (31), and the instrumental
plural of *muž* and of *stroj* is that of *vůl* after theirs, (32), (36). -/
theorem ending_eq_soften :
    (∀ i, ending ces_misa_sg.paradigm i =
        soften (stem ces_misa_sg.paradigm i) (ending ces_vila_sg.paradigm i)) ∧
      ∀ p ∈ [ces_muz_pl.paradigm, ces_stroj_pl.paradigm],
        ending p 5 = soften (stem p 5) (ending ces_vul_pl.paradigm 5) := by
  decide +kernel

-- after a soft stem the nominative and instrumental plural endings fall together, and after a
-- hard one they do not
theorem soften_conflates :
    soften "muž" ["y"] = soften "muž" ["i"] ∧ soften "vol" ["y"] ≠ soften "vol" ["i"] := by
  decide +kernel

-- the paradigm of *muž* with the instrumental plural of *vůl* is contiguous
theorem isContiguous_muz_underlying :
    IsContiguous
      (Function.update (ending ces_muz_pl.paradigm) 5 (ending ces_vul_pl.paradigm 5)) := by
  decide +kernel

-- (33): in the Czech plural paradigms of the tables, an instrumental in *-i* follows a soft stem
theorem isSoft_of_ins_i :
    ∀ p ∈ Wordlist.paradigms, p.lexeme.languageId = .czech → number p = some .plural →
      ending p 5 = ["i"] → IsSoft (stem p 5) := by
  decide +kernel

-- (34): a nominative plural in *-i* follows a stem that is not soft
theorem nom_i_not_isSoft :
    ending ces_vul_pl.paradigm 0 = ["i"] ∧ ¬ IsSoft (stem ces_vul_pl.paradigm 0) := by
  decide +kernel

/-! ### The silent marker of the instrumental plural

The Czech plural marks the prepositional, the dative and the instrumental analytically, with a
marker after a vowel, (51). The instrumental plural in *-y* is analysed the same way, as the
accusative *-y* and a silent marker, (52). Pronunciation drops the silent marker, so the two
cells sound alike while their endings differ. -/

/-- The pronunciation of an ending leaves out its silent morphs. -/
def pronounce (e : List String) : List String := e.filter (· ≠ "ø")

/-- In the analysed paradigm of *hoch* the instrumental ending is the accusative ending and the
silent marker, the two are pronounced alike, the paradigm of endings is contiguous, and its
forms are those of the paradigm as (35) prints it. -/
theorem ending_hoch :
    ending ces_hoch_pl_2.paradigm 5 = ending ces_hoch_pl_2.paradigm 1 ++ ["ø"] ∧
      pronounce (ending ces_hoch_pl_2.paradigm 5) = pronounce (ending ces_hoch_pl_2.paradigm 1) ∧
      IsContiguous (ending ces_hoch_pl_2.paradigm) ∧
      form ces_hoch_pl_2.paradigm = form ces_hoch_pl.paradigm := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, funext fun i ↦ ?_⟩
  revert i; decide +kernel

-- (51), (52): the instrumental of each analysed plural paradigm has a marker after its vowel
theorem length_ending_ins :
    ∀ p ∈ [ces_zena_pl.paradigm, ces_pisen_pl.paradigm, ces_dobry_mpl.paradigm,
      ces_hoch_pl_2.paradigm], (ending p 5).length = 2 := by
  decide +kernel

/-! ### The Czech syncretisms -/

/-- `czechCase i` is the Czech case at the place `i` of the Slavic sequence. -/
def czechCase : Fin 6 → _root_.Czech.Case := ![.nom, .acc, .gen, .loc, .dat, .inst]

/-- `Adjacent c d` holds when `d` follows `c` in the Slavic sequence. -/
def Adjacent (c d : _root_.Czech.Case) : Prop :=
  ∃ i : Fin 5, czechCase i.castSucc = c ∧ czechCase i.succ = d

instance (c d : _root_.Czech.Case) : Decidable (Adjacent c d) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- `table67` is the summary of the Czech syncretisms (67), each with its account, `none` for
the non-accidental ones. -/
def table67 : List (_root_.Czech.Case × _root_.Czech.Case × Option Account) :=
  [(.nom, .acc, none), (.nom, .gen, some .accidental), (.nom, .inst, some .conflation),
    (.acc, .gen, none), (.acc, .loc, some .accidental), (.acc, .inst, some .conflation),
    (.gen, .loc, none), (.loc, .dat, none), (.loc, .inst, some .conflation), (.dat, .inst, none)]

-- (67)
theorem isNone_iff_adjacent : ∀ r ∈ table67, r.2.2 = none ↔ Adjacent r.1 r.2.1 := by
  decide

/-! ### Caha's Czech nouns and Short's declensions

Caha's Czech noun paradigms are those of the language file's declension classes, the classes of
[short-1993-czech]'s tables with the stem conditions of [komarek-etal-1986]: each form of the
literary paradigms is one of the forms the language file gives the noun. The plural of *kluk* 'boy'
depends on the stem conditions, since the tables alone would give *kluki* and *klukech* where Caha
has *kluci* and *klucích*. Caha's *hradu* and *městu* are the locative singular in *-u* that Short
describes beside the tables' *-ě* for the hard inanimates (p. 466) and the neuters (p. 467), and
his colloquial paradigms depart from the literary declension in the locative and the
instrumental. -/

/-- A noun of the language file declines a paradigm of the tables at a place of the sequence when
the paradigm's form there is one of the forms by which the Czech declension realizes the noun in
that case and the paradigm's number. -/
def Declines (n : _root_.Czech.Noun) (p : Paradigm Wordlist.Cell) (i : Fin 6) : Prop :=
  ∃ m ∈ number p, ∃ h : m ∈ _root_.Czech.Declension.numbers,
    _root_.Czech.Declension.segments (form p i) ∈
      _root_.Czech.declension.realize n (czechCase i, ⟨_, h⟩)

instance (n : _root_.Czech.Noun) (p : Paradigm Wordlist.Cell) (i : Fin 6) :
    Decidable (Declines n p i) :=
  inferInstanceAs (Decidable (∃ m ∈ number p, _))

/-- The literary paradigms of the tables that decline nouns of the language file, with the nouns. -/
def czechNouns : List (Paradigm Wordlist.Cell × _root_.Czech.Noun) :=
  [(ces_muz_sg.paradigm, _root_.Czech.muz), (ces_muz_pl.paradigm, _root_.Czech.muz),
    (ces_stroj_sg.paradigm, _root_.Czech.stroj), (ces_stroj_pl.paradigm, _root_.Czech.stroj),
    (ces_kost_sg.paradigm, _root_.Czech.kost), (ces_kost_pl.paradigm, _root_.Czech.kost),
    (ces_zena_sg.paradigm, _root_.Czech.zena), (ces_zena_pl.paradigm, _root_.Czech.zena),
    (ces_kluk_pl.paradigm, _root_.Czech.kluk)]

theorem declines_czechNouns : ∀ x ∈ czechNouns, ∀ i, Declines x.2 x.1 i := by
  decide +kernel

theorem kluk_pl_not_mem_table :
    _root_.Czech.Declension.segments (form ces_kluk_pl.paradigm 0) ∉
        (_root_.Czech.Declension.Class.chlap.endings (.of .nom .plural)).map
          (_root_.Czech.kluk.stem ++ ·) ∧
      _root_.Czech.Declension.segments (form ces_kluk_pl.paradigm 3) ∉
        (_root_.Czech.Declension.Class.chlap.endings (.of .loc .plural)).map
          (_root_.Czech.kluk.stem ++ ·) := by
  decide +kernel

theorem declines_hrad_mesto_iff (i : Fin 6) :
    (Declines _root_.Czech.hrad ces_hrad_sg.paradigm i ↔ czechCase i ≠ .loc) ∧
      (Declines _root_.Czech.mesto ces_mesto_sg.paradigm i ↔ czechCase i ≠ .loc) := by
  revert i; decide +kernel

theorem declines_colloquial_iff (i : Fin 6) :
    (Declines _root_.Czech.kluk ces_kluk_pl_colloquial.paradigm i ↔
        czechCase i ≠ .loc ∧ czechCase i ≠ .inst) ∧
      (Declines _root_.Czech.muz ces_muz_pl_colloquial.paradigm i ↔ czechCase i ≠ .inst) := by
  revert i; decide +kernel

end Caha2009
