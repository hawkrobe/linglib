module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Karlsson2017`: word forms

Auto-generated from `Linglib/Data/Wordlist/Karlsson2017.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Karlsson2017.Wordlist`.
-/

@[expose] public section

namespace Karlsson2017.Wordlist

open CLDF.Wordlist

/-- The values of `Possessor` the source distinguishes. -/
inductive Possessor where
  /-- The possessive suffix of the 1st person singular, `1sg` in the source. -/
  | sg1
  /-- The possessive suffix of the 2nd person singular, `2sg` in the source. -/
  | sg2
  /-- The possessive suffix of the 3rd person singular, `3sg` in the source. -/
  | sg3
  /-- The possessive suffix of the 1st person plural, `1pl` in the source. -/
  | pl1
  /-- The possessive suffix of the 2nd person plural, `2pl` in the source. -/
  | pl2
  /-- The possessive suffix of the 3rd person plural, `3pl` in the source. -/
  | pl3
  deriving DecidableEq, Repr

/-- The values of `Infinitive` the source distinguishes. -/
inductive Infinitive where
  /-- The first infinitive, in -A, `a` in the source. -/
  | a
  /-- The second infinitive, in -e, `e` in the source. -/
  | e
  /-- The third infinitive, in -mA, `ma` in the source. -/
  | ma
  deriving DecidableEq, Repr

/-- The values of `Clitic` the source distinguishes. -/
inductive Clitic where
  /-- The interrogative clitic, `kO` in the source. -/
  | kO
  /-- The additive clitic, `kin` in the source. -/
  | kin
  /-- The clitic of familiarity, `hAn` in the source. -/
  | hAn
  /-- The negative-polarity clitic, `kAAn` in the source. -/
  | kAAn
  deriving DecidableEq, Repr

/-- The features of a cell: its Universal Dependencies features and the features UD lacks. -/
structure Features extends UD.MorphFeatures where
  /-- The `Possessor` feature. -/
  possessor : Flat Possessor := ⊥
  /-- The `Infinitive` feature. -/
  infinitive : Flat Infinitive := ⊥
  /-- The `Clitic` feature. -/
  clitic : Flat Clitic := ⊥
  deriving DecidableEq, Repr

/-- The cells of the source's tables. -/
inductive Cell where
  /-- The nom cell, `Case=Nom`. -/
  | nom
  /-- The gen cell, `Case=Gen`. -/
  | gen
  /-- The acc cell, `Case=Acc`. -/
  | acc
  /-- The acc plural cell, `Case=Acc|Number=Plur`. -/
  | acc_pl
  /-- The part cell, `Case=Par`. -/
  | part
  /-- The ine cell, `Case=Ine`. -/
  | ine
  /-- The ela cell, `Case=Ela`. -/
  | ela
  /-- The ill cell, `Case=Ill`. -/
  | ill
  /-- The ade cell, `Case=Ade`. -/
  | ade
  /-- The abl cell, `Case=Abl`. -/
  | abl
  /-- The all cell, `Case=All`. -/
  | allat
  /-- The ess cell, `Case=Ess`. -/
  | ess
  /-- The transl cell, `Case=Tra`. -/
  | transl
  /-- The com 1sg possessor cell, `Case=Com|Possessor=1sg`. -/
  | com_px1sg
  /-- The abess cell, `Case=Abe`. -/
  | abess
  /-- The inst cell, `Case=Ins`. -/
  | inst
  /-- The nom 1sg possessor cell, `Case=Nom|Possessor=1sg`. -/
  | nom_px1sg
  /-- The nom 2sg possessor cell, `Case=Nom|Possessor=2sg`. -/
  | nom_px2sg
  /-- The nom 3sg possessor cell, `Case=Nom|Possessor=3sg`. -/
  | nom_px3sg
  /-- The ela 1sg possessor cell, `Case=Ela|Possessor=1sg`. -/
  | ela_px1sg
  /-- The all 2sg possessor cell, `Case=All|Possessor=2sg`. -/
  | allat_px2sg
  /-- The ine 1sg possessor cell, `Case=Ine|Possessor=1sg`. -/
  | ine_px1sg
  /-- The ill 2sg possessor cell, `Case=Ill|Possessor=2sg`. -/
  | ill_px2sg
  /-- The nom a-infinitive cell, `Case=Nom|VerbForm=Inf|Infinitive=a`. -/
  | nom_infa
  /-- The transl a-infinitive 1pl possessor cell,
  `Case=Tra|VerbForm=Inf|Infinitive=a|Possessor=1pl`. -/
  | transl_infa_px1pl
  /-- The ine e-infinitive 1sg possessor cell, `Case=Ine|VerbForm=Inf|Infinitive=e|Possessor=1sg`.
  -/
  | ine_infe_px1sg
  /-- The ine e-infinitive 1pl possessor cell, `Case=Ine|VerbForm=Inf|Infinitive=e|Possessor=1pl`.
  -/
  | ine_infe_px1pl
  /-- The inst e-infinitive cell, `Case=Ins|VerbForm=Inf|Infinitive=e`. -/
  | inst_infe
  /-- The ade ma-infinitive cell, `Case=Ade|VerbForm=Inf|Infinitive=ma`. -/
  | ade_infma
  /-- The abess ma-infinitive cell, `Case=Abe|VerbForm=Inf|Infinitive=ma`. -/
  | abess_infma
  /-- The ill ma-infinitive cell, `Case=Ill|VerbForm=Inf|Infinitive=ma`. -/
  | ill_infma
  /-- The transl a-infinitive 2sg possessor cell,
  `Case=Tra|VerbForm=Inf|Infinitive=a|Possessor=2sg`. -/
  | transl_infa_px2sg
  /-- The ade 1sg possessor cell, `Case=Ade|Possessor=1sg`. -/
  | ade_px1sg
  /-- The ela 2sg possessor cell, `Case=Ela|Possessor=2sg`. -/
  | ela_px2sg
  /-- The ill 1sg possessor cell, `Case=Ill|Possessor=1sg`. -/
  | ill_px1sg
  /-- The nom 1pl possessor cell, `Case=Nom|Possessor=1pl`. -/
  | nom_px1pl
  /-- The nom 2pl possessor cell, `Case=Nom|Possessor=2pl`. -/
  | nom_px2pl
  /-- The nom 3pl possessor cell, `Case=Nom|Possessor=3pl`. -/
  | nom_px3pl
  /-- The part 3sg possessor cell, `Case=Par|Possessor=3sg`. -/
  | part_px3sg
  /-- The ess 3pl possessor cell, `Case=Ess|Possessor=3pl`. -/
  | ess_px3pl
  /-- The transl a-infinitive 3sg possessor cell,
  `Case=Tra|VerbForm=Inf|Infinitive=a|Possessor=3sg`. -/
  | transl_infa_px3sg
  /-- The ine 3pl possessor cell, `Case=Ine|Possessor=3pl`. -/
  | ine_px3pl
  /-- The ade 3sg possessor cell, `Case=Ade|Possessor=3sg`. -/
  | ade_px3sg
  /-- The all 3pl possessor cell, `Case=All|Possessor=3pl`. -/
  | allat_px3pl
  /-- The abl 3sg possessor cell, `Case=Abl|Possessor=3sg`. -/
  | abl_px3sg
  /-- The ill 3pl possessor cell, `Case=Ill|Possessor=3pl`. -/
  | ill_px3pl
  /-- The transl a-infinitive 1sg possessor cell,
  `Case=Tra|VerbForm=Inf|Infinitive=a|Possessor=1sg`. -/
  | transl_infa_px1sg
  /-- The transl a-infinitive 2pl possessor cell,
  `Case=Tra|VerbForm=Inf|Infinitive=a|Possessor=2pl`. -/
  | transl_infa_px2pl
  /-- The ine ma-infinitive cell, `Case=Ine|VerbForm=Inf|Infinitive=ma`. -/
  | ine_infma
  /-- The ela ma-infinitive cell, `Case=Ela|VerbForm=Inf|Infinitive=ma`. -/
  | ela_infma
  /-- The inst ma-infinitive cell, `Case=Ins|VerbForm=Inf|Infinitive=ma`. -/
  | inst_infma
  /-- The nom plural cell, `Case=Nom|Number=Plur`. -/
  | nom_pl
  /-- The nom -kin cell, `Case=Nom|Clitic=kin`. -/
  | nom_kin
  /-- The ela plural cell, `Case=Ela|Number=Plur`. -/
  | ela_pl
  /-- The ine -hAn cell, `Case=Ine|Clitic=hAn`. -/
  | ine_han
  /-- The nom plural -kin cell, `Case=Nom|Number=Plur|Clitic=kin`. -/
  | nom_pl_kin
  /-- The ine 2sg possessor -kO cell, `Case=Ine|Possessor=2sg|Clitic=kO`. -/
  | ine_px2sg_ko
  /-- The ine plural 1pl possessor cell, `Case=Ine|Number=Plur|Possessor=1pl`. -/
  | ine_pl_px1pl
  /-- The ela plural -kAAn cell, `Case=Ela|Number=Plur|Clitic=kAAn`. -/
  | ela_pl_kaan
  /-- The ine plural 2pl possessor -kin cell, `Case=Ine|Number=Plur|Possessor=2pl|Clitic=kin`. -/
  | ine_pl_px2pl_kin
  /-- The abl -kO cell, `Case=Abl|Clitic=kO`. -/
  | abl_ko
  /-- The nom plural -kO cell, `Case=Nom|Number=Plur|Clitic=kO`. -/
  | nom_pl_ko
  /-- The gen -hAn cell, `Case=Gen|Clitic=hAn`. -/
  | gen_han
  /-- The nom 3sg possessor -kO cell, `Case=Nom|Possessor=3sg|Clitic=kO`. -/
  | nom_px3sg_ko
  /-- The ade plural 1pl possessor cell, `Case=Ade|Number=Plur|Possessor=1pl`. -/
  | ade_pl_px1pl
  /-- The ine plural 1pl possessor -hAn cell, `Case=Ine|Number=Plur|Possessor=1pl|Clitic=hAn`. -/
  | ine_pl_px1pl_han
  /-- The ill ma-infinitive -kO cell, `Case=Ill|VerbForm=Inf|Infinitive=ma|Clitic=kO`. -/
  | ill_infma_ko
  /-- The ade ma-infinitive -kin cell, `Case=Ade|VerbForm=Inf|Infinitive=ma|Clitic=kin`. -/
  | ade_infma_kin
  /-- The abess ma-infinitive -kAAn cell, `Case=Abe|VerbForm=Inf|Infinitive=ma|Clitic=kAAn`. -/
  | abess_infma_kaan
  /-- The transl a-infinitive 3sg possessor -hAn cell,
  `Case=Tra|VerbForm=Inf|Infinitive=a|Possessor=3sg|Clitic=hAn`. -/
  | transl_infa_px3sg_han
  /-- The part 1pl possessor cell, `Case=Par|Possessor=1pl`. -/
  | part_px1pl
  /-- The nom 2pl possessor -kin cell, `Case=Nom|Possessor=2pl|Clitic=kin`. -/
  | nom_px2pl_kin
  /-- The abl 1sg possessor -hAn cell, `Case=Abl|Possessor=1sg|Clitic=hAn`. -/
  | abl_px1sg_han
  /-- The all 2sg possessor -kO cell, `Case=All|Possessor=2sg|Clitic=kO`. -/
  | allat_px2sg_ko
  /-- The ill 1pl possessor cell, `Case=Ill|Possessor=1pl`. -/
  | ill_px1pl
  /-- The part plural 3sg possessor cell, `Case=Par|Number=Plur|Possessor=3sg`. -/
  | part_pl_px3sg
  /-- The ill 3sg possessor cell, `Case=Ill|Possessor=3sg`. -/
  | ill_px3sg
  /-- The ill plural 3sg possessor cell, `Case=Ill|Number=Plur|Possessor=3sg`. -/
  | ill_pl_px3sg
  /-- The ine plural cell, `Case=Ine|Number=Plur`. -/
  | ine_pl
  /-- The ill plural cell, `Case=Ill|Number=Plur`. -/
  | ill_pl
  /-- The ess plural cell, `Case=Ess|Number=Plur`. -/
  | ess_pl
  /-- The all plural cell, `Case=All|Number=Plur`. -/
  | allat_pl
  /-- The transl plural cell, `Case=Tra|Number=Plur`. -/
  | transl_pl
  /-- The part plural cell, `Case=Par|Number=Plur`. -/
  | part_pl
  /-- The gen plural cell, `Case=Gen|Number=Plur`. -/
  | gen_pl
  /-- The gen plural 3sg possessor cell, `Case=Gen|Number=Plur|Possessor=3sg`. -/
  | gen_pl_px3sg
  deriving DecidableEq, Repr, Fintype

/-- The features of each cell. -/
def Cell.features : Cell → Features
  | .nom => { case := ↑UD.Case.Nom }
  | .gen => { case := ↑UD.Case.Gen }
  | .acc => { case := ↑UD.Case.Acc }
  | .acc_pl => { case := ↑UD.Case.Acc, number := ↑UD.Number.Plur }
  | .part => { case := ↑UD.Case.Par }
  | .ine => { case := ↑UD.Case.Ine }
  | .ela => { case := ↑UD.Case.Ela }
  | .ill => { case := ↑UD.Case.Ill }
  | .ade => { case := ↑UD.Case.Ade }
  | .abl => { case := ↑UD.Case.Abl }
  | .allat => { case := ↑UD.Case.All }
  | .ess => { case := ↑UD.Case.Ess }
  | .transl => { case := ↑UD.Case.Tra }
  | .com_px1sg => { case := ↑UD.Case.Com, possessor := ↑Possessor.sg1 }
  | .abess => { case := ↑UD.Case.Abe }
  | .inst => { case := ↑UD.Case.Ins }
  | .nom_px1sg => { case := ↑UD.Case.Nom, possessor := ↑Possessor.sg1 }
  | .nom_px2sg => { case := ↑UD.Case.Nom, possessor := ↑Possessor.sg2 }
  | .nom_px3sg => { case := ↑UD.Case.Nom, possessor := ↑Possessor.sg3 }
  | .ela_px1sg => { case := ↑UD.Case.Ela, possessor := ↑Possessor.sg1 }
  | .allat_px2sg => { case := ↑UD.Case.All, possessor := ↑Possessor.sg2 }
  | .ine_px1sg => { case := ↑UD.Case.Ine, possessor := ↑Possessor.sg1 }
  | .ill_px2sg => { case := ↑UD.Case.Ill, possessor := ↑Possessor.sg2 }
  | .nom_infa => { case := ↑UD.Case.Nom, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.a }
  | .transl_infa_px1pl =>
    { case := ↑UD.Case.Tra, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.a,
      possessor := ↑Possessor.pl1 }
  | .ine_infe_px1sg =>
    { case := ↑UD.Case.Ine, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.e,
      possessor := ↑Possessor.sg1 }
  | .ine_infe_px1pl =>
    { case := ↑UD.Case.Ine, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.e,
      possessor := ↑Possessor.pl1 }
  | .inst_infe =>
    { case := ↑UD.Case.Ins, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.e }
  | .ade_infma =>
    { case := ↑UD.Case.Ade, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.ma }
  | .abess_infma =>
    { case := ↑UD.Case.Abe, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.ma }
  | .ill_infma =>
    { case := ↑UD.Case.Ill, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.ma }
  | .transl_infa_px2sg =>
    { case := ↑UD.Case.Tra, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.a,
      possessor := ↑Possessor.sg2 }
  | .ade_px1sg => { case := ↑UD.Case.Ade, possessor := ↑Possessor.sg1 }
  | .ela_px2sg => { case := ↑UD.Case.Ela, possessor := ↑Possessor.sg2 }
  | .ill_px1sg => { case := ↑UD.Case.Ill, possessor := ↑Possessor.sg1 }
  | .nom_px1pl => { case := ↑UD.Case.Nom, possessor := ↑Possessor.pl1 }
  | .nom_px2pl => { case := ↑UD.Case.Nom, possessor := ↑Possessor.pl2 }
  | .nom_px3pl => { case := ↑UD.Case.Nom, possessor := ↑Possessor.pl3 }
  | .part_px3sg => { case := ↑UD.Case.Par, possessor := ↑Possessor.sg3 }
  | .ess_px3pl => { case := ↑UD.Case.Ess, possessor := ↑Possessor.pl3 }
  | .transl_infa_px3sg =>
    { case := ↑UD.Case.Tra, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.a,
      possessor := ↑Possessor.sg3 }
  | .ine_px3pl => { case := ↑UD.Case.Ine, possessor := ↑Possessor.pl3 }
  | .ade_px3sg => { case := ↑UD.Case.Ade, possessor := ↑Possessor.sg3 }
  | .allat_px3pl => { case := ↑UD.Case.All, possessor := ↑Possessor.pl3 }
  | .abl_px3sg => { case := ↑UD.Case.Abl, possessor := ↑Possessor.sg3 }
  | .ill_px3pl => { case := ↑UD.Case.Ill, possessor := ↑Possessor.pl3 }
  | .transl_infa_px1sg =>
    { case := ↑UD.Case.Tra, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.a,
      possessor := ↑Possessor.sg1 }
  | .transl_infa_px2pl =>
    { case := ↑UD.Case.Tra, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.a,
      possessor := ↑Possessor.pl2 }
  | .ine_infma =>
    { case := ↑UD.Case.Ine, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.ma }
  | .ela_infma =>
    { case := ↑UD.Case.Ela, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.ma }
  | .inst_infma =>
    { case := ↑UD.Case.Ins, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.ma }
  | .nom_pl => { case := ↑UD.Case.Nom, number := ↑UD.Number.Plur }
  | .nom_kin => { case := ↑UD.Case.Nom, clitic := ↑Clitic.kin }
  | .ela_pl => { case := ↑UD.Case.Ela, number := ↑UD.Number.Plur }
  | .ine_han => { case := ↑UD.Case.Ine, clitic := ↑Clitic.hAn }
  | .nom_pl_kin => { case := ↑UD.Case.Nom, number := ↑UD.Number.Plur, clitic := ↑Clitic.kin }
  | .ine_px2sg_ko => { case := ↑UD.Case.Ine, possessor := ↑Possessor.sg2, clitic := ↑Clitic.kO }
  | .ine_pl_px1pl =>
    { case := ↑UD.Case.Ine, number := ↑UD.Number.Plur, possessor := ↑Possessor.pl1 }
  | .ela_pl_kaan => { case := ↑UD.Case.Ela, number := ↑UD.Number.Plur, clitic := ↑Clitic.kAAn }
  | .ine_pl_px2pl_kin =>
    { case := ↑UD.Case.Ine, number := ↑UD.Number.Plur, possessor := ↑Possessor.pl2,
      clitic := ↑Clitic.kin }
  | .abl_ko => { case := ↑UD.Case.Abl, clitic := ↑Clitic.kO }
  | .nom_pl_ko => { case := ↑UD.Case.Nom, number := ↑UD.Number.Plur, clitic := ↑Clitic.kO }
  | .gen_han => { case := ↑UD.Case.Gen, clitic := ↑Clitic.hAn }
  | .nom_px3sg_ko => { case := ↑UD.Case.Nom, possessor := ↑Possessor.sg3, clitic := ↑Clitic.kO }
  | .ade_pl_px1pl =>
    { case := ↑UD.Case.Ade, number := ↑UD.Number.Plur, possessor := ↑Possessor.pl1 }
  | .ine_pl_px1pl_han =>
    { case := ↑UD.Case.Ine, number := ↑UD.Number.Plur, possessor := ↑Possessor.pl1,
      clitic := ↑Clitic.hAn }
  | .ill_infma_ko =>
    { case := ↑UD.Case.Ill, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.ma,
      clitic := ↑Clitic.kO }
  | .ade_infma_kin =>
    { case := ↑UD.Case.Ade, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.ma,
      clitic := ↑Clitic.kin }
  | .abess_infma_kaan =>
    { case := ↑UD.Case.Abe, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.ma,
      clitic := ↑Clitic.kAAn }
  | .transl_infa_px3sg_han =>
    { case := ↑UD.Case.Tra, verbForm := ↑UD.VerbForm.Inf, infinitive := ↑Infinitive.a,
      possessor := ↑Possessor.sg3, clitic := ↑Clitic.hAn }
  | .part_px1pl => { case := ↑UD.Case.Par, possessor := ↑Possessor.pl1 }
  | .nom_px2pl_kin => { case := ↑UD.Case.Nom, possessor := ↑Possessor.pl2, clitic := ↑Clitic.kin }
  | .abl_px1sg_han => { case := ↑UD.Case.Abl, possessor := ↑Possessor.sg1, clitic := ↑Clitic.hAn }
  | .allat_px2sg_ko => { case := ↑UD.Case.All, possessor := ↑Possessor.sg2, clitic := ↑Clitic.kO }
  | .ill_px1pl => { case := ↑UD.Case.Ill, possessor := ↑Possessor.pl1 }
  | .part_pl_px3sg =>
    { case := ↑UD.Case.Par, number := ↑UD.Number.Plur, possessor := ↑Possessor.sg3 }
  | .ill_px3sg => { case := ↑UD.Case.Ill, possessor := ↑Possessor.sg3 }
  | .ill_pl_px3sg =>
    { case := ↑UD.Case.Ill, number := ↑UD.Number.Plur, possessor := ↑Possessor.sg3 }
  | .ine_pl => { case := ↑UD.Case.Ine, number := ↑UD.Number.Plur }
  | .ill_pl => { case := ↑UD.Case.Ill, number := ↑UD.Number.Plur }
  | .ess_pl => { case := ↑UD.Case.Ess, number := ↑UD.Number.Plur }
  | .allat_pl => { case := ↑UD.Case.All, number := ↑UD.Number.Plur }
  | .transl_pl => { case := ↑UD.Case.Tra, number := ↑UD.Number.Plur }
  | .part_pl => { case := ↑UD.Case.Par, number := ↑UD.Number.Plur }
  | .gen_pl => { case := ↑UD.Case.Gen, number := ↑UD.Number.Plur }
  | .gen_pl_px3sg =>
    { case := ↑UD.Case.Gen, number := ↑UD.Number.Plur, possessor := ↑Possessor.sg3 }

/-- The cells, in the order of the data. -/
def Cell.all : List Cell := [.nom, .gen, .acc, .acc_pl, .part, .ine, .ela, .ill, .ade, .abl, .allat,
  .ess, .transl, .com_px1sg, .abess, .inst, .nom_px1sg, .nom_px2sg, .nom_px3sg, .ela_px1sg,
  .allat_px2sg, .ine_px1sg, .ill_px2sg, .nom_infa, .transl_infa_px1pl, .ine_infe_px1sg,
  .ine_infe_px1pl, .inst_infe, .ade_infma, .abess_infma, .ill_infma, .transl_infa_px2sg, .ade_px1sg,
  .ela_px2sg, .ill_px1sg, .nom_px1pl, .nom_px2pl, .nom_px3pl, .part_px3sg, .ess_px3pl,
  .transl_infa_px3sg, .ine_px3pl, .ade_px3sg, .allat_px3pl, .abl_px3sg, .ill_px3pl,
  .transl_infa_px1sg, .transl_infa_px2pl, .ine_infma, .ela_infma, .inst_infma, .nom_pl, .nom_kin,
  .ela_pl, .ine_han, .nom_pl_kin, .ine_px2sg_ko, .ine_pl_px1pl, .ela_pl_kaan, .ine_pl_px2pl_kin,
  .abl_ko, .nom_pl_ko, .gen_han, .nom_px3sg_ko, .ade_pl_px1pl, .ine_pl_px1pl_han, .ill_infma_ko,
  .ade_infma_kin, .abess_infma_kaan, .transl_infa_px3sg_han, .part_px1pl, .nom_px2pl_kin,
  .abl_px1sg_han, .allat_px2sg_ko, .ill_px1pl, .part_pl_px3sg, .ill_px3sg, .ill_pl_px3sg, .ine_pl,
  .ill_pl, .ess_pl, .allat_pl, .transl_pl, .part_pl, .gen_pl, .gen_pl_px3sg]

def Lexemes.car : CLDF.Wordlist.Lexeme :=
  { id := "car", languageId := "finn1318", parameterId := "car" }

def Lexemes.him_her : CLDF.Wordlist.Lexeme :=
  { id := "him_her", languageId := "finn1318", parameterId := "him_her" }

def Lexemes.whom : CLDF.Wordlist.Lexeme :=
  { id := "whom", languageId := "finn1318", parameterId := "whom" }

def Lexemes.us : CLDF.Wordlist.Lexeme :=
  { id := "us", languageId := "finn1318", parameterId := "us" }

def Lexemes.you_pl : CLDF.Wordlist.Lexeme :=
  { id := "you_pl", languageId := "finn1318", parameterId := "you_pl" }

def Lexemes.them : CLDF.Wordlist.Lexeme :=
  { id := "them", languageId := "finn1318", parameterId := "them" }

def Lexemes.milk : CLDF.Wordlist.Lexeme :=
  { id := "milk", languageId := "finn1318", parameterId := "milk" }

def Lexemes.water : CLDF.Wordlist.Lexeme :=
  { id := "water", languageId := "finn1318", parameterId := "water" }

def Lexemes.family : CLDF.Wordlist.Lexeme :=
  { id := "family", languageId := "finn1318", parameterId := "family" }

def Lexemes.country : CLDF.Wordlist.Lexeme :=
  { id := "country", languageId := "finn1318", parameterId := "country" }

def Lexemes.porvoo : CLDF.Wordlist.Lexeme :=
  { id := "porvoo", languageId := "finn1318", parameterId := "porvoo" }

def Lexemes.table : CLDF.Wordlist.Lexeme :=
  { id := "table", languageId := "finn1318", parameterId := "table" }

def Lexemes.teacher : CLDF.Wordlist.Lexeme :=
  { id := "teacher", languageId := "finn1318", parameterId := "teacher" }

def Lexemes.wife : CLDF.Wordlist.Lexeme :=
  { id := "wife", languageId := "finn1318", parameterId := "wife" }

def Lexemes.passport : CLDF.Wordlist.Lexeme :=
  { id := "passport", languageId := "finn1318", parameterId := "passport" }

def Lexemes.foot : CLDF.Wordlist.Lexeme :=
  { id := "foot", languageId := "finn1318", parameterId := "foot" }

def Lexemes.book : CLDF.Wordlist.Lexeme :=
  { id := "book", languageId := "finn1318", parameterId := "book" }

def Lexemes.bottle : CLDF.Wordlist.Lexeme :=
  { id := "bottle", languageId := "finn1318", parameterId := "bottle" }

def Lexemes.shelf : CLDF.Wordlist.Lexeme :=
  { id := "shelf", languageId := "finn1318", parameterId := "shelf" }

def Lexemes.house : CLDF.Wordlist.Lexeme :=
  { id := "house", languageId := "finn1318", parameterId := "house" }

def Lexemes.hand : CLDF.Wordlist.Lexeme :=
  { id := "hand", languageId := "finn1318", parameterId := "hand" }

def Lexemes.say : CLDF.Wordlist.Lexeme :=
  { id := "say", languageId := "finn1318", parameterId := "say" }

def Lexemes.eat : CLDF.Wordlist.Lexeme :=
  { id := "eat", languageId := "finn1318", parameterId := "eat" }

def Lexemes.run : CLDF.Wordlist.Lexeme :=
  { id := "run", languageId := "finn1318", parameterId := "run" }

def Lexemes.speak : CLDF.Wordlist.Lexeme :=
  { id := "speak", languageId := "finn1318", parameterId := "speak" }

def Lexemes.bag : CLDF.Wordlist.Lexeme :=
  { id := "bag", languageId := "finn1318", parameterId := "bag" }

def Lexemes.guest : CLDF.Wordlist.Lexeme :=
  { id := "guest", languageId := "finn1318", parameterId := "guest" }

def Lexemes.get : CLDF.Wordlist.Lexeme :=
  { id := "get", languageId := "finn1318", parameterId := "get" }

def Lexemes.father : CLDF.Wordlist.Lexeme :=
  { id := "father", languageId := "finn1318", parameterId := "father" }

def Lexemes.mother : CLDF.Wordlist.Lexeme :=
  { id := "mother", languageId := "finn1318", parameterId := "mother" }

def Lexemes.live : CLDF.Wordlist.Lexeme :=
  { id := "live", languageId := "finn1318", parameterId := "live" }

def Lexemes.meet : CLDF.Wordlist.Lexeme :=
  { id := "meet", languageId := "finn1318", parameterId := "meet" }

def Lexemes.drink : CLDF.Wordlist.Lexeme :=
  { id := "drink", languageId := "finn1318", parameterId := "drink" }

def Lexemes.be : CLDF.Wordlist.Lexeme :=
  { id := "be", languageId := "finn1318", parameterId := "be" }

def Lexemes.rest : CLDF.Wordlist.Lexeme :=
  { id := "rest", languageId := "finn1318", parameterId := "rest" }

def Lexemes.pull : CLDF.Wordlist.Lexeme :=
  { id := "pull", languageId := "finn1318", parameterId := "pull" }

def Lexemes.mention : CLDF.Wordlist.Lexeme :=
  { id := "mention", languageId := "finn1318", parameterId := "mention" }

def Lexemes.do : CLDF.Wordlist.Lexeme :=
  { id := "do", languageId := "finn1318", parameterId := "do" }

def Lexemes.come : CLDF.Wordlist.Lexeme :=
  { id := "come", languageId := "finn1318", parameterId := "come" }

def Lexemes.learn : CLDF.Wordlist.Lexeme :=
  { id := "learn", languageId := "finn1318", parameterId := "learn" }

def Lexemes.son : CLDF.Wordlist.Lexeme :=
  { id := "son", languageId := "finn1318", parameterId := "son" }

def Lexemes.ring : CLDF.Wordlist.Lexeme :=
  { id := "ring", languageId := "finn1318", parameterId := "ring" }

def Lexemes.head : CLDF.Wordlist.Lexeme :=
  { id := "head", languageId := "finn1318", parameterId := "head" }

def Lexemes.fish : CLDF.Wordlist.Lexeme :=
  { id := "fish", languageId := "finn1318", parameterId := "fish" }

def Lexemes.girl : CLDF.Wordlist.Lexeme :=
  { id := "girl", languageId := "finn1318", parameterId := "girl" }

def Lexemes.cross : CLDF.Wordlist.Lexeme :=
  { id := "cross", languageId := "finn1318", parameterId := "cross" }

def Lexemes.stone : CLDF.Wordlist.Lexeme :=
  { id := "stone", languageId := "finn1318", parameterId := "stone" }

def Lexemes.child : CLDF.Wordlist.Lexeme :=
  { id := "child", languageId := "finn1318", parameterId := "child" }

def Lexemes.boy : CLDF.Wordlist.Lexeme :=
  { id := "boy", languageId := "finn1318", parameterId := "boy" }

def Lexemes.day : CLDF.Wordlist.Lexeme :=
  { id := "day", languageId := "finn1318", parameterId := "day" }

def Lexemes.road : CLDF.Wordlist.Lexeme :=
  { id := "road", languageId := "finn1318", parameterId := "road" }

def Lexemes.obstacle : CLDF.Wordlist.Lexeme :=
  { id := "obstacle", languageId := "finn1318", parameterId := "obstacle" }

def Lexemes.state : CLDF.Wordlist.Lexeme :=
  { id := "state", languageId := "finn1318", parameterId := "state" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | car
  | him_her
  | whom
  | us
  | you_pl
  | them
  | milk
  | water
  | family
  | country
  | porvoo
  | table
  | teacher
  | wife
  | passport
  | foot
  | book
  | bottle
  | shelf
  | house
  | hand
  | say
  | eat
  | run
  | speak
  | bag
  | guest
  | get
  | father
  | mother
  | live
  | meet
  | drink
  | be
  | rest
  | pull
  | mention
  | «do»
  | come
  | learn
  | son
  | ring
  | head
  | fish
  | girl
  | cross
  | stone
  | child
  | boy
  | day
  | road
  | obstacle
  | state
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .car => Lexemes.car
  | .him_her => Lexemes.him_her
  | .whom => Lexemes.whom
  | .us => Lexemes.us
  | .you_pl => Lexemes.you_pl
  | .them => Lexemes.them
  | .milk => Lexemes.milk
  | .water => Lexemes.water
  | .family => Lexemes.family
  | .country => Lexemes.country
  | .porvoo => Lexemes.porvoo
  | .table => Lexemes.table
  | .teacher => Lexemes.teacher
  | .wife => Lexemes.wife
  | .passport => Lexemes.passport
  | .foot => Lexemes.foot
  | .book => Lexemes.book
  | .bottle => Lexemes.bottle
  | .shelf => Lexemes.shelf
  | .house => Lexemes.house
  | .hand => Lexemes.hand
  | .say => Lexemes.say
  | .eat => Lexemes.eat
  | .run => Lexemes.run
  | .speak => Lexemes.speak
  | .bag => Lexemes.bag
  | .guest => Lexemes.guest
  | .get => Lexemes.get
  | .father => Lexemes.father
  | .mother => Lexemes.mother
  | .live => Lexemes.live
  | .meet => Lexemes.meet
  | .drink => Lexemes.drink
  | .be => Lexemes.be
  | .rest => Lexemes.rest
  | .pull => Lexemes.pull
  | .mention => Lexemes.mention
  | .«do» => Lexemes.do
  | .come => Lexemes.come
  | .learn => Lexemes.learn
  | .son => Lexemes.son
  | .ring => Lexemes.ring
  | .head => Lexemes.head
  | .fish => Lexemes.fish
  | .girl => Lexemes.girl
  | .cross => Lexemes.cross
  | .stone => Lexemes.stone
  | .child => Lexemes.child
  | .boy => Lexemes.boy
  | .day => Lexemes.day
  | .road => Lexemes.road
  | .obstacle => Lexemes.obstacle
  | .state => Lexemes.state

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.car, .him_her, .whom, .us, .you_pl, .them, .milk, .water, .family,
  .country, .porvoo, .table, .teacher, .wife, .passport, .foot, .book, .bottle, .shelf, .house,
  .hand, .say, .eat, .run, .speak, .bag, .guest, .get, .father, .mother, .live, .meet, .drink, .be,
  .rest, .pull, .mention, .«do», .come, .learn, .son, .ring, .head, .fish, .girl, .cross, .stone,
  .child, .boy, .day, .road, .obstacle, .state]

def auto : Form Cell :=
  { id := "karlsson2017_auto"
    lexeme := Lexemes.car
    cell := .nom
    form := "auto"
    morphs := ["auto"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def auton : Form Cell :=
  { id := "karlsson2017_auton"
    lexeme := Lexemes.car
    cell := .gen
    form := "auton"
    morphs := ["auto", "n"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def hanet : Form Cell :=
  { id := "karlsson2017_hanet"
    lexeme := Lexemes.him_her
    cell := .acc
    form := "hänet"
    morphs := ["häne", "t"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def kenet : Form Cell :=
  { id := "karlsson2017_kenet"
    lexeme := Lexemes.whom
    cell := .acc
    form := "kenet"
    morphs := ["kene", "t"]
    source := [
      ⟨"karlsson-2017", "§13.3.2"⟩
    ] }

def meidat : Form Cell :=
  { id := "karlsson2017_meidat"
    lexeme := Lexemes.us
    cell := .acc_pl
    form := "meidät"
    morphs := ["me", "i", "dät"]
    source := [
      ⟨"karlsson-2017", "§13.3.2"⟩
    ] }

def teidat : Form Cell :=
  { id := "karlsson2017_teidat"
    lexeme := Lexemes.you_pl
    cell := .acc_pl
    form := "teidät"
    morphs := ["te", "i", "dät"]
    source := [
      ⟨"karlsson-2017", "§13.3.2"⟩
    ] }

def heidat : Form Cell :=
  { id := "karlsson2017_heidat"
    lexeme := Lexemes.them
    cell := .acc_pl
    form := "heidät"
    morphs := ["he", "i", "dät"]
    source := [
      ⟨"karlsson-2017", "§13.3.2"⟩
    ] }

def maitoa : Form Cell :=
  { id := "karlsson2017_maitoa"
    lexeme := Lexemes.milk
    cell := .part
    form := "maitoa"
    morphs := ["maito", "a"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def vetta : Form Cell :=
  { id := "karlsson2017_vetta"
    lexeme := Lexemes.water
    cell := .part
    form := "vettä"
    morphs := ["vet", "tä"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def perhetta : Form Cell :=
  { id := "karlsson2017_perhetta"
    lexeme := Lexemes.family
    cell := .part
    form := "perhettä"
    morphs := ["perhe", "ttä"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def autossa : Form Cell :=
  { id := "karlsson2017_autossa"
    lexeme := Lexemes.car
    cell := .ine
    form := "autossa"
    morphs := ["auto", "ssa"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def autosta : Form Cell :=
  { id := "karlsson2017_autosta"
    lexeme := Lexemes.car
    cell := .ela
    form := "autosta"
    morphs := ["auto", "sta"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def autoon : Form Cell :=
  { id := "karlsson2017_autoon"
    lexeme := Lexemes.car
    cell := .ill
    form := "autoon"
    morphs := ["auto", "on"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def maahan : Form Cell :=
  { id := "karlsson2017_maahan"
    lexeme := Lexemes.country
    cell := .ill
    form := "maahan"
    morphs := ["maa", "han"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def porvooseen : Form Cell :=
  { id := "karlsson2017_porvooseen"
    lexeme := Lexemes.porvoo
    cell := .ill
    form := "Porvooseen"
    morphs := ["Porvoo", "seen"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def poydalla : Form Cell :=
  { id := "karlsson2017_poydalla"
    lexeme := Lexemes.table
    cell := .ade
    form := "pöydällä"
    morphs := ["pöydä", "llä"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def poydalta : Form Cell :=
  { id := "karlsson2017_poydalta"
    lexeme := Lexemes.table
    cell := .abl
    form := "pöydältä"
    morphs := ["pöydä", "ltä"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def poydalle : Form Cell :=
  { id := "karlsson2017_poydalle"
    lexeme := Lexemes.table
    cell := .allat
    form := "pöydälle"
    morphs := ["pöydä", "lle"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def opettajana : Form Cell :=
  { id := "karlsson2017_opettajana"
    lexeme := Lexemes.teacher
    cell := .ess
    form := "opettajana"
    morphs := ["opettaja", "na"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def opettajaksi : Form Cell :=
  { id := "karlsson2017_opettajaksi"
    lexeme := Lexemes.teacher
    cell := .transl
    form := "opettajaksi"
    morphs := ["opettaja", "ksi"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def vaimoineni : Form Cell :=
  { id := "karlsson2017_vaimoineni"
    lexeme := Lexemes.wife
    cell := .com_px1sg
    form := "vaimoineni"
    morphs := ["vaimo", "ine", "ni"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def passitta : Form Cell :=
  { id := "karlsson2017_passitta"
    lexeme := Lexemes.passport
    cell := .abess
    form := "passitta"
    morphs := ["passi", "tta"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def jalan : Form Cell :=
  { id := "karlsson2017_jalan"
    lexeme := Lexemes.foot
    cell := .inst
    form := "jalan"
    morphs := ["jala", "n"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def kirjani : Form Cell :=
  { id := "karlsson2017_kirjani"
    lexeme := Lexemes.book
    cell := .nom_px1sg
    form := "kirjani"
    morphs := ["kirja", "ni"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def kirjasi : Form Cell :=
  { id := "karlsson2017_kirjasi"
    lexeme := Lexemes.book
    cell := .nom_px2sg
    form := "kirjasi"
    morphs := ["kirja", "si"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def kirjansa : Form Cell :=
  { id := "karlsson2017_kirjansa"
    lexeme := Lexemes.book
    cell := .nom_px3sg
    form := "kirjansa"
    morphs := ["kirja", "nsa"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pullo : Form Cell :=
  { id := "karlsson2017_pullo"
    lexeme := Lexemes.bottle
    cell := .nom
    form := "pullo"
    morphs := ["pullo"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pullossa : Form Cell :=
  { id := "karlsson2017_pullossa"
    lexeme := Lexemes.bottle
    cell := .ine
    form := "pullossa"
    morphs := ["pullo", "ssa"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pulloni : Form Cell :=
  { id := "karlsson2017_pulloni"
    lexeme := Lexemes.bottle
    cell := .nom_px1sg
    form := "pulloni"
    morphs := ["pullo", "ni"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pullostani : Form Cell :=
  { id := "karlsson2017_pullostani"
    lexeme := Lexemes.bottle
    cell := .ela_px1sg
    form := "pullostani"
    morphs := ["pullo", "sta", "ni"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def hyllyssa : Form Cell :=
  { id := "karlsson2017_hyllyssa"
    lexeme := Lexemes.shelf
    cell := .ine
    form := "hyllyssä"
    morphs := ["hylly", "ssä"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def hyllylla : Form Cell :=
  { id := "karlsson2017_hyllylla"
    lexeme := Lexemes.shelf
    cell := .ade
    form := "hyllyllä"
    morphs := ["hylly", "llä"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def hyllysi : Form Cell :=
  { id := "karlsson2017_hyllysi"
    lexeme := Lexemes.shelf
    cell := .nom_px2sg
    form := "hyllysi"
    morphs := ["hylly", "si"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def hyllyllesi : Form Cell :=
  { id := "karlsson2017_hyllyllesi"
    lexeme := Lexemes.shelf
    cell := .allat_px2sg
    form := "hyllyllesi"
    morphs := ["hylly", "lle", "si"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def taloon : Form Cell :=
  { id := "karlsson2017_taloon"
    lexeme := Lexemes.house
    cell := .ill
    form := "taloon"
    morphs := ["talo", "on"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def hyllynsa : Form Cell :=
  { id := "karlsson2017_hyllynsa"
    lexeme := Lexemes.shelf
    cell := .nom_px3sg
    form := "hyllynsä"
    morphs := ["hylly", "nsä"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def kadessani : Form Cell :=
  { id := "karlsson2017_kadessani"
    lexeme := Lexemes.hand
    cell := .ine_px1sg
    form := "kädessäni"
    morphs := ["käde", "ssä", "ni"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def kateen : Form Cell :=
  { id := "karlsson2017_kateen"
    lexeme := Lexemes.hand
    cell := .ill
    form := "käteen"
    morphs := ["käte", "en"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def kateesi : Form Cell :=
  { id := "karlsson2017_kateesi"
    lexeme := Lexemes.hand
    cell := .ill_px2sg
    form := "käteesi"
    morphs := ["käte", "e", "si"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def katta : Form Cell :=
  { id := "karlsson2017_katta"
    lexeme := Lexemes.hand
    cell := .part
    form := "kättä"
    morphs := ["kät", "tä"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def sanoa : Form Cell :=
  { id := "karlsson2017_sanoa"
    lexeme := Lexemes.say
    cell := .nom_infa
    form := "sanoa"
    morphs := ["sano", "a"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def syoda : Form Cell :=
  { id := "karlsson2017_syoda"
    lexeme := Lexemes.eat
    cell := .nom_infa
    form := "syödä"
    morphs := ["syö", "dä"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def juosta : Form Cell :=
  { id := "karlsson2017_juosta"
    lexeme := Lexemes.run
    cell := .nom_infa
    form := "juosta"
    morphs := ["juos", "ta"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def juostaksemme : Form Cell :=
  { id := "karlsson2017_juostaksemme"
    lexeme := Lexemes.run
    cell := .transl_infa_px1pl
    form := "juostaksemme"
    morphs := ["juos", "ta", "kse", "mme"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def sanoessani : Form Cell :=
  { id := "karlsson2017_sanoessani"
    lexeme := Lexemes.say
    cell := .ine_infe_px1sg
    form := "sanoessani"
    morphs := ["sano", "e", "ssa", "ni"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def syodessamme : Form Cell :=
  { id := "karlsson2017_syodessamme"
    lexeme := Lexemes.eat
    cell := .ine_infe_px1pl
    form := "syödessämme"
    morphs := ["syö", "de", "ssä", "mme"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def juosten : Form Cell :=
  { id := "karlsson2017_juosten"
    lexeme := Lexemes.run
    cell := .inst_infe
    form := "juosten"
    morphs := ["juos", "te", "n"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def syomalla : Form Cell :=
  { id := "karlsson2017_syomalla"
    lexeme := Lexemes.eat
    cell := .ade_infma
    form := "syömällä"
    morphs := ["syö", "mä", "llä"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def sanomatta : Form Cell :=
  { id := "karlsson2017_sanomatta"
    lexeme := Lexemes.say
    cell := .abess_infma
    form := "sanomatta"
    morphs := ["sano", "ma", "tta"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def sanomaan : Form Cell :=
  { id := "karlsson2017_sanomaan"
    lexeme := Lexemes.say
    cell := .ill_infma
    form := "sanomaan"
    morphs := ["sano", "ma", "an"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def puhuaksesi : Form Cell :=
  { id := "karlsson2017_puhuaksesi"
    lexeme := Lexemes.speak
    cell := .transl_infa_px2sg
    form := "puhuaksesi"
    morphs := ["puhu", "a", "kse", "si"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def puhumalla : Form Cell :=
  { id := "karlsson2017_puhumalla"
    lexeme := Lexemes.speak
    cell := .ade_infma
    form := "puhumalla"
    morphs := ["puhu", "ma", "lla"]
    source := [
      ⟨"karlsson-2017", "§3.3"⟩
    ] }

def autollani : Form Cell :=
  { id := "karlsson2017_autollani"
    lexeme := Lexemes.car
    cell := .ade_px1sg
    form := "autollani"
    morphs := ["auto", "lla", "ni"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def autostasi : Form Cell :=
  { id := "karlsson2017_autostasi"
    lexeme := Lexemes.car
    cell := .ela_px2sg
    form := "autostasi"
    morphs := ["auto", "sta", "si"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def autooni : Form Cell :=
  { id := "karlsson2017_autooni"
    lexeme := Lexemes.car
    cell := .ill_px1sg
    form := "autooni"
    morphs := ["auto", "o", "ni"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def laukkuni : Form Cell :=
  { id := "karlsson2017_laukkuni"
    lexeme := Lexemes.bag
    cell := .nom_px1sg
    form := "laukkuni"
    morphs := ["laukku", "ni"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def laukkusi : Form Cell :=
  { id := "karlsson2017_laukkusi"
    lexeme := Lexemes.bag
    cell := .nom_px2sg
    form := "laukkusi"
    morphs := ["laukku", "si"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def laukkunsa_3sg : Form Cell :=
  { id := "karlsson2017_laukkunsa_3sg"
    lexeme := Lexemes.bag
    cell := .nom_px3sg
    form := "laukkunsa"
    morphs := ["laukku", "nsa"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def laukkumme : Form Cell :=
  { id := "karlsson2017_laukkumme"
    lexeme := Lexemes.bag
    cell := .nom_px1pl
    form := "laukkumme"
    morphs := ["laukku", "mme"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def laukkunne : Form Cell :=
  { id := "karlsson2017_laukkunne"
    lexeme := Lexemes.bag
    cell := .nom_px2pl
    form := "laukkunne"
    morphs := ["laukku", "nne"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def laukkunsa_3pl : Form Cell :=
  { id := "karlsson2017_laukkunsa_3pl"
    lexeme := Lexemes.bag
    cell := .nom_px3pl
    form := "laukkunsa"
    morphs := ["laukku", "nsa"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def taloaan : Form Cell :=
  { id := "karlsson2017_taloaan"
    lexeme := Lexemes.house
    cell := .part_px3sg
    form := "taloaan"
    morphs := ["talo", "a", "an"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def vieraanaan : Form Cell :=
  { id := "karlsson2017_vieraanaan"
    lexeme := Lexemes.guest
    cell := .ess_px3pl
    form := "vieraanaan"
    morphs := ["vieraa", "na", "an"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def saadakseen : Form Cell :=
  { id := "karlsson2017_saadakseen"
    lexeme := Lexemes.get
    cell := .transl_infa_px3sg
    form := "saadakseen"
    morphs := ["saa", "da", "kse", "en"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def talossaan : Form Cell :=
  { id := "karlsson2017_talossaan"
    lexeme := Lexemes.house
    cell := .ine_px3pl
    form := "talossaan"
    morphs := ["talo", "ssa", "an"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def autollaan : Form Cell :=
  { id := "karlsson2017_autollaan"
    lexeme := Lexemes.car
    cell := .ade_px3sg
    form := "autollaan"
    morphs := ["auto", "lla", "an"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def isalleen : Form Cell :=
  { id := "karlsson2017_isalleen"
    lexeme := Lexemes.father
    cell := .allat_px3pl
    form := "isälleen"
    morphs := ["isä", "lle", "en"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def aidiltaan : Form Cell :=
  { id := "karlsson2017_aidiltaan"
    lexeme := Lexemes.mother
    cell := .abl_px3sg
    form := "äidiltään"
    morphs := ["äidi", "ltä", "än"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def aitiaan : Form Cell :=
  { id := "karlsson2017_aitiaan"
    lexeme := Lexemes.mother
    cell := .part_px3sg
    form := "äitiään"
    morphs := ["äiti", "ä", "än"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def talonsa : Form Cell :=
  { id := "karlsson2017_talonsa"
    lexeme := Lexemes.house
    cell := .ill_px3pl
    form := "taloonsa"
    morphs := ["talo", "o", "nsa"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def autonsa : Form Cell :=
  { id := "karlsson2017_autonsa"
    lexeme := Lexemes.car
    cell := .nom_px3sg
    form := "autonsa"
    morphs := ["auto", "nsa"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def isaansa : Form Cell :=
  { id := "karlsson2017_isaansa"
    lexeme := Lexemes.father
    cell := .ill_px3pl
    form := "isäänsä"
    morphs := ["isä", "ä", "nsä"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def aitinsa : Form Cell :=
  { id := "karlsson2017_aitinsa"
    lexeme := Lexemes.mother
    cell := .nom_px3sg
    form := "äitinsä"
    morphs := ["äiti", "nsä"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def sanoakseni : Form Cell :=
  { id := "karlsson2017_sanoakseni"
    lexeme := Lexemes.say
    cell := .transl_infa_px1sg
    form := "sanoakseni"
    morphs := ["sano", "a", "kse", "ni"]
    source := [
      ⟨"karlsson-2017", "§22.2.2"⟩
    ] }

def elaaksemme : Form Cell :=
  { id := "karlsson2017_elaaksemme"
    lexeme := Lexemes.live
    cell := .transl_infa_px1pl
    form := "elääksemme"
    morphs := ["elä", "ä", "kse", "mme"]
    source := [
      ⟨"karlsson-2017", "§22.2.2"⟩
    ] }

def tavataksesi : Form Cell :=
  { id := "karlsson2017_tavataksesi"
    lexeme := Lexemes.meet
    cell := .transl_infa_px2sg
    form := "tavataksesi"
    morphs := ["tavat", "a", "kse", "si"]
    source := [
      ⟨"karlsson-2017", "§22.2.2"⟩
    ] }

def juodakseen : Form Cell :=
  { id := "karlsson2017_juodakseen"
    lexeme := Lexemes.drink
    cell := .transl_infa_px3sg
    form := "juodakseen"
    morphs := ["juo", "da", "kse", "en"]
    source := [
      ⟨"karlsson-2017", "§22.2.2"⟩
    ] }

def ollaksenne : Form Cell :=
  { id := "karlsson2017_ollaksenne"
    lexeme := Lexemes.be
    cell := .transl_infa_px2pl
    form := "ollaksenne"
    morphs := ["ol", "la", "kse", "nne"]
    source := [
      ⟨"karlsson-2017", "§22.2.2"⟩
    ] }

def lepaamassa : Form Cell :=
  { id := "karlsson2017_lepaamassa"
    lexeme := Lexemes.rest
    cell := .ine_infma
    form := "lepäämässä"
    morphs := ["lepää", "mä", "ssä"]
    source := [
      ⟨"karlsson-2017", "§22.4.1"⟩
    ] }

def lepaamaan : Form Cell :=
  { id := "karlsson2017_lepaamaan"
    lexeme := Lexemes.rest
    cell := .ill_infma
    form := "lepäämään"
    morphs := ["lepää", "mä", "än"]
    source := [
      ⟨"karlsson-2017", "§22.4.1"⟩
    ] }

def vetamalla : Form Cell :=
  { id := "karlsson2017_vetamalla"
    lexeme := Lexemes.pull
    cell := .ade_infma
    form := "vetämällä"
    morphs := ["vetä", "mä", "llä"]
    source := [
      ⟨"karlsson-2017", "§22.4.1"⟩
    ] }

def mainitsematta : Form Cell :=
  { id := "karlsson2017_mainitsematta"
    lexeme := Lexemes.mention
    cell := .abess_infma
    form := "mainitsematta"
    morphs := ["mainitse", "ma", "tta"]
    source := [
      ⟨"karlsson-2017", "§22.4.1"⟩
    ] }

def tekemasta : Form Cell :=
  { id := "karlsson2017_tekemasta"
    lexeme := Lexemes.do
    cell := .ela_infma
    form := "tekemästä"
    morphs := ["teke", "mä", "stä"]
    source := [
      ⟨"karlsson-2017", "§22.4.1"⟩
    ] }

def tuleman : Form Cell :=
  { id := "karlsson2017_tuleman"
    lexeme := Lexemes.come
    cell := .inst_infma
    form := "tuleman"
    morphs := ["tule", "ma", "n"]
    source := [
      ⟨"karlsson-2017", "§22.4.1"⟩
    ] }

def pullot : Form Cell :=
  { id := "karlsson2017_pullot"
    lexeme := Lexemes.bottle
    cell := .nom_pl
    form := "pullot"
    morphs := ["pullo", "t"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pullokin : Form Cell :=
  { id := "karlsson2017_pullokin"
    lexeme := Lexemes.bottle
    cell := .nom_kin
    form := "pullokin"
    morphs := ["pullo", "kin"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pulloista : Form Cell :=
  { id := "karlsson2017_pulloista"
    lexeme := Lexemes.bottle
    cell := .ela_pl
    form := "pulloista"
    morphs := ["pullo", "i", "sta"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pullossahan : Form Cell :=
  { id := "karlsson2017_pullossahan"
    lexeme := Lexemes.bottle
    cell := .ine_han
    form := "pullossahan"
    morphs := ["pullo", "ssa", "han"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pullotkin : Form Cell :=
  { id := "karlsson2017_pullotkin"
    lexeme := Lexemes.bottle
    cell := .nom_pl_kin
    form := "pullotkin"
    morphs := ["pullo", "t", "kin"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pullossasiko : Form Cell :=
  { id := "karlsson2017_pullossasiko"
    lexeme := Lexemes.bottle
    cell := .ine_px2sg_ko
    form := "pullossasiko"
    morphs := ["pullo", "ssa", "si", "ko"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pulloissamme : Form Cell :=
  { id := "karlsson2017_pulloissamme"
    lexeme := Lexemes.bottle
    cell := .ine_pl_px1pl
    form := "pulloissamme"
    morphs := ["pullo", "i", "ssa", "mme"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pulloistakaan : Form Cell :=
  { id := "karlsson2017_pulloistakaan"
    lexeme := Lexemes.bottle
    cell := .ela_pl_kaan
    form := "pulloistakaan"
    morphs := ["pullo", "i", "sta", "kaan"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def pulloissannekin : Form Cell :=
  { id := "karlsson2017_pulloissannekin"
    lexeme := Lexemes.bottle
    cell := .ine_pl_px2pl_kin
    form := "pulloissannekin"
    morphs := ["pullo", "i", "ssa", "nne", "kin"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def hyllyltako : Form Cell :=
  { id := "karlsson2017_hyllyltako"
    lexeme := Lexemes.shelf
    cell := .abl_ko
    form := "hyllyltäkö"
    morphs := ["hylly", "ltä", "kö"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def hyllytko : Form Cell :=
  { id := "karlsson2017_hyllytko"
    lexeme := Lexemes.shelf
    cell := .nom_pl_ko
    form := "hyllytkö"
    morphs := ["hylly", "t", "kö"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def hyllynhan : Form Cell :=
  { id := "karlsson2017_hyllynhan"
    lexeme := Lexemes.shelf
    cell := .gen_han
    form := "hyllynhän"
    morphs := ["hylly", "n", "hän"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def talonsako : Form Cell :=
  { id := "karlsson2017_talonsako"
    lexeme := Lexemes.house
    cell := .nom_px3sg_ko
    form := "talonsako"
    morphs := ["talo", "nsa", "ko"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def hyllyillamme : Form Cell :=
  { id := "karlsson2017_hyllyillamme"
    lexeme := Lexemes.shelf
    cell := .ade_pl_px1pl
    form := "hyllyillämme"
    morphs := ["hylly", "i", "llä", "mme"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def kasi : Form Cell :=
  { id := "karlsson2017_kasi"
    lexeme := Lexemes.hand
    cell := .nom
    form := "käsi"
    morphs := ["käsi"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def kadet : Form Cell :=
  { id := "karlsson2017_kadet"
    lexeme := Lexemes.hand
    cell := .nom_pl
    form := "kädet"
    morphs := ["käde", "t"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def kasissammehan : Form Cell :=
  { id := "karlsson2017_kasissammehan"
    lexeme := Lexemes.hand
    cell := .ine_pl_px1pl_han
    form := "käsissämmehän"
    morphs := ["käs", "i", "ssä", "mme", "hän"]
    source := [
      ⟨"karlsson-2017", "§3.1"⟩
    ] }

def lepaamaanko : Form Cell :=
  { id := "karlsson2017_lepaamaanko"
    lexeme := Lexemes.rest
    cell := .ill_infma_ko
    form := "lepäämäänkö"
    morphs := ["lepää", "mä", "än", "kö"]
    source := [
      ⟨"karlsson-2017", "§22.4.1"⟩
    ] }

def vetamallakin : Form Cell :=
  { id := "karlsson2017_vetamallakin"
    lexeme := Lexemes.pull
    cell := .ade_infma_kin
    form := "vetämälläkin"
    morphs := ["vetä", "mä", "llä", "kin"]
    source := [
      ⟨"karlsson-2017", "§22.4.1"⟩
    ] }

def mainitsemattakaan : Form Cell :=
  { id := "karlsson2017_mainitsemattakaan"
    lexeme := Lexemes.mention
    cell := .abess_infma_kaan
    form := "mainitsemattakaan"
    morphs := ["mainitse", "ma", "tta", "kaan"]
    source := [
      ⟨"karlsson-2017", "§22.4.1"⟩
    ] }

def oppiakseenhan : Form Cell :=
  { id := "karlsson2017_oppiakseenhan"
    lexeme := Lexemes.learn
    cell := .transl_infa_px3sg_han
    form := "oppiakseenhan"
    morphs := ["oppi", "a", "kse", "en", "han"]
    source := [
      ⟨"karlsson-2017", "§22.2.2"⟩
    ] }

def maatamme : Form Cell :=
  { id := "karlsson2017_maatamme"
    lexeme := Lexemes.country
    cell := .part_px1pl
    form := "maatamme"
    morphs := ["maa", "ta", "mme"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def poikannekin : Form Cell :=
  { id := "karlsson2017_poikannekin"
    lexeme := Lexemes.son
    cell := .nom_px2pl_kin
    form := "poikannekin"
    morphs := ["poika", "nne", "kin"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def aidiltanihan : Form Cell :=
  { id := "karlsson2017_aidiltanihan"
    lexeme := Lexemes.mother
    cell := .abl_px1sg_han
    form := "äidiltänihän"
    morphs := ["äidi", "ltä", "ni", "hän"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def isallesiko : Form Cell :=
  { id := "karlsson2017_isallesiko"
    lexeme := Lexemes.father
    cell := .allat_px2sg_ko
    form := "isällesikö"
    morphs := ["isä", "lle", "si", "kö"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def maahamme : Form Cell :=
  { id := "karlsson2017_maahamme"
    lexeme := Lexemes.country
    cell := .ill_px1pl
    form := "maahamme"
    morphs := ["maa", "ha", "mme"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def perhettaan : Form Cell :=
  { id := "karlsson2017_perhettaan"
    lexeme := Lexemes.family
    cell := .part_px3sg
    form := "perhettään"
    morphs := ["perhe", "ttä", "än"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def talojaan : Form Cell :=
  { id := "karlsson2017_talojaan"
    lexeme := Lexemes.house
    cell := .part_pl_px3sg
    form := "talojaan"
    morphs := ["talo", "j", "a", "an"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def renkaitaan : Form Cell :=
  { id := "karlsson2017_renkaitaan"
    lexeme := Lexemes.ring
    cell := .part_pl_px3sg
    form := "renkaitaan"
    morphs := ["renka", "i", "ta", "an"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def paataan : Form Cell :=
  { id := "karlsson2017_paataan"
    lexeme := Lexemes.head
    cell := .part_px3sg
    form := "päätään"
    morphs := ["pää", "tä", "än"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def taloansa : Form Cell :=
  { id := "karlsson2017_taloansa"
    lexeme := Lexemes.house
    cell := .part_px3sg
    form := "taloansa"
    morphs := ["talo", "a", "nsa"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def kalansa : Form Cell :=
  { id := "karlsson2017_kalansa"
    lexeme := Lexemes.fish
    cell := .nom_px3sg
    form := "kalansa"
    morphs := ["kala", "nsa"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def kalaansa_ill : Form Cell :=
  { id := "karlsson2017_kalaansa_ill"
    lexeme := Lexemes.fish
    cell := .ill_px3sg
    form := "kalaansa"
    morphs := ["kala", "a", "nsa"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def kalaansa_part : Form Cell :=
  { id := "karlsson2017_kalaansa_part"
    lexeme := Lexemes.fish
    cell := .part_px3sg
    form := "kalaansa"
    morphs := ["kala", "a", "nsa"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def kaloihinsa : Form Cell :=
  { id := "karlsson2017_kaloihinsa"
    lexeme := Lexemes.fish
    cell := .ill_pl_px3sg
    form := "kaloihinsa"
    morphs := ["kalo", "i", "hi", "nsa"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

def taloissa : Form Cell :=
  { id := "karlsson2017_taloissa"
    lexeme := Lexemes.house
    cell := .ine_pl
    form := "taloissa"
    morphs := ["talo", "i", "ssa"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def taloihin : Form Cell :=
  { id := "karlsson2017_taloihin"
    lexeme := Lexemes.house
    cell := .ill_pl
    form := "taloihin"
    morphs := ["talo", "i", "hin"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def taloina : Form Cell :=
  { id := "karlsson2017_taloina"
    lexeme := Lexemes.house
    cell := .ess_pl
    form := "taloina"
    morphs := ["talo", "i", "na"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def taloille : Form Cell :=
  { id := "karlsson2017_taloille"
    lexeme := Lexemes.house
    cell := .allat_pl
    form := "taloille"
    morphs := ["talo", "i", "lle"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def taloiksi : Form Cell :=
  { id := "karlsson2017_taloiksi"
    lexeme := Lexemes.house
    cell := .transl_pl
    form := "taloiksi"
    morphs := ["talo", "i", "ksi"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def hyllyja : Form Cell :=
  { id := "karlsson2017_hyllyja"
    lexeme := Lexemes.shelf
    cell := .part_pl
    form := "hyllyjä"
    morphs := ["hylly", "j", "ä"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def hyllyjen : Form Cell :=
  { id := "karlsson2017_hyllyjen"
    lexeme := Lexemes.shelf
    cell := .gen_pl
    form := "hyllyjen"
    morphs := ["hylly", "j", "en"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def pulloja : Form Cell :=
  { id := "karlsson2017_pulloja"
    lexeme := Lexemes.bottle
    cell := .part_pl
    form := "pulloja"
    morphs := ["pullo", "j", "a"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def pullojen : Form Cell :=
  { id := "karlsson2017_pullojen"
    lexeme := Lexemes.bottle
    cell := .gen_pl
    form := "pullojen"
    morphs := ["pullo", "j", "en"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def tyttoja : Form Cell :=
  { id := "karlsson2017_tyttoja"
    lexeme := Lexemes.girl
    cell := .part_pl
    form := "tyttöjä"
    morphs := ["tyttö", "j", "ä"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def tyttojen : Form Cell :=
  { id := "karlsson2017_tyttojen"
    lexeme := Lexemes.girl
    cell := .gen_pl
    form := "tyttöjen"
    morphs := ["tyttö", "j", "en"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def pulloissa : Form Cell :=
  { id := "karlsson2017_pulloissa"
    lexeme := Lexemes.bottle
    cell := .ine_pl
    form := "pulloissa"
    morphs := ["pullo", "i", "ssa"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def maissa : Form Cell :=
  { id := "karlsson2017_maissa"
    lexeme := Lexemes.country
    cell := .ine_pl
    form := "maissa"
    morphs := ["ma", "i", "ssa"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def risteissa : Form Cell :=
  { id := "karlsson2017_risteissa"
    lexeme := Lexemes.cross
    cell := .ine_pl
    form := "risteissä"
    morphs := ["riste", "i", "ssä"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def kivissa : Form Cell :=
  { id := "karlsson2017_kivissa"
    lexeme := Lexemes.stone
    cell := .ine_pl
    form := "kivissä"
    morphs := ["kiv", "i", "ssä"]
    source := [
      ⟨"karlsson-2017", "§5.4"⟩
    ] }

def lapsia : Form Cell :=
  { id := "karlsson2017_lapsia"
    lexeme := Lexemes.child
    cell := .part_pl
    form := "lapsia"
    morphs := ["laps", "i", "a"]
    source := [
      ⟨"karlsson-2017", "§8.4"⟩
    ] }

def talojen : Form Cell :=
  { id := "karlsson2017_talojen"
    lexeme := Lexemes.house
    cell := .gen_pl
    form := "talojen"
    morphs := ["talo", "j", "en"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def poikia : Form Cell :=
  { id := "karlsson2017_poikia"
    lexeme := Lexemes.boy
    cell := .part_pl
    form := "poikia"
    morphs := ["poik", "i", "a"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def poikien : Form Cell :=
  { id := "karlsson2017_poikien"
    lexeme := Lexemes.boy
    cell := .gen_pl
    form := "poikien"
    morphs := ["poik", "i", "en"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def kirjoja : Form Cell :=
  { id := "karlsson2017_kirjoja"
    lexeme := Lexemes.book
    cell := .part_pl
    form := "kirjoja"
    morphs := ["kirjo", "j", "a"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def kirjojen : Form Cell :=
  { id := "karlsson2017_kirjojen"
    lexeme := Lexemes.book
    cell := .gen_pl
    form := "kirjojen"
    morphs := ["kirjo", "j", "en"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def paivia : Form Cell :=
  { id := "karlsson2017_paivia"
    lexeme := Lexemes.day
    cell := .part_pl
    form := "päiviä"
    morphs := ["päiv", "i", "ä"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def paivien : Form Cell :=
  { id := "karlsson2017_paivien"
    lexeme := Lexemes.day
    cell := .gen_pl
    form := "päivien"
    morphs := ["päiv", "i", "en"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def kasien : Form Cell :=
  { id := "karlsson2017_kasien"
    lexeme := Lexemes.hand
    cell := .gen_pl
    form := "käsien"
    morphs := ["käs", "i", "en"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def maita : Form Cell :=
  { id := "karlsson2017_maita"
    lexeme := Lexemes.country
    cell := .part_pl
    form := "maita"
    morphs := ["ma", "i", "ta"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def maiden : Form Cell :=
  { id := "karlsson2017_maiden"
    lexeme := Lexemes.country
    cell := .gen_pl
    form := "maiden"
    morphs := ["ma", "i", "den"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def maitten : Form Cell :=
  { id := "karlsson2017_maitten"
    lexeme := Lexemes.country
    cell := .gen_pl
    form := "maitten"
    morphs := ["ma", "i", "tten"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def teita : Form Cell :=
  { id := "karlsson2017_teita"
    lexeme := Lexemes.road
    cell := .part_pl
    form := "teitä"
    morphs := ["te", "i", "tä"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def teiden : Form Cell :=
  { id := "karlsson2017_teiden"
    lexeme := Lexemes.road
    cell := .gen_pl
    form := "teiden"
    morphs := ["te", "i", "den"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def esteitten : Form Cell :=
  { id := "karlsson2017_esteitten"
    lexeme := Lexemes.obstacle
    cell := .gen_pl
    form := "esteitten"
    morphs := ["este", "i", "tten"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def valtioiden : Form Cell :=
  { id := "karlsson2017_valtioiden"
    lexeme := Lexemes.state
    cell := .gen_pl
    form := "valtioiden"
    morphs := ["valtio", "i", "den"]
    source := [
      ⟨"karlsson-2017", "§13.1.2"⟩
    ] }

def kalojensa : Form Cell :=
  { id := "karlsson2017_kalojensa"
    lexeme := Lexemes.fish
    cell := .gen_pl_px3sg
    form := "kalojensa"
    morphs := ["kalo", "je", "nsa"]
    source := [
      ⟨"karlsson-2017", "§14.1"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .car => fun
    | .nom => [Wordlist.auto]
    | .gen => [Wordlist.auton]
    | .ine => [Wordlist.autossa]
    | .ela => [Wordlist.autosta]
    | .ill => [Wordlist.autoon]
    | .ade_px1sg => [Wordlist.autollani]
    | .ela_px2sg => [Wordlist.autostasi]
    | .ill_px1sg => [Wordlist.autooni]
    | .ade_px3sg => [Wordlist.autollaan]
    | .nom_px3sg => [Wordlist.autonsa]
    | _ => []
  | .him_her => fun
    | .acc => [Wordlist.hanet]
    | _ => []
  | .whom => fun
    | .acc => [Wordlist.kenet]
    | _ => []
  | .us => fun
    | .acc_pl => [Wordlist.meidat]
    | _ => []
  | .you_pl => fun
    | .acc_pl => [Wordlist.teidat]
    | _ => []
  | .them => fun
    | .acc_pl => [Wordlist.heidat]
    | _ => []
  | .milk => fun
    | .part => [Wordlist.maitoa]
    | _ => []
  | .water => fun
    | .part => [Wordlist.vetta]
    | _ => []
  | .family => fun
    | .part => [Wordlist.perhetta]
    | .part_px3sg => [Wordlist.perhettaan]
    | _ => []
  | .country => fun
    | .ill => [Wordlist.maahan]
    | .part_px1pl => [Wordlist.maatamme]
    | .ill_px1pl => [Wordlist.maahamme]
    | .ine_pl => [Wordlist.maissa]
    | .part_pl => [Wordlist.maita]
    | .gen_pl => [Wordlist.maiden, Wordlist.maitten]
    | _ => []
  | .porvoo => fun
    | .ill => [Wordlist.porvooseen]
    | _ => []
  | .table => fun
    | .ade => [Wordlist.poydalla]
    | .abl => [Wordlist.poydalta]
    | .allat => [Wordlist.poydalle]
    | _ => []
  | .teacher => fun
    | .ess => [Wordlist.opettajana]
    | .transl => [Wordlist.opettajaksi]
    | _ => []
  | .wife => fun
    | .com_px1sg => [Wordlist.vaimoineni]
    | _ => []
  | .passport => fun
    | .abess => [Wordlist.passitta]
    | _ => []
  | .foot => fun
    | .inst => [Wordlist.jalan]
    | _ => []
  | .book => fun
    | .nom_px1sg => [Wordlist.kirjani]
    | .nom_px2sg => [Wordlist.kirjasi]
    | .nom_px3sg => [Wordlist.kirjansa]
    | .part_pl => [Wordlist.kirjoja]
    | .gen_pl => [Wordlist.kirjojen]
    | _ => []
  | .bottle => fun
    | .nom => [Wordlist.pullo]
    | .ine => [Wordlist.pullossa]
    | .nom_px1sg => [Wordlist.pulloni]
    | .ela_px1sg => [Wordlist.pullostani]
    | .nom_pl => [Wordlist.pullot]
    | .nom_kin => [Wordlist.pullokin]
    | .ela_pl => [Wordlist.pulloista]
    | .ine_han => [Wordlist.pullossahan]
    | .nom_pl_kin => [Wordlist.pullotkin]
    | .ine_px2sg_ko => [Wordlist.pullossasiko]
    | .ine_pl_px1pl => [Wordlist.pulloissamme]
    | .ela_pl_kaan => [Wordlist.pulloistakaan]
    | .ine_pl_px2pl_kin => [Wordlist.pulloissannekin]
    | .part_pl => [Wordlist.pulloja]
    | .gen_pl => [Wordlist.pullojen]
    | .ine_pl => [Wordlist.pulloissa]
    | _ => []
  | .shelf => fun
    | .ine => [Wordlist.hyllyssa]
    | .ade => [Wordlist.hyllylla]
    | .nom_px2sg => [Wordlist.hyllysi]
    | .allat_px2sg => [Wordlist.hyllyllesi]
    | .nom_px3sg => [Wordlist.hyllynsa]
    | .abl_ko => [Wordlist.hyllyltako]
    | .nom_pl_ko => [Wordlist.hyllytko]
    | .gen_han => [Wordlist.hyllynhan]
    | .ade_pl_px1pl => [Wordlist.hyllyillamme]
    | .part_pl => [Wordlist.hyllyja]
    | .gen_pl => [Wordlist.hyllyjen]
    | _ => []
  | .house => fun
    | .ill => [Wordlist.taloon]
    | .part_px3sg => [Wordlist.taloaan, Wordlist.taloansa]
    | .ine_px3pl => [Wordlist.talossaan]
    | .ill_px3pl => [Wordlist.talonsa]
    | .nom_px3sg_ko => [Wordlist.talonsako]
    | .part_pl_px3sg => [Wordlist.talojaan]
    | .ine_pl => [Wordlist.taloissa]
    | .ill_pl => [Wordlist.taloihin]
    | .ess_pl => [Wordlist.taloina]
    | .allat_pl => [Wordlist.taloille]
    | .transl_pl => [Wordlist.taloiksi]
    | .gen_pl => [Wordlist.talojen]
    | _ => []
  | .hand => fun
    | .ine_px1sg => [Wordlist.kadessani]
    | .ill => [Wordlist.kateen]
    | .ill_px2sg => [Wordlist.kateesi]
    | .part => [Wordlist.katta]
    | .nom => [Wordlist.kasi]
    | .nom_pl => [Wordlist.kadet]
    | .ine_pl_px1pl_han => [Wordlist.kasissammehan]
    | .gen_pl => [Wordlist.kasien]
    | _ => []
  | .say => fun
    | .nom_infa => [Wordlist.sanoa]
    | .ine_infe_px1sg => [Wordlist.sanoessani]
    | .abess_infma => [Wordlist.sanomatta]
    | .ill_infma => [Wordlist.sanomaan]
    | .transl_infa_px1sg => [Wordlist.sanoakseni]
    | _ => []
  | .eat => fun
    | .nom_infa => [Wordlist.syoda]
    | .ine_infe_px1pl => [Wordlist.syodessamme]
    | .ade_infma => [Wordlist.syomalla]
    | _ => []
  | .run => fun
    | .nom_infa => [Wordlist.juosta]
    | .transl_infa_px1pl => [Wordlist.juostaksemme]
    | .inst_infe => [Wordlist.juosten]
    | _ => []
  | .speak => fun
    | .transl_infa_px2sg => [Wordlist.puhuaksesi]
    | .ade_infma => [Wordlist.puhumalla]
    | _ => []
  | .bag => fun
    | .nom_px1sg => [Wordlist.laukkuni]
    | .nom_px2sg => [Wordlist.laukkusi]
    | .nom_px3sg => [Wordlist.laukkunsa_3sg]
    | .nom_px1pl => [Wordlist.laukkumme]
    | .nom_px2pl => [Wordlist.laukkunne]
    | .nom_px3pl => [Wordlist.laukkunsa_3pl]
    | _ => []
  | .guest => fun
    | .ess_px3pl => [Wordlist.vieraanaan]
    | _ => []
  | .get => fun
    | .transl_infa_px3sg => [Wordlist.saadakseen]
    | _ => []
  | .father => fun
    | .allat_px3pl => [Wordlist.isalleen]
    | .ill_px3pl => [Wordlist.isaansa]
    | .allat_px2sg_ko => [Wordlist.isallesiko]
    | _ => []
  | .mother => fun
    | .abl_px3sg => [Wordlist.aidiltaan]
    | .part_px3sg => [Wordlist.aitiaan]
    | .nom_px3sg => [Wordlist.aitinsa]
    | .abl_px1sg_han => [Wordlist.aidiltanihan]
    | _ => []
  | .live => fun
    | .transl_infa_px1pl => [Wordlist.elaaksemme]
    | _ => []
  | .meet => fun
    | .transl_infa_px2sg => [Wordlist.tavataksesi]
    | _ => []
  | .drink => fun
    | .transl_infa_px3sg => [Wordlist.juodakseen]
    | _ => []
  | .be => fun
    | .transl_infa_px2pl => [Wordlist.ollaksenne]
    | _ => []
  | .rest => fun
    | .ine_infma => [Wordlist.lepaamassa]
    | .ill_infma => [Wordlist.lepaamaan]
    | .ill_infma_ko => [Wordlist.lepaamaanko]
    | _ => []
  | .pull => fun
    | .ade_infma => [Wordlist.vetamalla]
    | .ade_infma_kin => [Wordlist.vetamallakin]
    | _ => []
  | .mention => fun
    | .abess_infma => [Wordlist.mainitsematta]
    | .abess_infma_kaan => [Wordlist.mainitsemattakaan]
    | _ => []
  | .«do» => fun
    | .ela_infma => [Wordlist.tekemasta]
    | _ => []
  | .come => fun
    | .inst_infma => [Wordlist.tuleman]
    | _ => []
  | .learn => fun
    | .transl_infa_px3sg_han => [Wordlist.oppiakseenhan]
    | _ => []
  | .son => fun
    | .nom_px2pl_kin => [Wordlist.poikannekin]
    | _ => []
  | .ring => fun
    | .part_pl_px3sg => [Wordlist.renkaitaan]
    | _ => []
  | .head => fun
    | .part_px3sg => [Wordlist.paataan]
    | _ => []
  | .fish => fun
    | .nom_px3sg => [Wordlist.kalansa]
    | .ill_px3sg => [Wordlist.kalaansa_ill]
    | .part_px3sg => [Wordlist.kalaansa_part]
    | .ill_pl_px3sg => [Wordlist.kaloihinsa]
    | .gen_pl_px3sg => [Wordlist.kalojensa]
    | _ => []
  | .girl => fun
    | .part_pl => [Wordlist.tyttoja]
    | .gen_pl => [Wordlist.tyttojen]
    | _ => []
  | .cross => fun
    | .ine_pl => [Wordlist.risteissa]
    | _ => []
  | .stone => fun
    | .ine_pl => [Wordlist.kivissa]
    | _ => []
  | .child => fun
    | .part_pl => [Wordlist.lapsia]
    | _ => []
  | .boy => fun
    | .part_pl => [Wordlist.poikia]
    | .gen_pl => [Wordlist.poikien]
    | _ => []
  | .day => fun
    | .part_pl => [Wordlist.paivia]
    | .gen_pl => [Wordlist.paivien]
    | _ => []
  | .road => fun
    | .part_pl => [Wordlist.teita]
    | .gen_pl => [Wordlist.teiden]
    | _ => []
  | .obstacle => fun
    | .gen_pl => [Wordlist.esteitten]
    | _ => []
  | .state => fun
    | .gen_pl => [Wordlist.valtioiden]
    | _ => []

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.car, Lexemes.him_her, Lexemes.whom, Lexemes.us,
  Lexemes.you_pl, Lexemes.them, Lexemes.milk, Lexemes.water, Lexemes.family, Lexemes.country,
  Lexemes.porvoo, Lexemes.table, Lexemes.teacher, Lexemes.wife, Lexemes.passport, Lexemes.foot,
  Lexemes.book, Lexemes.bottle, Lexemes.shelf, Lexemes.house, Lexemes.hand, Lexemes.say,
  Lexemes.eat, Lexemes.run, Lexemes.speak, Lexemes.bag, Lexemes.guest, Lexemes.get, Lexemes.father,
  Lexemes.mother, Lexemes.live, Lexemes.meet, Lexemes.drink, Lexemes.be, Lexemes.rest, Lexemes.pull,
  Lexemes.mention, Lexemes.do, Lexemes.come, Lexemes.learn, Lexemes.son, Lexemes.ring, Lexemes.head,
  Lexemes.fish, Lexemes.girl, Lexemes.cross, Lexemes.stone, Lexemes.child, Lexemes.boy, Lexemes.day,
  Lexemes.road, Lexemes.obstacle, Lexemes.state]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [auto, auton, hanet, kenet, meidat, teidat, heidat, maitoa, vetta,
  perhetta, autossa, autosta, autoon, maahan, porvooseen, poydalla, poydalta, poydalle, opettajana,
  opettajaksi, vaimoineni, passitta, jalan, kirjani, kirjasi, kirjansa, pullo, pullossa, pulloni,
  pullostani, hyllyssa, hyllylla, hyllysi, hyllyllesi, taloon, hyllynsa, kadessani, kateen, kateesi,
  katta, sanoa, syoda, juosta, juostaksemme, sanoessani, syodessamme, juosten, syomalla, sanomatta,
  sanomaan, puhuaksesi, puhumalla, autollani, autostasi, autooni, laukkuni, laukkusi, laukkunsa_3sg,
  laukkumme, laukkunne, laukkunsa_3pl, taloaan, vieraanaan, saadakseen, talossaan, autollaan,
  isalleen, aidiltaan, aitiaan, talonsa, autonsa, isaansa, aitinsa, sanoakseni, elaaksemme,
  tavataksesi, juodakseen, ollaksenne, lepaamassa, lepaamaan, vetamalla, mainitsematta, tekemasta,
  tuleman, pullot, pullokin, pulloista, pullossahan, pullotkin, pullossasiko, pulloissamme,
  pulloistakaan, pulloissannekin, hyllyltako, hyllytko, hyllynhan, talonsako, hyllyillamme, kasi,
  kadet, kasissammehan, lepaamaanko, vetamallakin, mainitsemattakaan, oppiakseenhan, maatamme,
  poikannekin, aidiltanihan, isallesiko, maahamme, perhettaan, talojaan, renkaitaan, paataan,
  taloansa, kalansa, kalaansa_ill, kalaansa_part, kaloihinsa, taloissa, taloihin, taloina, taloille,
  taloiksi, hyllyja, hyllyjen, pulloja, pullojen, tyttoja, tyttojen, pulloissa, maissa, risteissa,
  kivissa, lapsia, talojen, poikia, poikien, kirjoja, kirjojen, paivia, paivien, kasien, maita,
  maiden, maitten, teita, teiden, esteitten, valtioiden, kalojensa]

/-- Every form a source marks, as marginal, questionable, unacceptable or ungrammatical. -/
def marked : List (Form Cell) := []

/-- Every relation the sources assert between forms. -/
def relations : List (FormRelation (Form Cell)) := []

end Karlsson2017.Wordlist
