module

public import Linglib.Languages.Japanese.Morphs
public import Linglib.Semantics.Quantifier.Determiner
public import Linglib.Syntax.Category.Determiner.IndeterminateQuantifier
public import Linglib.Semantics.Quantifier.Global
public import Linglib.Languages.Japanese.Pronouns
public import Linglib.Languages.Japanese.Classifiers

/-!
# Japanese quantifiers

Japanese has no articles, and most of its quantifiers are built from an indeterminate pronoun of
`Japanese.Pronouns` (*dare* 'who', *dono* 'which', *nan-* 'how many') and a particle, *ka* for the
existential (*dare-ka* 'someone') and *mo* for the universal (*dare-mo* 'everyone', *dono* N *mo*
'every N'). The particles have the forms of the coordinators *ka* 'or' and *mo* 'and', the second
also that of the additive particle. The
remaining quantifiers are words of their own, *subete* 'all', *hotondo* 'most' and *ryōhō*
'both'. Numeral quantifiers such as *nan-nin-ka* 'several people'
float away from their noun phrase, and *dare-mo* under clausemate negation is the negative
indefinite of `Languages/Japanese/PolarityItems.lean`. The demonstrative determiners *kono*, *sono*
and *ano* are Tsujimura's ko-so-a series before a noun.

## Main definitions

* `Japanese.Determiners.indefinites`: the indeterminate quantifiers.
* `Japanese.Determiners.quantityWords`: the quantifiers that are words of their own.
* `Japanese.Determiners.inventory`: the determiner inventory, quantifiers and demonstratives.

## References

* [chierchia-1998]
* [kratzer-shimoyama-2002]
* [shimoyama-2006]
* [tsujimura-2014]
-/

@[expose] public section

namespace Japanese.Determiners

open Quantifier
open scoped Denotes

universe u

/-- *Dare-ka* is 'someone'. -/
def dareKa : IndeterminateQuantifier :=
  { indeterminate := Pronouns.dare, particle := Morphs.ka, readings := {.some} }

/-- *Dare-mo* is 'everyone'. -/
def dareMo : IndeterminateQuantifier :=
  { indeterminate := Pronouns.dare, particle := Morphs.mo, readings := {.every} }

/-- *Dono* N *mo* is 'every N'. -/
def donoMo : IndeterminateQuantifier :=
  { indeterminate := Pronouns.dono, particle := Morphs.mo, readings := {.every} }

/-- *Nan-nin-ka* is 'several people', with the classifier *-nin*. -/
def nanNinKa : IndeterminateQuantifier :=
  { indeterminate := Pronouns.nan, particle := Morphs.ka, classifier := some Classifiers.nin }

/-- `indefinites` lists the indeterminate quantifiers. -/
def indefinites : List IndeterminateQuantifier := [dareKa, dareMo, donoMo, nanNinKa]

/-- *Subete* 'all', read as `every`. -/
def subete : QuantificationalDeterminer := { form := "subete", readings := {.every} }

/-- *Hotondo* 'most', read as `most`. -/
def hotondo : QuantificationalDeterminer := { form := "hotondo", readings := {.most} }

/-- *Ryōhō* 'both', read as `both`. -/
def ryoho : QuantificationalDeterminer := { form := "ryōhō", readings := {.both} }

/-- The quantifiers that are words of their own. -/
def quantityWords : List QuantificationalDeterminer := [subete, hotondo, ryoho]

/-- この *kono* 'this (N)', near the speaker ([tsujimura-2014] (24)). -/
def kono : DemonstrativePronoun :=
  { form := "kono", ontology := {.determiner}, deixis := Pronouns.kore.deixis }

/-- その *sono* 'that (N)', near the listener, with the so-series' further reading slightly
removed from both participants unrecorded ([tsujimura-2014] (24)). -/
def sono : DemonstrativePronoun :=
  { form := "sono", ontology := {.determiner}, deixis := Pronouns.sore.deixis }

/-- あの *ano* 'that (N)', far from both participants ([tsujimura-2014] (24)). -/
def ano : DemonstrativePronoun :=
  { form := "ano", ontology := {.determiner}, deixis := Pronouns.are.deixis }

/-- The demonstrative determiners. -/
def allDemonstratives : List DemonstrativePronoun := [kono, sono, ano]

/-- The determiner inventory has quantifiers and demonstratives, there being no articles. -/
def inventory : Determiner.Inventory :=
  indefinites.map (.quantifier ·.toQuantifier) ++
    quantityWords.map .quantifier ++ allDemonstratives.map .demonstrative

theorem denote_dareKa :
    (⟦dareKa.toQuantifier⟧ : Set Det.Family.{u}) = {Det.Family.some} :=
  QuantificationalDeterminer.denote_eq_singleton (s := .some) rfl

theorem denote_dareMo :
    (⟦dareMo.toQuantifier⟧ : Set Det.Family.{u}) = {Det.Family.every} :=
  QuantificationalDeterminer.denote_eq_singleton (s := .every) rfl

end Japanese.Determiners
