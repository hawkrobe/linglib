/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.List.Chain
public import Linglib.Morphology.Word.Features
public import Linglib.Semantics.Evidentiality.Term
public import Linglib.Semantics.Modality.Typology
public import Linglib.Syntax.Category.Verb.Tense

/-!
# Auxiliary

An auxiliary verb is an element on the continuum from lexical verb to functional affix that,
somewhat bleached, expresses a verbal category, most often aspect or modality but also tense,
negative polarity or voice, and forms a single clause with a lexical verb. No language-
independent criterion separates it from a lexical verb, so the class is drawn language by
language, English's by the constructions of negation, inversion, code and emphasis.

Syntactically an auxiliary is a verb that takes a nonfinite complement, as *begin* does in *She
began writing a novel*. It determines the inflectional form of the next verb in the sequence: an
English modal the plain form, perfect *have* the past participle, progressive *be* the
gerund-participle and passive *be* the past participle. A verb can therefore follow an auxiliary
only in a nonfinite form. The English modals have only finite forms, so none follows another
auxiliary, where the German modals, which have infinitives, do.

This file provides the entry of a member of such a class: a word form in the cells it is entered
for, with the features those cells share and the nonfinite forms it determines in the next verb.
It also provides the entry of a modal auxiliary, an auxiliary that is also a modal item,
expressing force–flavor pairs. Per-language language files supply the entries. A modal auxiliary
may also mark the source of information, as German *sollen* reports a rumour; since its main
meaning is modal, that evidential extension makes it an evidentiality strategy.

## Main declarations

* `Auxiliary`: the entry.
* `Word.Features.nonfinite`: the nonfinite form that the features of a token mark.
* `Auxiliary.Governs`: the auxiliary determines a form that the features mark.
* `Auxiliary.notMem_tail_of_isChain`: in a sequence in which each auxiliary determines the form
  of the next, an auxiliary in no nonfinite form is the first.
* `ModalAuxiliary`: the entry of an auxiliary that is a modal item.
* `ModalAuxiliary.toEvidential`, `ModalAuxiliary.strategies`: the evidential extension of a
  modal auxiliary, and the strategies among a list of them.

## Implementation notes

An entry is a word form, not a lexeme: English *can* and *could* are two entries, as they are
two expressions of modal meaning, and English *were* is two, the preterite and the irrealis. A
syncretic entry, English *are* of the second person and the plurals, carries no person or
number, and the cells it realizes are read off the paradigm that has it. An entry that serves
two auxiliaries, as English *is* serves the progressive and the passive, determines the forms of
both. A participle is told from the other by its tense, as in the Universal Dependencies
annotation of English, and a gerund marks no nonfinite form here. The evidential
extension belongs to the auxiliary rather than to the modal item, since a modal adverb with an
evidential sense is a lexical means, neither an evidential nor a strategy.

## References

* [aikhenvald-2004]
* [anderson-2006a]
* [huddleston-pullum-2002]
-/

@[expose] public section

open Word (Features)
open Modality (ModalItem)
open Tense.Form (Nonfinite)

/-- The nonfinite form that the features of a token mark: the infinitive, or the present or the
past participle by its tense. -/
def Word.Features.nonfinite (f : Features) : Option Nonfinite :=
  match f .verbForm, f .tense with
  | some .Inf, _ => some .infinitive
  | some .Part, some .Pres => some .presentParticiple
  | some .Part, some .Past => some .pastParticiple
  | _, _ => none

theorem Word.Features.nonfinite_eq_none_of_fin {f : Features} (h : f .verbForm = some .Fin) :
    f.nonfinite = none := by
  simp [Word.Features.nonfinite, h]

/-- An auxiliary: a word form in the cells it is entered for, with the features those cells
share and the nonfinite forms it determines in the next verb. -/
structure Auxiliary where
  form : String
  /-- The features the cells of the entry share. -/
  features : Features := .of
  /-- The nonfinite forms the auxiliary determines in the next verb. -/
  governs : Finset Nonfinite
  deriving DecidableEq

namespace Auxiliary

variable {a : Auxiliary} {f : Features} {l : List Auxiliary}

/-- An auxiliary governs the features of a token when they mark a nonfinite form that it
determines in the next verb. -/
def Governs (a : Auxiliary) (f : Features) : Prop := ∃ n ∈ a.governs, f.nonfinite = some n

instance (a : Auxiliary) (f : Features) : Decidable (a.Governs f) :=
  inferInstanceAs (Decidable (∃ n ∈ a.governs, _))

theorem not_governs_of_nonfinite_eq_none (h : f.nonfinite = none) : ¬a.Governs f :=
  fun ⟨_, _, hn⟩ ↦ by simp [h] at hn

/-- In a sequence of auxiliaries each of which determines the form of the next, an auxiliary in
no nonfinite form is the first. -/
theorem notMem_tail_of_isChain (hl : l.IsChain fun a b ↦ a.Governs b.features)
    (ha : a.features.nonfinite = none) : a ∉ l.tail :=
  hl.notMem_tail fun _ ↦ not_governs_of_nonfinite_eq_none ha

end Auxiliary

/-- A modal auxiliary: an auxiliary that is a modal item, with the force–flavor pairs it
expresses. -/
structure ModalAuxiliary extends Auxiliary, ModalItem where
  /-- The information sources the auxiliary's evidential extension covers, empty when it has
  none. -/
  evidential : Finset Evidential.Parameter := ∅
  deriving DecidableEq

attribute [coe] ModalAuxiliary.toAuxiliary

instance : CoeOut ModalAuxiliary Auxiliary := ⟨ModalAuxiliary.toAuxiliary⟩

namespace ModalAuxiliary

/-- The evidential extension of a modal auxiliary: its form, with the sources the extension
covers. -/
def toEvidential (m : ModalAuxiliary) : Evidential :=
  { morphs := [.free m.form], covers := m.evidential }

/-- The evidentiality strategies among modal auxiliaries are the extensions of those that have
one. -/
def strategies (ms : List ModalAuxiliary) : List Evidential :=
  (ms.filter (·.evidential.Nonempty)).map toEvidential

end ModalAuxiliary
