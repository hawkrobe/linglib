/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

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

This file provides the entry of a member of such a class, a word form in the cells it is entered
for with the features those cells share, and an auxiliary in one of its uses, its forms with the
nonfinite form it determines in the next verb. It also provides the entry of a modal auxiliary,
an auxiliary that is also a modal item, expressing force–flavor pairs. Per-language language
files supply the entries. A modal auxiliary may also mark the source of information, as German
*sollen* reports a rumour; since its main meaning is modal, that evidential extension makes it
an evidentiality strategy.

## Main declarations

* `Auxiliary`: the entry.
* `Word.Features.nonfinite`: the nonfinite form that the features of a token mark.
* `Auxiliary.Construction`: an auxiliary in one of its uses.
* `Auxiliary.Construction.CanPrecede`: the second auxiliary has the form the first determines.
* `Auxiliary.Governs`: a form of an auxiliary governs a form in the nonfinite form the auxiliary
  determines.
* `ModalAuxiliary`: the entry of an auxiliary that is a modal item.
* `ModalAuxiliary.toEvidential`, `ModalAuxiliary.strategies`: the evidential extension of a
  modal auxiliary, and the strategies among a list of them.

## Implementation notes

An entry is a word form, not a lexeme: English *can* and *could* are two entries, as they are
two expressions of modal meaning, and English *were* is two, the preterite and the irrealis. A
syncretic entry, English *are* of the second person and the plurals, carries no person or
number, and the cells it realizes are read off the paradigm that has it. The progressive and
the passive of English are entered as two auxiliaries that share the forms of *be*, each
determining one form. A participle is told from the other by its tense, as in the Universal
Dependencies annotation of English, and a gerund marks no nonfinite form here. The evidential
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
share. -/
structure Auxiliary where
  form : String
  /-- The features the cells of the entry share. -/
  features : Features := .of
  deriving DecidableEq

namespace Auxiliary

/-- An auxiliary in one of its uses, as the perfect, the progressive or the passive of English:
the forms it has in that use and the nonfinite form it determines in the next verb. -/
structure Construction where
  /-- The forms of the auxiliary in this use. -/
  forms : List Auxiliary
  /-- The nonfinite form the auxiliary determines in the next verb. -/
  determines : Nonfinite
  deriving DecidableEq

namespace Construction

/-- The form of the auxiliary in a nonfinite form, if it has one. -/
def form? (c : Construction) (n : Nonfinite) : Option String :=
  (c.forms.find? (·.features.nonfinite = some n)).map (·.form)

/-- `c.CanPrecede c'` when the auxiliary of `c'` has the form that the auxiliary of `c`
determines. -/
def CanPrecede (c c' : Construction) : Prop :=
  ∃ b ∈ c'.forms, b.features.nonfinite = some c.determines

instance (c c' : Construction) : Decidable (c.CanPrecede c') :=
  inferInstanceAs (Decidable (∃ b ∈ c'.forms, _))

end Construction

variable {C : List Construction} {a b : Auxiliary}

/-- Among the constructions `C`, the form `a` governs the form `b` when `a` is a form of an
auxiliary that determines the nonfinite form `b` is in. -/
def Governs (C : List Construction) (a b : Auxiliary) : Prop :=
  ∃ c ∈ C, a ∈ c.forms ∧ b.features.nonfinite = some c.determines

instance (C : List Construction) (a b : Auxiliary) : Decidable (Governs C a b) :=
  inferInstanceAs (Decidable (∃ c ∈ C, _ ∧ _))

/-- A form in no nonfinite form is governed by none. -/
theorem not_governs_of_nonfinite_eq_none (h : b.features.nonfinite = none) : ¬Governs C a b :=
  fun ⟨_, _, _, hn⟩ ↦ by simp [h] at hn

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
