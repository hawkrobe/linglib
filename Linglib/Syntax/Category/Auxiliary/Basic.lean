/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.Sublists
public import Linglib.Morphology.Inflection.Paradigm.Agreement
public import Linglib.Morphology.Word.Features
public import Linglib.Semantics.Evidentiality.Term
public import Linglib.Semantics.Modality.ModalItem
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
for with the features those cells share, and an auxiliary in one of its uses, its finite
paradigms and its other forms with the nonfinite form it determines in the next verb. It also
provides the entry of a modal auxiliary, an auxiliary that is also a modal item, expressing
force–flavor pairs. Per-language language
files supply the entries. A modal auxiliary may also mark the source of information, as German
*sollen* reports a rumour; since its main meaning is modal, that evidential extension makes it
an evidentiality strategy.

## Main declarations

* `Auxiliary.Form`: the entry, a form of an auxiliary.
* `Word.Features.finite`, `Word.Features.nonfinite`: the features of a finite form, and the
  nonfinite form that the features of a token mark.
* `Auxiliary.Construction`: an auxiliary verb construction, an auxiliary with the form it
  determines in the next verb, with `Construction.forms`, its forms, `Construction.words`, its
  finite tokens, and `Construction.finite?`, its finite form for a subject.
* `Auxiliary.Construction.CanPrecede`: the second auxiliary has the form the first determines.
* `Auxiliary.Construction.IsSequence`: forms that realize some of a list of auxiliaries in its
  order, the first in a primary form and each later one in the form its predecessor determines.
* `Auxiliary.Governs`: a form of an auxiliary governs a form in the nonfinite form the auxiliary
  determines.
* `ModalAuxiliary`: the entry of an auxiliary that is a modal item.
* `ModalAuxiliary.toEvidential`, `ModalAuxiliary.strategies`: the evidential extension of a
  modal auxiliary, and the strategies among a list of them.

## Implementation notes

An entry is a word form, not a lexeme: English *can* and *could* are two entries, as they are
two expressions of modal meaning, and English *were* is two, the preterite and the irrealis. A
syncretic entry, English *are* of the second person and the plurals, carries no person or
number, and the cells it realizes are read off the paradigm that has it. The finite forms of
an auxiliary in one use are computed from its paradigms, each form once with the agreement
features that the cells it realizes share. The progressive and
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

/-- The features of a finite form in a tense, and in a mood where the language marks one. -/
def Word.Features.finite (tense : UD.Tense) (mood : Option UD.Mood := none) : Features :=
  .of (verbForm := some .Fin) (tense := some tense) (mood := mood)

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

namespace Auxiliary

/-- A form of an auxiliary: a word form in the cells it is entered for, with the features those
cells share. -/
structure Form where
  form : String
  /-- The features the cells of the entry share. -/
  features : Features := .of

instance : DecidableEq Form := fun a b ↦
  decidable_of_iff (a.form = b.form ∧ a.features = b.features) <| by
    cases a; cases b; simp

/-- An auxiliary verb construction: a particular auxiliary in combination with a lexical verb
in a particular form, as English *be* with the gerund-participle in the progressive and with the
past participle in the passive ([anderson-2006a]). It holds the auxiliary, by its finite
paradigms and its other forms, and the nonfinite form it determines in the next verb. -/
structure Construction where
  /-- The finite paradigms of the auxiliary in this use, each with the features its forms share
  beside those of agreement, the tense and the mood it is for among them. -/
  finite : List (Features × Agreement.Paradigm String) := []
  /-- The forms entered one by one: the nonfinite forms, and the finite forms of no paradigm. -/
  others : List Form := []
  /-- The nonfinite form the auxiliary determines in the next verb. -/
  determines : Nonfinite

namespace Construction

instance : DecidableEq Construction := fun c c' ↦
  decidable_of_iff
    (c.finite = c'.finite ∧ c.others = c'.others ∧ c.determines = c'.determines) <| by
    cases c; cases c'; simp

/-- The finite forms of the auxiliary: each form of each paradigm once, with the features of the
paradigm and the agreement features its cells share. -/
def finiteForms (c : Construction) : List Form :=
  c.finite.flatMap fun p ↦ p.2.entries.map fun e ↦ ⟨e.2, p.1.withAgreement e.1⟩

/-- The forms of the auxiliary in this use. -/
def forms (c : Construction) : List Form := c.finiteForms ++ c.others

/-- The finite tokens of the auxiliary, one in each cell of each paradigm. -/
def words (c : Construction) : List Word := c.finite.flatMap fun p ↦ p.2.words .AUX p.1

/-- The form of the paradigm with the features `f` for a subject with the agreement features
`x`. -/
def finite? (c : Construction) (f : Features) (x : Agreement.Features) : Option String :=
  (c.finite.lookup f).bind (·.realize x)

/-- The form of the auxiliary in a nonfinite form, if it has one. -/
def form? (c : Construction) (n : Nonfinite) : Option String :=
  (c.forms.find? (·.features.nonfinite = some n)).map (·.form)

/-- `c.CanPrecede c'` when the auxiliary of `c'` has the form that the auxiliary of `c`
determines. -/
def CanPrecede (c c' : Construction) : Prop :=
  ∃ b ∈ c'.forms, b.features.nonfinite = some c.determines

instance (c c' : Construction) : Decidable (c.CanPrecede c') :=
  inferInstanceAs (Decidable (∃ b ∈ c'.forms, _))

/-- `Realizes cs l n m` when the forms `l` are forms of the auxiliaries `cs` one by one, the
first in the form `n` and each later one in the form its predecessor determines, and `m` is the
form the last determines, or `n` when there is none. The form `none` is a primary form. -/
def Realizes : List Construction → List Form → Option Nonfinite → Option Nonfinite → Prop
  | [], [], n, m => n = m
  | c :: cs, a :: l, n, m =>
    a ∈ c.forms ∧ a.features.nonfinite = n ∧ Realizes cs l (some c.determines) m
  | _, _, _, _ => False

instance : ∀ (cs : List Construction) (l : List Form) (n m : Option Nonfinite),
    Decidable (Realizes cs l n m)
  | [], [], _, _ => inferInstanceAs (Decidable (_ = _))
  | c :: cs, _ :: l, _, m =>
    haveI := instDecidableRealizes cs l (some c.determines) m
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | [], _ :: _, _, _ | _ :: _, [], _, _ => inferInstanceAs (Decidable False)

/-- The forms `l` are a sequence of auxiliaries with the order `S` before a verb in the form
`m` when they realize some of the auxiliaries of `S` in its order, the first in a primary form.
-/
def IsSequence (S : List Construction) (l : List Form) (m : Option Nonfinite) : Prop :=
  ∃ cs ∈ S.sublists, Realizes cs l none m

instance (S : List Construction) (l : List Form) (m : Option Nonfinite) :
    Decidable (IsSequence S l m) :=
  inferInstanceAs (Decidable (∃ cs ∈ S.sublists, _))

/-- With no auxiliary the verb is in a primary form. -/
@[simp] theorem isSequence_nil {S : List Construction} {m : Option Nonfinite} :
    IsSequence S [] m ↔ m = none := by
  refine ⟨fun ⟨cs, _, h⟩ ↦ ?_, fun h ↦ ⟨[], List.mem_sublists.2 (List.nil_sublist _), h ▸ rfl⟩⟩
  cases cs with
  | nil => exact h.symm
  | cons => exact h.elim

/-- The first auxiliary of a sequence is in a primary form. -/
theorem IsSequence.nonfinite_head {S : List Construction} {a : Form} {l : List Form}
    {m : Option Nonfinite} (h : IsSequence S (a :: l) m) : a.features.nonfinite = none := by
  obtain ⟨cs, _, h⟩ := h
  cases cs with
  | nil => exact h.elim
  | cons => exact h.2.1

end Construction

variable {C : List Construction} {a b : Form}

/-- Among the constructions `C`, the form `a` governs the form `b` when `a` is a form of an
auxiliary that determines the nonfinite form `b` is in. -/
def Governs (C : List Construction) (a b : Form) : Prop :=
  ∃ c ∈ C, a ∈ c.forms ∧ b.features.nonfinite = some c.determines

instance (C : List Construction) (a b : Form) : Decidable (Governs C a b) :=
  inferInstanceAs (Decidable (∃ c ∈ C, _ ∧ _))

/-- A form in no nonfinite form is governed by none. -/
theorem not_governs_of_nonfinite_eq_none (h : b.features.nonfinite = none) : ¬Governs C a b :=
  fun ⟨_, _, _, hn⟩ ↦ by simp [h] at hn

theorem Construction.Realizes.isChain_governs {cs : List Construction} (hC : ∀ c ∈ cs, c ∈ C) :
    ∀ {l : List Form} {n m : Option Nonfinite}, Realizes cs l n m → l.IsChain (Governs C) := by
  induction cs with
  | nil => rintro (_ | _) _ _ h <;> first | exact .nil | exact h.elim
  | cons c cs ih =>
    rintro (_ | ⟨_, l⟩) _ _ h
    · exact .nil
    · obtain ⟨ha, -, h⟩ := h
      have hl := ih (fun c' hc' ↦ hC c' (List.mem_cons_of_mem _ hc')) h
      cases l with
      | nil => exact .singleton _
      | cons b l =>
        cases cs with
        | nil => exact h.elim
        | cons c' cs =>
          exact List.isChain_cons_cons.2 ⟨⟨c, hC c List.mem_cons_self, ha, h.2.1⟩, hl⟩

/-- In a sequence of auxiliaries each form governs the next. -/
theorem Construction.IsSequence.isChain_governs {l : List Form} {m : Option Nonfinite}
    (h : Construction.IsSequence C l m) : l.IsChain (Governs C) :=
  let ⟨_, hcs, h⟩ := h
  h.isChain_governs fun _ hc ↦ (List.mem_sublists.1 hcs).subset hc

end Auxiliary

/-- A modal auxiliary: an auxiliary that is a modal item, with the force–flavor pairs it
expresses. -/
structure ModalAuxiliary extends Auxiliary.Form, ModalItem where
  /-- The information sources the auxiliary's evidential extension covers, empty when it has
  none. -/
  evidential : Finset Evidential.Parameter := ∅
  deriving DecidableEq

attribute [coe] ModalAuxiliary.toForm

instance : CoeOut ModalAuxiliary Auxiliary.Form := ⟨ModalAuxiliary.toForm⟩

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
