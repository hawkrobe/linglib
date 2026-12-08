/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.Sections
public import Linglib.Languages.English.Auxiliaries
public import Linglib.Languages.English.Verbs.Levin
public import Linglib.Data.Examples.HuddlestonPullum2002
public import Linglib.Data.Examples.Readers
public import Linglib.Data.Examples.Gloss

/-!
# Combinations of English auxiliary verbs

An English verb group has up to four auxiliaries before its lexical verb, in the order modal,
perfect *have*, progressive *be*, passive *be*, and each auxiliary determines the inflectional
form of the verb after it. The first verb of the group is in a primary form. A string of verb
forms is such a group when its auxiliaries realize some of the four in that order, the first in
a primary form and each later one in the form its predecessor determines, and the lexical verb
is in the form the last auxiliary determines.

This file reads the verb group of each example from the spans the rows mark and proves that an
example is acceptable exactly when its verbs are such a group. The sixteen groups of the
grammar's table are among the examples. Two of the starred examples are excluded for different
reasons: in *had could win* the modal has no past participle, and in *is having read* each form
is the one its predecessor determines and only the order is violated.

## Main declarations

* `HuddlestonPullum2002.Examples.Example.Parses`: the verbs of an example are a verb group.
* `HuddlestonPullum2002.judgment_acceptable_iff_parses`: an example is acceptable exactly when
  its verbs are a verb group.

## Implementation notes

* A span names the lexeme its word is a form of. The entry is found among the forms of that
  lexeme by the spelling of the word, so *have* after a modal is read as the plain form and
  *have* after a subject as the plain present.
* Only examples whose verbs are modals, *have*, *be* and a lexical verb are recorded. The
  examples with *do* and with aspectual *use* are not.

## References

* [huddleston-pullum-2002]
-/

@[expose] public section

namespace HuddlestonPullum2002

open English English.Auxiliaries Auxiliary Auxiliary.Construction
open Tense.Form (Nonfinite)

/-- The forms of the auxiliary that a lexeme of the rows names. A lexical verb has none. -/
def Examples.Lexeme.auxiliaryForms : Examples.Lexeme → List Auxiliary.Form
  | .will => [↑Auxiliaries.will, ↑would]
  | .can => [↑Auxiliaries.can, ↑could]
  | .may => [↑Auxiliaries.may, ↑might]
  | .haveVerb => perfect.forms
  | .beVerb => progressive.forms ++ passive.forms
  | _ => []

/-- The lexical verb that a lexeme of the rows names. -/
def Examples.Lexeme.verb? : Examples.Lexeme → Option Verbs.Verb
  | .take => some Verbs.take
  | .win => some Verbs.win
  | .read => some Verbs.read
  | .swim => some Verbs.swim
  | .help => some Verbs.help
  | .eat => some Verbs.eat
  | _ => none

/-- The spellings of a lexical verb in an inflectional form, the primary forms under `none`. -/
def forms (v : Verbs.Verb) : Option Nonfinite → List String
  | none => [v.realize .thirdSg, v.realize .plainPresent, v.realize .past]
  | some .infinitive => [v.realize .base]
  | some .presentParticiple => [v.realize .presentParticiple]
  | some .pastParticiple => [v.realize .pastParticiple]

namespace Examples.Example

variable (x : Examples.Example)

/-- The entries that each auxiliary span of the example can be, in order: the forms of the
lexeme the span names that are written as its word. -/
def auxiliaries : List (List Auxiliary.Form) :=
  (x.datum.spans.filter (Examples.label? · = some .auxiliary)).map fun sp ↦
    ((Examples.lexeme? sp).elim [] (·.auxiliaryForms)).filter fun a ↦
      Gloss.tokens a.form = (sp.words x.datum).map (·.wordform)

/-- The lexical verb of the example is written as its form `m`. -/
def VerbIn (m : Option Nonfinite) : Prop :=
  ∀ sp ∈ x.datum.spans, Examples.label? sp = some .verb →
    ∃ v ∈ (Examples.lexeme? sp).bind (·.verb?), ∃ f ∈ forms v m,
      Gloss.tokens f = (sp.words x.datum).map (·.wordform)

instance (m : Option Nonfinite) : Decidable (x.VerbIn m) :=
  inferInstanceAs (Decidable (∀ sp ∈ _, _))

/-- The verbs of the example are a verb group: its auxiliaries are a sequence of auxiliaries in
the English order, and its lexical verb is in the form they determine. -/
def Parses : Prop :=
  ∃ l ∈ x.auxiliaries.sections, ∃ m ∈ [none, some Nonfinite.infinitive, some .presentParticiple,
    some .pastParticiple], IsSequence sequence l m ∧ x.VerbIn m

instance : Decidable x.Parses := inferInstanceAs (Decidable (∃ l ∈ _, _))

end Examples.Example

/-! ### The words of the rows -/

theorem auxiliaryForms_subset : ∀ l : Examples.Lexeme, ∀ a ∈ l.auxiliaryForms,
    a ∈ sequence.flatMap (·.forms) := by
  decide

-- every span is written as a form of the lexeme it names
theorem spans_written : ∀ x : Examples.Example,
    (∀ c ∈ x.auxiliaries, c ≠ []) ∧ ∃ m ∈ [none, some Nonfinite.infinitive,
      some .presentParticiple, some .pastParticiple], x.VerbIn m := by
  decide +kernel

-- no word written as a form of an auxiliary goes unmarked
theorem auxiliaries_marked : ∀ x : Examples.Example,
    (x.datum.glossedWords.filter fun w ↦
      ∃ a ∈ sequence.flatMap (·.forms), Gloss.tokens a.form = [w.wordform]).length =
        x.auxiliaries.length := by
  decide +kernel

/-! ### The judgments -/

/-- An example is acceptable exactly when its verbs are a verb group. -/
theorem judgment_acceptable_iff_parses :
    ∀ x : Examples.Example, x.datum.judgment = .acceptable ↔ x.Parses := by
  decide +kernel

/-- In *is having read* each form is the one its predecessor determines, and the forms are not
a sequence of auxiliaries: the perfect does not follow the progressive. -/
theorem isChain_governs_is_having :
    [is_, having].IsChain (Governs sequence) ∧ ∀ m, ¬IsSequence sequence [is_, having] m :=
  ⟨by decide, by rintro (_ | _ | _ | _) <;> decide⟩

/-- In *had could win* the modal is not in the form perfect *have* determines. -/
theorem not_governs_had_could : ¬Governs sequence had could :=
  not_governs_of_nonfinite_eq_none rfl

end HuddlestonPullum2002
