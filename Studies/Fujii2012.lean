/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Studies.Landau2004
public import Linglib.Data.Examples.Fujii2012
public import Linglib.Data.Examples.Gloss
public import Linglib.Languages.Japanese.Morph

/-!
# Fujii (2012): On the Calculus of Control and Lack of Overt Agreement Morphology

Fujii asks what a calculus of control built on semantic tense and agreement can say about a
language with no agreement morphology, as Japanese is. He takes the calculus in the form that
reads the inflectional head alone: a head positive for both features licenses a lexical subject,
and any negative value gives obligatory control. This is Landau's calculus for a clause whose
complementizer has neither feature.

The question is what value of agreement a Japanese clause has, and he considers three answers.
Reading the value off whether the clause is controlled would leave the calculus predicting
nothing. Saying that the language has no agreement feature fails in both versions of the calculus.
Where nominative case needs both features positive, no clause assigns it and every clause is
controlled. Under Landau's rule a head without the feature is assigned no value, so that either
kind of subject is licensed in every clause and controlled clauses are not told from uncontrolled
ones.

His own answer replaces agreement by a feature `[Infl]` that also registers tense morphology. A
head is `[+Infl]` where its clause takes both tense markers, the non-past *-ru* and the past
*-ta*, and `[−Infl]` where one of them is blocked. The head is `[+T]` where the complement and the
matrix clause take conflicting time adverbs. Both values are computed here from the examples: the
complements of *tikau* 'swear' and *kuyamu* 'regret' come out `[+T, −Infl]`, that of *hazimeru*
'begin' `[−T, −Infl]` and that of *kangaeru* 'think' `[+T, +Infl]`. The calculus then gives
obligatory control for a predicate exactly where the examples that test the binding of its null
subject are unacceptable. The computed head of each predicate is the inflectional head of Landau's
clause of the tense its complement has, with `[Infl]` in the place of agreement.

The calculus has two ways to obligatory control, a negative `[Infl]` and a negative `[T]` beside
a positive `[Infl]`. No complement here is of the second kind: the untensed one takes one marker
only. So control goes with a blocked marker alone, and `[T]`, which the calculus treats as
independent of `[Infl]`, does not enter the prediction.

## Implementation notes

The calculus on the inflectional head is stated on [landau-2004]'s rule, whose value at a head
with both features is their conjunction. Nominative assignment is the condition of the variant of
the calculus attributed to Nunes and to Boeckx, Hornstein and Nunes.

The tense marker of a complement is the inflection that the last suffix of its predicate realizes
after its stem, by the realization of the Japanese verb suffixes, and not what the gloss line
says. A predicate takes a marker when some
acceptable example has it, and blocks one when an example testing the marker is ungrammatical;
with neither, `[Infl]` is left without a value, as for *kessinsuru* 'decide', which occurs in one
example.

## TODO

The complements with no tense marker are not formalized: the mood complements and the bare
complements of complex predicates, which are `[−Infl]` because neither marker can occur. No
example tests the binding of their null subjects, nor that of the complement of *hazimeru*. The
examples testing strict and non-*de se* readings are not encoded.

## References

* [fujii-2012]
* [landau-2004]
-/

@[expose] public section

namespace Fujii2012

open Landau2004
open Examples (Example Lexeme)
open Japanese.Verb (Exponent)

/-- The calculus on the inflectional head: obligatory control is licensed by a head with both
features unless both are positive. -/
def HasOC (h : Finiteness.Head) : Prop := h.r = some false

instance (h : Finiteness.Head) : Decidable (HasOC h) := inferInstanceAs (Decidable (_ = _))

theorem hasOC_iff (t agr : Bool) : HasOC ⟨some t, some agr⟩ ↔ ¬ (t = true ∧ agr = true) := by
  cases t <;> cases agr <;> decide

/-- The calculus on the inflectional head is Landau's for a clause whose complementizer has
neither feature: such a clause licenses PRO and no referential subject exactly when its
inflectional head gives obligatory control. -/
theorem hasOC_iff_licenses (h : Finiteness.Head) :
    HasOC h ↔ (⟨h, ⟨none, none⟩⟩ : Finiteness).Licenses false ∧
      ¬ (⟨h, ⟨none, none⟩⟩ : Finiteness).Licenses true := by
  rw [Finiteness.licenses_false_and_not_licenses_true_iff, HasOC]
  change h.r = some false ↔ h.r.or none = some false ∧ h.r ≠ none
  rcases h.r with _ | _ | _ <;> decide

/-- Nominative case is assigned by a head positive for both features. -/
def AssignsNominative (h : Finiteness.Head) : Prop := h.tense = some true ∧ h.agr = some true

-- so that every clause of a language without the feature would be controlled
theorem not_assignsNominative (t : Option Bool) : ¬ AssignsNominative ⟨t, none⟩ :=
  fun h ↦ nomatch h.2

theorem r_eq_none (t : Option Bool) : (⟨t, none⟩ : Finiteness.Head).r = none :=
  Option.map₂_none_right _ _

/-- A clause neither of whose heads has an agreement feature licenses PRO and a referential subject
alike by Landau's rule, whatever the tense of the heads. -/
theorem licenses (t t' : Option Bool) (s : Bool) :
    (⟨⟨t, none⟩, ⟨t', none⟩⟩ : Finiteness).Licenses s :=
  Finiteness.licenses_of_r_eq_none (r_eq_none t) (r_eq_none t')

/-! ### The Japanese complements -/

/-- The tense marker of the complement of an example, the inflection its predicate ends in. -/
def Examples.Example.marker? (x : Example) : Option (Exponent .inflection) :=
  ((x.datum.spans.filter (Examples.label? · = some .complement)).flatMap
    (·.words x.datum)).head?.bind fun w ↦
      w.morphs.getLast?.bind (Exponent.ofForm? w.morphs.dropLast.flatten)

/-- A predicate takes a tense marker in its complement when some acceptable example has it. -/
def Takes (l : Lexeme) (m : Exponent .inflection) : Prop :=
  ∃ x : Example, l ∈ x.lexemes .matrix ∧ x.marker? = some m ∧ x.datum.judgment = .acceptable

/-- A predicate blocks a tense marker in its complement when an example testing the marker is
ungrammatical. -/
def Blocks (l : Lexeme) (m : Exponent .inflection) : Prop :=
  ∃ x : Example, x.diagnostic = some .markerChoice ∧ l ∈ x.lexemes .matrix ∧
    x.marker? = some m ∧ x.datum.judgment = .ungrammatical

instance (l : Lexeme) (m : Exponent .inflection) : Decidable (Takes l m) :=
  inferInstanceAs (Decidable (∃ _, _))

instance (l : Lexeme) (m : Exponent .inflection) : Decidable (Blocks l m) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- `[Infl]` on the head of a predicate's complement: positive where the complement takes both
tense markers, negative where one of them is blocked. -/
def infl (l : Lexeme) : Option Bool :=
  if Takes l .u ∧ Takes l .ta then some true
  else if Blocks l .u ∨ Blocks l .ta then some false else none

/-- A predicate's complement passes or fails the tense mismatch test when an example setting
conflicting time adverbs in the complement and the matrix clause has the judgment `j`. -/
def Mismatch (l : Lexeme) (j : Judgment) : Prop :=
  ∃ x : Example, x.diagnostic = some .tenseMismatch ∧ l ∈ x.lexemes .matrix ∧ x.datum.judgment = j

instance (l : Lexeme) (j : Judgment) : Decidable (Mismatch l j) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- `[T]` on the head of a predicate's complement: positive where the complement and the matrix
clause take conflicting time adverbs, negative where they cannot. -/
def tense (l : Lexeme) : Option Bool :=
  if Mismatch l .acceptable then some true
  else if Mismatch l .ungrammatical then some false else none

/-- The inflectional head of a predicate's complement. -/
def head (l : Lexeme) : Finiteness.Head := ⟨tense l, infl l⟩

-- every example names one predicate and its complement ends in a tense marker
theorem length_lexemes_matrix : ∀ x : Example, (x.lexemes .matrix).length = 1 := by decide

theorem isSome_marker? : ∀ x : Example, x.marker?.isSome := by decide

-- the examples of a predicate do not conflict
theorem not_takes_and_blocks :
    ∀ l, ¬ (Takes l .u ∧ Blocks l .u) ∧ ¬ (Takes l .ta ∧ Blocks l .ta) := by decide

theorem not_mismatch_acceptable_and_ungrammatical :
    ∀ l, ¬ (Mismatch l .acceptable ∧ Mismatch l .ungrammatical) := by decide

theorem head_eq :
    head .tikau = ⟨some true, some false⟩ ∧ head .kuyamu = ⟨some true, some false⟩ ∧
      head .hazimeru = ⟨some false, some false⟩ ∧ head .kangaeru = ⟨some true, some true⟩ ∧
      head .kessinsuru = ⟨some true, none⟩ := by
  decide

/-- The calculus gives obligatory control for the complement of a predicate exactly where an
example testing the binding of its null subject is not acceptable. -/
theorem hasOC_head_iff : ∀ x : Example,
    x.diagnostic = some .longDistance ∨ x.diagnostic = some .cCommand →
      ∀ l ∈ x.lexemes .matrix, (HasOC (head l) ↔ x.datum.judgment ≠ .acceptable) := by
  decide

/-- The tense of a predicate's complement: that of *hazimeru* 'begin' is untensed, those of
*tikau* 'swear', *kuyamu* 'regret' and *kessinsuru* 'decide' have dependent tense, and that of
*kangaeru* 'think' independent tense. -/
def Examples.Lexeme.tense : Lexeme → EmbeddedTense
  | .hazimeru => .anaphoric
  | .tikau | .kuyamu | .kessinsuru => .dependent
  | .kangaeru => .independent

/-- The head computed from the examples of a predicate is the inflectional head of Landau's
clause of the tense of its complement, with `[Infl]` for agreement. -/
theorem head_eq_toFiniteness : ∀ l : Lexeme, head l = (l.tense.toFiniteness (infl l) none).i := by
  decide

-- no untensed complement takes both markers
theorem infl_eq_false_of_tense_eq_false :
    ∀ l : Lexeme, tense l = some false → infl l = some false := by
  decide

/-- On these predicates the calculus gives obligatory control exactly where a tense marker is
blocked, whatever the tense of the complement. -/
theorem hasOC_head_iff_infl : ∀ l : Lexeme, HasOC (head l) ↔ infl l = some false := by
  decide

end Fujii2012
