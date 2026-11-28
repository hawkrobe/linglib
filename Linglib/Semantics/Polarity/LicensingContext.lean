/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module
public import Linglib.Semantics.Polarity.Item
public import Linglib.Semantics.Polarity.Operator.Attitude
public import Linglib.Semantics.Polarity.Operator.Boolean
public import Linglib.Semantics.Polarity.Operator.Clause
public import Linglib.Semantics.Polarity.Operator.Degree
public import Linglib.Semantics.Polarity.Operator.Focus
public import Linglib.Semantics.Polarity.Operator.Modal
public import Linglib.Semantics.Polarity.Operator.Quantifier

/-!
# Licensing contexts

A *licensing context* is a construction that can host a polarity item. It places an operator over
the position of the item, and it realizes a function of Haspelmath's implicational map when it
realizes one. The strength of negation that its operator holds is a theorem about the operators
that the construction denotes. Clausal negation is anti-morphic. *Nobody*, the restrictors of a
universal and of *no*, *without*, *deny*, negation over a neg-raising attitude, *before*,
*too … to*, and the clausal comparative are anti-additive and no stronger, and *doubt* is downward
entailing and no stronger. Each of these except *before* has its strength because it composes
negation with a positive operator that is not additive. *Few* and *at most* are scalar. They are
downward entailing, but they are no longer downward entailing once they are exhaustified against
the stronger *no* and *at most n − 1*. Every downward entailing context is downward entailing
non-trivially, and not merely by being constant. Focus *only*, adversatives, superlatives,
conditional antecedents, and temporal *since* are downward entailing only modulo their
presuppositions. The modals, imperatives, generics, and free relatives are modal operators, and
a question licenses no item. A positive assertion places the identity over the item. A study may
state the theory of an operator of its own. The named constructions are the shared inventory that
lexical entries cite.

## Main declarations

* `PolarityItem.LicensingContext.operator`: the operator that a construction other than a
  question places over the item. The operators and what they hold are in the files of
  `Semantics/Polarity/Operator/`, one for each area that supplies them.
* `PolarityItem.LicensingContext.negativity`: the degrees of negativity of a construction, as a
  table, with `PolarityItem.LicensingContext.negativity_eq` that it is the negativity
  of the operator.
* `PolarityItem.Distribution.region`, `PolarityItem.Compatible`: the named contexts that lie in a
  distribution, and an entry whose contexts agree with it.
* `PolarityItem.LicensingContext.holds_negation`, `holds_nobody_iff`, `not_isStrawsonUE_nobody`,
  `not_holds_exhaustified_few`, …: the certificates of the operator of each context, from which
  its negativity is proved.

## Implementation notes

* A context is a name. A study that links an example to the context in which it stands therefore
  links computable data with decidable equality, while the operator, which is often defined
  classically, is a function of the name. Distinct constructions can share an operator. The
  necessity modal, the imperative, the generic, and the free relative are all necessities. The
  clausal comparative and *too … to* both place the compared individual above the degrees of the
  clause, and *deny* asserts, as negation over a neg-raising attitude presupposes and asserts,
  that the attitude holds
  of the negated complement.
* The inventory consists of the contexts to which the library gives a semantics, and it is not an
  exhaustive list. It realizes seven of Haspelmath's nine functions, with the necessity modal and
  the imperative realizing the irrealis non-specific function. Many operators of the literature on
  downward entailment are still missing, such as negative adverbs, *neither … nor*, and
  *not every*.
* *Before* receives Anscombe's universal reading, *before ever*. *Too … to* states that the degree
  of the subject exceeds every degree at which the infinitive holds, after Meier. *Doubt* is
  analysed as not believing the complement, and *deny* as asserting its negation, each over a
  doxastic or assertoric accessibility relation.
* The free relative is read as a necessity over its alternatives, with the modal presupposition of
  *-ever*. The generic is read as a necessity over normal worlds.
* The placements on Haspelmath's map are those of his book. *Nobody*, *before*-clauses, and
  adversatives sit between direct and indirect negation there, so they realize no function here.
  The constructions outside the inventory of the map realize no function either.

## References

* [ladusaw-1979]
* [zwarts-1998]
* [vanderwouden-1997]
* [von-fintel-1999]
* [gajewski-2011]
* [bylinina-nouwen-2018]
* [anscombe-1964]
* [hoeksema-1983]
* [meier-2003]
* [chierchia-2006]
* [kadmon-landman-1993]
* [van-rooy-2003a]
* [haspelmath-1997]
* [gajewski-2007]
-/

@[expose] public section

namespace PolarityItem

namespace LicensingContext

open Operator hiding negation nobody few atMost universalRestrictor noRestrictor withoutClause
  beforeClause doubtVerb denyVerb superordinateNegation onlyFocus adversative superlative
  conditionalAntecedent sinceTemporal positiveAssertion modalPossibility
open Negation

/-! ### The operators of the contexts -/

/-- A construction places an operator over the position of a polarity item, unless it is a
question. -/
def HasOperator : LicensingContext → Prop
  | polarQuestion | constituentQuestion => False
  | _ => True

instance : DecidablePred HasOperator := fun c ↦ by
  cases c <;> first | exact isTrue trivial | exact isFalse id

/-- The operator that a construction places over the position of a polarity item. -/
noncomputable def operator : (c : LicensingContext) → (_ : c.HasOperator := by decide) → Operator
  | negation, _ => Operator.negation
  | nobody, _ => Operator.nobody
  | few, _ => Operator.few
  | atMost, _ => Operator.atMost
  | universalRestrictor, _ => Operator.universalRestrictor
  | noRestrictor, _ => Operator.noRestrictor
  | withoutClause, _ => Operator.withoutClause
  | beforeClause, _ => Operator.beforeClause
  | clausalComparative, _ | tooTo, _ => .classical Operator.exceedsFamily
  | doubtVerb, _ => Operator.doubtVerb
  | denyVerb, _ => Operator.denyVerb
  | superordinateNegation, _ => Operator.superordinateNegation
  | onlyFocus, _ => Operator.onlyFocus
  | adversative, _ => Operator.adversative
  | superlative, _ => Operator.superlative
  | conditionalAntecedent, _ => Operator.conditionalAntecedent
  | sinceTemporal, _ => Operator.sinceTemporal
  | positiveAssertion, _ => Operator.positiveAssertion
  | polarQuestion, h | constituentQuestion, h => h.elim
  | modalPossibility, _ => Operator.modalPossibility
  | modalNecessity, _ | imperative, _ | generic, _ | freeRelative, _ =>
    .modal Operator.necessityFamily

theorem holds_clausalComparative_iff {s : Negation.Strength} :
    clausalComparative.operator.Holds s ↔ s ≤ .antiAdditive :=
  holds_exceedsFamily_iff

theorem holds_tooTo_iff {s : Negation.Strength} : tooTo.operator.Holds s ↔ s ≤ .antiAdditive :=
  holds_exceedsFamily_iff

/-! ### The negativity of the contexts

The negativity of a context is a table. It is the negativity of the operator of the context, so a
claim about which distributions contain a context is decided on the table and rests on the
theorems above. A question has no negativity. -/

/-- The degrees of negativity of a construction: whether it is downward entailing and not upward
entailing modulo presupposition, the greatest strength its meaning holds outright, and the
greatest strength its enriched meaning holds. A question has none. -/
def negativity : LicensingContext → Option Negativity
  | negation => some (.ofStrength .antimorphic)
  | nobody | universalRestrictor | noRestrictor | withoutClause | beforeClause
  | clausalComparative | tooTo | denyVerb | superordinateNegation =>
    some (.ofStrength .antiAdditive)
  | doubtVerb => some (.ofStrength .monotoneDecreasing)
  | few | atMost => some ⟨true, (Negation.Strength.monotoneDecreasing : Negation.Strength), ⊥⟩
  | onlyFocus | adversative | superlative | conditionalAntecedent | sinceTemporal =>
    some ⟨true, ⊥, ⊥⟩
  | modalPossibility | modalNecessity | imperative | generic | freeRelative
  | positiveAssertion => some ⊥
  | polarQuestion | constituentQuestion => none

/-- The constructions that license free choice: the modal ones. -/
def LicensesFreeChoice : LicensingContext → Prop
  | modalPossibility | modalNecessity | imperative | generic | freeRelative => True
  | _ => False

instance : DecidablePred LicensesFreeChoice := fun c ↦ by
  cases c <;> first | exact isTrue trivial | exact isFalse id

private theorem negativity_eq_of {L : Operator} {w : Bool} {a b : WithBot Negation.Strength}
    (hw : L.LicensesWeak ↔ w = true) (hp : L.plain = a) (he : L.enriched = b) :
    some (⟨w, a, b⟩ : Negativity) = some L.negativity := by
  classical
  subst hp he
  cases w <;> simp_all [Operator.negativity]

/-- An operator with no scale-mates that is not upward entailing and holds exactly the strengths
up to `s₀`. -/
private theorem negativity_of_holds_iff {L : Operator} {s₀ : Negation.Strength}
    (he : L.exhaustified = L) (hn : ¬ L.IsStrawsonUE)
    (h : ∀ {s : Negation.Strength}, L.Holds s ↔ s ≤ s₀) :
    some (Negativity.ofStrength s₀) = some L.negativity :=
  negativity_eq_of (iff_of_true (.of_holds (h.2 bot_le) hn) rfl) (plain_eq_coe fun _ ↦ h)
    ((enriched_eq_plain he).trans (plain_eq_coe fun _ ↦ h))

/-- A scalar operator that holds exactly the monotone decreasing strength and loses it once
enriched. -/
private theorem negativity_of_not_holds_exhaustified {L : Operator} (hn : ¬ L.IsStrawsonUE)
    (h : ∀ {s : Negation.Strength}, L.Holds s ↔ s ≤ .monotoneDecreasing)
    (he : ¬ L.exhaustified.Holds .monotoneDecreasing) :
    some (⟨true, (Negation.Strength.monotoneDecreasing : Negation.Strength), ⊥⟩ : Negativity) =
      some L.negativity :=
  negativity_eq_of (iff_of_true (.of_holds (h.2 le_rfl) hn) rfl) (plain_eq_coe fun _ ↦ h)
    (plain_eq_bot fun _ ↦ not_holds_of_not_holds_monotoneDecreasing he)

/-- A presupposing operator that is downward entailing only modulo presupposition. -/
private theorem negativity_of_not_holds {L : Operator} (he : L.exhaustified = L)
    (hde : L.IsStrawsonDE) (hn : ¬ L.IsStrawsonUE) (h : ¬ L.Holds .monotoneDecreasing) :
    some (⟨true, ⊥, ⊥⟩ : Negativity) = some L.negativity :=
  negativity_eq_of (iff_of_true ⟨hde, hn⟩ rfl)
    (plain_eq_bot fun _ ↦ not_holds_of_not_holds_monotoneDecreasing h)
    ((enriched_eq_plain he).trans
      (plain_eq_bot fun _ ↦ not_holds_of_not_holds_monotoneDecreasing h))

/-- An upward entailing operator. -/
private theorem negativity_of_isStrawsonUE {L : Operator} (he : L.exhaustified = L)
    (hu : L.IsStrawsonUE) (h : ¬ L.Holds .monotoneDecreasing) :
    some (⊥ : Negativity) = some L.negativity :=
  negativity_eq_of (iff_of_false (fun hw ↦ hw.2 hu) Bool.false_ne_true)
    (plain_eq_bot fun _ ↦ not_holds_of_not_holds_monotoneDecreasing h)
    ((enriched_eq_plain he).trans
      (plain_eq_bot fun _ ↦ not_holds_of_not_holds_monotoneDecreasing h))

/-- The negativity of a context is the negativity of its operator. -/
theorem negativity_eq :
    ∀ (c : LicensingContext) (h : c.HasOperator), c.negativity = some (c.operator h).negativity
  | negation, _ => negativity_of_holds_iff rfl not_isStrawsonUE_negation
      ⟨fun _ ↦ Negation.Strength.le_antimorphic _, fun _ ↦ holds_negation _⟩
  | nobody, _ => negativity_of_holds_iff rfl not_isStrawsonUE_nobody holds_nobody_iff
  | universalRestrictor, _ => negativity_of_holds_iff rfl not_isStrawsonUE_universalRestrictor
      holds_universalRestrictor_iff
  | noRestrictor, _ => negativity_of_holds_iff rfl not_isStrawsonUE_noRestrictor
      holds_noRestrictor_iff
  | withoutClause, _ => negativity_of_holds_iff rfl not_isStrawsonUE_withoutClause
      holds_withoutClause_iff
  | beforeClause, _ => negativity_of_holds_iff rfl not_isStrawsonUE_beforeClause
      holds_beforeClause_iff
  | clausalComparative, _ | tooTo, _ => negativity_of_holds_iff rfl not_isStrawsonUE_exceedsFamily
      holds_exceedsFamily_iff
  | denyVerb, _ => negativity_of_holds_iff rfl not_isStrawsonUE_denyVerb holds_denyVerb_iff
  | superordinateNegation, _ => negativity_of_holds_iff rfl
      not_isStrawsonUE_superordinateNegation holds_superordinateNegation_iff
  | doubtVerb, _ => negativity_of_holds_iff rfl not_isStrawsonUE_doubtVerb holds_doubtVerb_iff
  | few, _ => negativity_of_not_holds_exhaustified not_isStrawsonUE_few holds_few_iff
      not_holds_exhaustified_few
  | atMost, _ => negativity_of_not_holds_exhaustified not_isStrawsonUE_atMost holds_atMost_iff
      not_holds_exhaustified_atMost
  | onlyFocus, _ => negativity_of_not_holds rfl isStrawsonDE_onlyFocus not_isStrawsonUE_onlyFocus
      not_holds_onlyFocus
  | adversative, _ => negativity_of_not_holds rfl isStrawsonDE_adversative
      not_isStrawsonUE_adversative not_holds_adversative
  | superlative, _ => negativity_of_not_holds rfl isStrawsonDE_superlative
      not_isStrawsonUE_superlative not_holds_superlative
  | conditionalAntecedent, _ => negativity_of_not_holds rfl isStrawsonDE_conditionalAntecedent
      not_isStrawsonUE_conditionalAntecedent not_holds_conditionalAntecedent
  | sinceTemporal, _ => negativity_of_not_holds rfl isStrawsonDE_sinceTemporal
      not_isStrawsonUE_sinceTemporal not_holds_sinceTemporal
  | modalPossibility, _ => negativity_of_isStrawsonUE rfl isStrawsonUE_modalPossibility
      not_holds_anti_modalPossibility
  | modalNecessity, _ | imperative, _ | generic, _ | freeRelative, _ =>
    negativity_of_isStrawsonUE rfl isStrawsonUE_necessityFamily not_holds_anti_necessityFamily
  | positiveAssertion, _ => negativity_of_isStrawsonUE rfl (fun _ ↦ monotone_id)
      not_holds_anti_positiveAssertion

/-- A context licenses free choice exactly when its operator does. -/
theorem licensesFreeChoice_iff : ∀ (c : LicensingContext) (h : c.HasOperator),
    c.LicensesFreeChoice ↔ (c.operator h).LicensesFreeChoice
  | modalPossibility, _ => iff_of_true trivial licensesFreeChoice_modalPossibility
  | modalNecessity, _ | imperative, _ | generic, _ | freeRelative, _ =>
    iff_of_true trivial licensesFreeChoice_necessityFamily
  | negation, _ | nobody, _ | universalRestrictor, _ | noRestrictor, _ | withoutClause, _
  | beforeClause, _ | clausalComparative, _ | tooTo, _ | denyVerb, _ | superordinateNegation, _
  | few, _ | atMost, _ | doubtVerb, _ | onlyFocus, _ | adversative, _ | superlative, _
  | conditionalAntecedent, _ | sinceTemporal, _ | positiveAssertion, _ => Iff.rfl

/-! ### The distributions that contain the named contexts -/

variable (c : LicensingContext) (d : Distribution)

/-- A context **admits** a distribution when it has a negativity and lies in the distribution. -/
def Admits : Prop := ∃ n ∈ c.negativity, (n, decide c.LicensesFreeChoice) ∈ d

instance : Decidable (c.Admits d) := inferInstanceAs (Decidable (∃ n ∈ _, _))

variable {c d}

theorem admits_iff (h : c.HasOperator) : c.Admits d ↔ (c.operator h).Admits d := by
  classical
  have hf : decide c.LicensesFreeChoice = decide (c.operator h).LicensesFreeChoice :=
    decide_eq_decide.2 (licensesFreeChoice_iff c h)
  simp [Admits, negativity_eq c h, Operator.Admits, hf]

/-- A context admits the weak negative polarity items exactly when its operator is downward
entailing and not upward entailing modulo presupposition. -/
theorem admits_weak_iff (h : c.HasOperator) : c.Admits .weak ↔ (c.operator h).LicensesWeak :=
  (admits_iff h).trans Operator.admits_weak_iff

/-- A context admits the negative polarity items of a strength exactly when its operator licenses
the weak items and holds the strength outright. -/
theorem admits_npi_iff (h : c.HasOperator) {s : Negation.Strength} :
    c.Admits (.npi s) ↔ (c.operator h).LicensesWeak ∧ (c.operator h).Holds s :=
  (admits_iff h).trans Operator.admits_npi_iff

/-- A question admits no distribution. -/
theorem not_admits_of_not_hasOperator (h : ¬ c.HasOperator) : ¬ c.Admits d := by
  cases c <;> first | exact absurd trivial h | simp [Admits, negativity]

/-- The contexts that the strengths of negation rank: all but the questions. -/
def ranked : Finset LicensingContext := Finset.univ.filter HasOperator

end LicensingContext

/-! ### The distributions with which an entry is compatible -/

/-- The named contexts that lie in a distribution. A question has no negativity and lies in
none. -/
def Distribution.region (d : Distribution) : Finset LicensingContext :=
  Finset.univ.filter (·.Admits d)

/-- An entry and a distribution are **compatible** when the distribution contains every ranked
context in which the sources attest the item and no context from which they exclude it. The two
agree wherever both say something: an entry on which the sources are silent is compatible with
every distribution, and an entry may be compatible with several distributions or with none. -/
def Compatible (e : PolarityItem) (d : Distribution) : Prop :=
  e.attested ∩ LicensingContext.ranked ⊆ Distribution.region d ∧
    Disjoint e.excluded (Distribution.region d)

instance (e : PolarityItem) (d : Distribution) : Decidable (e.Compatible d) :=
  inferInstanceAs (Decidable (_ ∧ _))

end PolarityItem
