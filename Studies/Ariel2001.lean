module

public import Linglib.Discourse.Accessibility
public import Linglib.Discourse.Centering.Pronominalization
public import Linglib.Discourse.Centering.GrammaticalRole
public import Linglib.Data.Examples.Ariel2001
public import Linglib.Data.Examples.Readers
public import Studies.GundelHedbergZacharski1993

/-!
# Ariel (2001): Accessibility theory: an overview

Referring expressions are accessibility markers: each class on the Accessibility Marking Scale
codes a degree of accessibility of the mental representation the addressee is to retrieve, from a
modified full name, coding the least, to a zero. A form codes less accessibility the more
informative, rigid and unattenuated it is, and these criteria jointly [order every pair they rank
as the scale does, except against a short definite description](##lt_of_criteria_lt);
[attenuation alone never runs against the scale](##attenuation_mono). The rival theories fall
short of it: the Givenness Hierarchy [gives four of its forms one
status](##cognitiveStatus_eq_activated), and Centering's Rule 1 [holds whenever every center is
lexical](##pronominalizationConstraint_of_lexical), so it does not predict the repeated-name
penalty, and [fails where the discourse topic is pronominal beside a lexical backward-looking
center](##not_pronominalizationConstraint_accused).

## Implementation notes

* The substrate's `criteria` compares informativity, rigidity and attenuation jointly, in the
  product order. The exceptions are [the partial names and the modified demonstrative
  phrases](##criteria_lt_and_shortDefDescription_lt_iff), which the criteria rank below a short
  definite description and the scale above it. The chapter grants that some aspects of the scale
  are grammatically stipulated and notes a conflict between demonstratives, which code the higher
  accessibility, and definite descriptions, which are the shorter; of names against definite
  descriptions Ariel's book already says that the criteria do not always give the scale.
* The substrate's criteria draw [the distinctions the book credits to
  informativity](##informativity_lt), [leave those it says informativity misses](##informativity_eq)
  and give rigidity and attenuation [the ones it adds for them](##rigidity_lt_and_attenuation_lt).
* The criteria tie proximate and distal demonstratives, which the scale [ranks
  apart](##distal_lt_proximate) on distributional evidence.
* `givennessKind` reads the kind of form Gundel et al. list in their Table 1 off a class's
  features; names, clitics and verbal agreement have none.
* Rows record their markers by the scale's labels as printed, read through `markerTable`.
* In (12) the roles follow Centering's ranking for English; the first clause's forms are as
  printed and the second's are those its row records.

## References

* [ariel-2001]
* [ariel-1990]
* [gundel-hedberg-zacharski-1993]
* [grosz-joshi-weinstein-1995]
-/

@[expose] public section

namespace Ariel2001

open AccessibilityLevel

/-! ### The criteria -/

/-- The more informative, rigid and unattenuated a form, the lower the accessibility it codes:
where the criteria jointly rank one form below another, the scale does too, unless the higher is
a short definite description. -/
theorem lt_of_criteria_lt {a b : AccessibilityLevel} (h : criteria a < criteria b)
    (hb : b ≠ shortDefDescription) : a < b := by
  revert a b
  simp only [lt_iff_le_not_ge]
  decide

-- p. 54; n. 32
theorem criteria_lt_and_shortDefDescription_lt_iff (a : AccessibilityLevel) :
    criteria a < criteria shortDefDescription ∧ shortDefDescription < a ↔
      a ∈ [lastName, firstName, distalDemMod, proxDemMod] := by
  revert a
  simp only [lt_iff_le_not_ge]
  decide

/-- Attenuation alone never runs against the scale. -/
theorem attenuation_mono : Monotone attenuation := by
  unfold Monotone
  decide

/-- `attenuation` as an order homomorphism. -/
def attenuationHom : AccessibilityLevel →o Attenuation := ⟨attenuation, attenuation_mono⟩

@[simp] theorem coe_attenuationHom : ⇑attenuationHom = attenuation := rfl

theorem not_antitone_informativity : ¬ Antitone informativity :=
  fun h ↦ absurd (h (show lastName ≤ distalDemMod by decide)) (by decide)

theorem not_antitone_rigidity : ¬ Antitone rigidity :=
  fun h ↦ absurd (h (show shortDefDescription ≤ lastName by decide)) (by decide)

-- [ariel-1990] p. 80: the differences informativity predicts
theorem informativity_lt :
    ∀ p ∈ [(zero, unstressedPron), (unstressedPron, distalDemNP),
        (unstressedPron, shortDefDescription), (distalDem, distalDemNP), (firstName, fullName),
        (lastName, fullName), (fullName, fullNameMod), (shortDefDescription, longDefDescription),
        (distalDemNP, distalDemMod)], informativity p.1 < informativity p.2 := by
  decide +kernel

-- [ariel-1990] p. 80: and those it does not
theorem informativity_eq :
    ∀ p ∈ [(shortDefDescription, distalDemNP), (distalDemNP, proxDemNP),
        (stressedPron, unstressedPron), (verbalAgreement, cliticizedPron),
        (verbalAgreement, unstressedPron)], informativity p.1 = informativity p.2 := by
  decide +kernel

-- [ariel-1990] p. 81: rigidity ranks the names, attenuation the stressed and the reduced forms
theorem rigidity_lt_and_attenuation_lt :
    [shortDefDescription, firstName, lastName, fullName].Pairwise (rigidity · < rigidity ·) ∧
      informativity firstName = informativity lastName ∧
      [stressedPron, unstressedPron, cliticizedPron, verbalAgreement, zero].Pairwise
        (attenuation · < attenuation ·) := by
  decide

-- p. 51; Kirsner's Dutch demonstratives run the other way, p. 66
theorem distal_lt_proximate (a b : AccessibilityLevel) (h : criteria a = criteria b)
    (ha : a.deixis = some ⟨.speaker, .minus⟩)
    (hb : b.deixis = some ⟨.speaker, .plus⟩) : a < b := by
  revert a b
  decide

/-! ### The rows -/

/-- The scale's labels as printed. -/
def markerTable : List (String × AccessibilityLevel) :=
  [("full name+modifier", fullNameMod), ("full name", fullName),
   ("long definite description", longDefDescription),
   ("short definite description", shortDefDescription), ("last name", lastName),
   ("first name", firstName), ("distal demonstrative+modifier", distalDemMod),
   ("proximate demonstrative+modifier", proxDemMod), ("distal demonstrative+NP", distalDemNP),
   ("proximate demonstrative+NP", proxDemNP), ("distal demonstrative (-NP)", distalDem),
   ("proximate demonstrative (-NP)", proxDem), ("stressed pronoun+gesture", stressedPronGesture),
   ("stressed pronoun", stressedPron), ("unstressed pronoun", unstressedPron),
   ("cliticized pronoun", cliticizedPron), ("verbal person inflections", verbalAgreement),
   ("zero", zero)]

/-- The marker a row records under `key`. -/
def marker (r : Datum) (key : String) : Option AccessibilityLevel := r.parse? key markerTable

/-- The markers a row lists, in order. -/
def markers (r : Datum) : List AccessibilityLevel :=
  (r.features "marker").filterMap (List.lookup · markerTable)

/-- A row codes the referent under `hi` by a higher accessibility marker than the one under
`lo`. -/
def Outmarks (r : Datum) (hi lo : String) : Prop := ∃ h ∈ marker r hi, ∃ l ∈ marker r lo, l < h

instance (r : Datum) (hi lo : String) : Decidable (Outmarks r hi lo) :=
  inferInstanceAs (Decidable (∃ h ∈ marker r hi, ∃ l ∈ marker r lo, l < h))

-- p. 34
theorem maya_outmarks_rachel : Outmarks Examples.maya_rachel "maya" "rachel" := by
  decide +kernel

-- (3), (4)
theorem perspective_outmarks :
    ∀ r ∈ [Examples.ex_3, Examples.ex_4], ∃ p ∈ r.feature? "perspective",
      ∀ o ∈ ["victim", "rapists"], o ≠ p → Outmarks r p o := by
  decide +kernel

-- (8)
theorem headline_outmarks :
    (∀ p ∈ (markers Examples.ex_8a).zip (markers Examples.ex_8b), p.2 < p.1) ∧
      (markers Examples.ex_8a).length = 4 ∧ (markers Examples.ex_8b).length = 4 := by
  decide +kernel

/-! ### Competing theories -/

section Givenness

open GundelHedbergZacharski1993

/-- The kind of form in Table 1 of [gundel-hedberg-zacharski-1993] that a class of the scale is,
read off its head, stress, boundness, lexical content and deixis, where they list one. -/
def givennessKind (l : AccessibilityLevel) : Option Form.Kind :=
  match l.head, l.deixis with
  | .zero, _ => some .zero
  | .pronoun, _ =>
    if l.bound then none else if l.stressed then some .stressedPronoun else some .pronoun
  | .demonstrative, some d =>
    some (if l.lexical then .demonstrativeN (some d) else .demonstrative (some d))
  | .description, _ => some .definiteN
  | _, _ => none

/-- The status Gundel et al. code an English form of the scale for. -/
def cognitiveStatus (l : AccessibilityLevel) : Option CognitiveStatus :=
  (givennessKind l).bind (required .english)

/-- The Givenness Hierarchy codes *this N*, *that*, *this* and stressed *IT* for one status,
activated, though the scale ranks them apart. -/
theorem cognitiveStatus_eq_activated :
    [proxDemNP, distalDem, proxDem, stressedPron].Pairwise (· < ·) ∧
      ∀ l ∈ [proxDemNP, distalDem, proxDem, stressedPron], cognitiveStatus l = some .activated := by
  decide

-- p. 64
theorem uniquelyIdentifiable_le_of_cognitiveStatus (s : CognitiveStatus)
    (h : ∀ r ∈ cognitiveStatus unstressedPron, r ≤ s) : .uniquelyIdentifiable ≤ s :=
  le_trans (by decide) (h .inFocus rfl)

-- p. 64
theorem required_zero_eq_pronoun :
    ∀ l : Language, ∀ s ∈ required l .zero, ∀ s' ∈ required l .pronoun, s = s' := by
  decide

end Givenness

open Centering

/-- Rule 1 holds of an utterance whose centers are all lexical, whichever non-lexical forms count
as pronouns, so it does not rule out a repeated name. -/
theorem pronominalizationConstraint_of_lexical {E R : Type*} [DecidableEq E] [LinearOrder R]
    {P : Set AccessibilityLevel} [DecidablePred (· ∈ P)] (hP : ∀ l ∈ P, ¬ l.lexical)
    (prev cur : Utterance E R AccessibilityLevel) (h : ∀ r ∈ cur.realizations, r.form.lexical) :
    PronominalizationConstraint P prev cur :=
  pronominalizationConstraint_of_disjoint <| Finset.disjoint_right.2 fun _ he _ ↦
    let ⟨r, hr, _, hp⟩ := Utterance.mem_pronominalized.1 he
    hP _ hp (h r hr)

/-- The referents of (12): officer Feil, the discourse topic, and the officer in charge of him. -/
inductive Referent
  | feil
  | officer
  deriving DecidableEq, Repr

/-- *the officer in charge of him demanded from him to have a haircut* -/
def demanded : Utterance Referent GrammaticalRole AccessibilityLevel :=
  ⟨[⟨.officer, .subject, longDefDescription⟩, ⟨.feil, .other, unstressedPron⟩]⟩

/-- *The officer accused him*, with the markers a row records for the subject and the topic. -/
def accused (r : Datum) : Option (Utterance Referent GrammaticalRole AccessibilityLevel) := do
  pure ⟨[⟨.officer, .subject, ← marker r "subjectMarker"⟩,
    ⟨.feil, .object, ← marker r "topicMarker"⟩]⟩

/-- In (12) the officer, subject of two consecutive clauses, is the backward-looking center of the
second, yet only the discourse topic is pronominal there: Rule 1 fails for any R1-pronouns that
include the pronouns and exclude the lexical forms. -/
theorem not_pronominalizationConstraint_accused {P : Set AccessibilityLevel}
    [DecidablePred (· ∈ P)]
    (hpron : ∀ l, l.head = .pronoun → l ∈ P) (hlex : ∀ l ∈ P, ¬ l.lexical) :
    ∃ u ∈ accused Examples.ex_12, cb demanded u.cf = some .officer ∧
      ¬ PronominalizationConstraint P demanded u := by
  refine ⟨⟨[⟨.officer, .subject, shortDefDescription⟩, ⟨.feil, .object, unstressedPron⟩]⟩,
    by decide +kernel, by decide, fun h ↦ ?_⟩
  obtain ⟨r, hr, he, hP⟩ := Utterance.mem_pronominalized.1 <| h ⟨.feil, Finset.mem_inter.2
    ⟨by decide, Utterance.mem_pronominalized.2 ⟨_, .tail _ (.head _), rfl, hpron _ rfl⟩⟩⟩ .officer
    (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hlex _ hP trivial
  · cases he

-- p. 65: in (12) the officer is coded by a lower marker than the topic, so Rule 1 fails at a cut
-- of the scale.
theorem not_forall_isUpperSet_pronominalizationConstraint_accused :
    ∃ u ∈ accused Examples.ex_12, ¬ ∀ (P : Set AccessibilityLevel) [DecidablePred (· ∈ P)],
      IsUpperSet P → PronominalizationConstraint P demanded u := by
  refine ⟨⟨[⟨.officer, .subject, shortDefDescription⟩, ⟨.feil, .object, unstressedPron⟩]⟩,
    by decide +kernel, fun h ↦ ?_⟩
  have := forall_isUpperSet_pronominalizationConstraint_iff.1 h
  revert this
  decide +kernel

end Ariel2001
