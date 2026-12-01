/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Voice.Basic
public import Linglib.Syntax.Voice.Construction

/-!
# The classification of voices

A voice relates two diatheses, and so an initial and a derived construction. It realizes a type
of voice alternation when its two constructions do, and the voices named for a type realize it.

## Main definitions

* `Voice.fate`, `Voice.fateOfRole`: what a voice does to a participant of the initial
  construction.
* `Voice.newParticipant`, `Voice.pivotRole`: the roles of the participant a voice introduces and
  of its pivot.
* `Voice.IsPassivization`, `IsAntipassivization`, `IsDecausativization`, …: a voice realizing a
  type of voice alternation.

## Main results

* `Voice.isAntipassivization_antipassive_iff`: the antipassive is an antipassivization exactly
  when it keeps the initial P in participant structure without making it a core term.
* `Voice.passive_isPassivization`, `Voice.anticausative_isDecausativization`: the voices realize
  their types.
* `Voice.isSymmetrical_refl`: the trivial voice neither nucleativizes nor denucleativizes.

## References

* [creissels-2024]
* [levin-1993]
-/

@[expose] public section

namespace Voice

open ArgumentFrame (Slot)

variable (v : Voice)

/-! ### The participants of a voice -/

/-- The fate of the participant of an initial slot. -/
def fate (s : Slot) : ParticipantFate :=
  (v.initial.participantAt s).elim .na (v.initial.construction.fate v.derived.construction)

/-- The fate of the initial core term with a transitivity-related role. -/
def fateOfRole (r : TermRole) : ParticipantFate :=
  (v.initial.coreSlots.find? fun s ↦
    (v.initial.argumentRole s).map TermRole.ofArgumentRole == some r).elim .na v.fate

/-- The role of the first participant the voice introduces, if one. -/
def newParticipant : Option TermRole :=
  ((List.finRange v.arity).find? fun i ↦
      v.initial.construction.Introduced v.derived.construction i).bind
    fun i ↦ (v.derived.construction i).role

/-- The transitivity-related role of the pivot is S, A or P for a core term and X for an
oblique. -/
def pivotRole : Option TermRole := v.pivot.bind fun t ↦ (v.derived.status t).role

/-! ### Classification -/

/-- Some participant becomes a core term. -/
abbrev Nucleativizes : Prop := v.initial.construction.Nucleativizes v.derived.construction

/-- Some initial core term ceases to be one. -/
abbrev Denucleativizes : Prop := v.initial.construction.Denucleativizes v.derived.construction

/-- Two initial core terms are cumulated. -/
abbrev Cumulates : Prop := v.initial.construction.Cumulates v.derived.construction

/-- A voice is valency-increasing when it nucleativizes without denucleativizing. -/
abbrev IsValencyIncreasing : Prop :=
  v.initial.construction.IsValencyIncreasing v.derived.construction

/-- A voice is valency-decreasing when it denucleativizes without nucleativizing. -/
abbrev IsValencyDecreasing : Prop :=
  v.initial.construction.IsValencyDecreasing v.derived.construction

/-- A voice is symmetrical when it neither nucleativizes nor denucleativizes and keeps the
transitivity of the construction. -/
abbrev IsSymmetrical : Prop := v.initial.construction.IsSymmetrical v.derived.construction

/-- A voice is a passivization when its two constructions are. -/
abbrev IsPassivization : Prop := v.initial.construction.IsPassivization v.derived.construction

/-- A voice is an I-passivization when its two constructions are. -/
abbrev IsImpersonalPassivization : Prop :=
  v.initial.construction.IsImpersonalPassivization v.derived.construction

/-- A voice is an antipassivization when its two constructions are. -/
abbrev IsAntipassivization : Prop :=
  v.initial.construction.IsAntipassivization v.derived.construction

/-- A voice is an S-denucleativization when its two constructions are. -/
abbrev IsSDenucleativization : Prop :=
  v.initial.construction.IsSDenucleativization v.derived.construction

/-- A voice is a decausativization when its two constructions are. -/
abbrev IsDecausativization : Prop :=
  v.initial.construction.IsDecausativization v.derived.construction

/-- A voice is a reflexivization or reciprocalization when its two constructions cumulate two
roles in one S. -/
abbrev IsCumulation : Prop := v.initial.construction.IsCumulation v.derived.construction

/-- A voice is an A/S-nucleativization when its two constructions are, of some participant. -/
abbrev IsASNucleativization : Prop :=
  ∃ i, v.initial.construction.IsASNucleativization v.derived.construction i

/-- A voice is a P-applicativization when its two constructions are, of some participant. -/
abbrev IsPApplicativization : Prop :=
  ∃ i, v.initial.construction.IsPApplicativization v.derived.construction i

/-- The pivot is an oblique, which a binary system does not allow ([creissels-2024] §8.5.2). -/
def SelectsOblique : Prop := v.pivotRole = some .X

instance : Decidable v.SelectsOblique := inferInstanceAs (Decidable (_ = _))

@[simp] theorem fateOfRole_marked (ms : List Morphology.Morph) (r : TermRole) :
    (v.marked ms).fateOfRole r = v.fateOfRole r := rfl

@[simp] theorem newParticipant_marked (ms : List Morphology.Morph) :
    (v.marked ms).newParticipant = v.newParticipant := rfl

variable {v}

theorem isSymmetrical_refl (fr : ArgumentFrame) : (refl fr).IsSymmetrical := by
  show Construction.IsSymmetrical _ _
  rw [derived_refl]
  exact Construction.isSymmetrical_self _

/-! ### Properties of the voices -/

theorem causative_isValencyIncreasing : causative.IsValencyIncreasing := by decide

theorem anticausative_isValencyDecreasing : anticausative.IsValencyDecreasing := by decide

theorem passive_isValencyDecreasing : passive.IsValencyDecreasing := by decide

/-- The passive maintains the initial A in participant structure; the anticausative
suppresses it ([creissels-2024] §8.3.2.1). -/
theorem passive_anticausative_fate :
    passive.fateOfRole .A = .denucleativized ∧ anticausative.fateOfRole .A = .suppressed := by
  decide

theorem antipassive_isValencyDecreasing : antipassive.IsValencyDecreasing := by decide

theorem passive_isPassivization : passive.IsPassivization := by decide

theorem impersonalPassive_isImpersonalPassivization :
    impersonalPassive.IsImpersonalPassivization := by
  decide

theorem impersonalPassive_intransitive_isSDenucleativization :
    (impersonalPassive .intransitive).IsSDenucleativization := by
  decide

theorem anticausative_isDecausativization : anticausative.IsDecausativization := by decide

theorem causative_isASNucleativization : causative.IsASNucleativization := by decide

theorem reflexive_isCumulation : reflexive.IsCumulation := by decide

theorem reciprocal_isCumulation : reciprocal.IsCumulation := by decide

theorem applicative_isPApplicativization : applicative.IsPApplicativization := by decide

/-- The antipassive is an antipassivization exactly when the derived construction keeps the
initial P in participant structure without making it a core term. -/
theorem isAntipassivization_antipassive_iff (p : ArgumentFrame.Position) :
    (antipassive p).IsAntipassivization ↔ (antipassive p).fateOfRole .P = .denucleativized := by
  cases p with
  | implicit i => revert i; decide
  | _ => exact of_decide_eq_true rfl

/-- The antipassive is an antipassivization whether the derived construction encodes the initial
P as an oblique, leaves it implicit or incorporates it ([creissels-2024] §10.2); when the implicit
P is understood as the subject itself it is a reflexivization instead. -/
theorem antipassive_isAntipassivization :
    antipassive.IsAntipassivization ∧ (antipassive .implicit).IsAntipassivization ∧
      (antipassive .incorporated).IsAntipassivization ∧
      ¬ (antipassive (.implicit {.reflexive})).IsAntipassivization ∧
      (antipassive (.implicit {.reflexive})).IsCumulation := by
  decide

theorem reflexive_cumulates : reflexive.Cumulates := by decide

theorem reciprocal_cumulates : reciprocal.Cumulates := by decide

theorem reflexive_not_isSymmetrical : ¬ reflexive.IsSymmetrical := by decide

theorem applicative_isValencyIncreasing : applicative.IsValencyIncreasing := by decide

theorem patientVoice_isSymmetrical : patientVoice.IsSymmetrical := isSymmetrical_refl _

theorem obliqueVoice_isSymmetrical (r : Case.Kind) :
    (obliqueVoice r).IsSymmetrical := isSymmetrical_refl _

theorem obliqueVoice_selectsOblique (r : Case.Kind) :
    (obliqueVoice r).SelectsOblique := by cases r <;> decide

end Voice
