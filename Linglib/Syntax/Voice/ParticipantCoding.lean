/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Category.Verb.CaseFrame
public import Linglib.Syntax.Clause.Alignment
public import Linglib.Syntax.Voice.Construction

/-!
# Roles from coding

Creissels defines the transitivity-related roles by coding: A and P are the terms of a clause
coded like the agent and the patient of a prototypical transitive verb, and S is the term of an
intransitive clause coded like the sole argument of a monovalent verb. A *transitive coding*
`t` records these three codings for a language, and the role of a term coded `x` is

* A if `x` is the agent coding and the clause has a term with the patient coding,
* P if `x` is the patient coding and the clause has a term with the agent coding,
* S if `x` is the sole-argument coding and neither of the above applies,
* A or P if `x` is the agent or the patient coding, without a partner and unlike the sole
  argument, and X otherwise.

A language has A-alignment when the sole argument is coded like A and P-alignment when it is
coded like P. A construction has the obligatory coding when one of its terms is coded like the
sole argument. Under A-alignment the constructions without it are the impersonal ones, those
with neither an A nor an S, and under P-alignment they are the anti-impersonal ones, with
neither a P nor an S.

## Main definitions

* `Voice.TransitiveCoding`: the codings of A, of P and of the sole argument.
* `Voice.TransitiveCoding.role`: the role of a coding in a clause.
* `Voice.TransitiveCoding.roles`: the construction of roles of a coded construction.
* `Verb.CaseFrame.coded`: the coded construction of a diathesis, its terms labelled by case.
* `Voice.TransitiveCoding.IsDApplicativization`,
  `Voice.TransitiveCoding.IsDativeCumulation`: the voice alternations that refer to the coding
  of recipients.

## Main results

* `Voice.TransitiveCoding.transitive_roles_iff`: the construction of roles is transitive exactly
  when the coded construction has a term with the agent coding and one with the patient coding.
* `Voice.TransitiveCoding.impersonal_roles_iff`: under A-alignment the construction of roles is
  impersonal exactly when no term has the agent coding.
* `Voice.TransitiveCoding.exists_term_P_of_term_A`: under A-alignment a construction with an A
  has a P.
* `Voice.TransitiveCoding.not_isImpersonalPassivization`: under P-alignment no alternation is an
  I-passivization.

## Implementation notes

The role of a term depends on the rest of its clause only through whether the clause has a term
with the agent coding and one with the patient coding, so `Voice.TransitiveCoding.role` takes
these as two propositions. An argument frame can then supply them from its positions, where a
term need not express a participant.

## References

* [creissels-2024]
-/

@[expose] public section

namespace Voice

/-- A transitive coding gives the coding of the A and of the P of a language's transitive
construction, which differ, and the coding of the sole argument of a monovalent verb. -/
structure TransitiveCoding (κ : Type*) where
  /-- The coding of A. -/
  agent : κ
  /-- The coding of P. -/
  patient : κ
  /-- The coding of the sole argument of a monovalent verb. -/
  sole : κ
  /-- A and P are coded differently. -/
  agent_ne_patient : agent ≠ patient

namespace TransitiveCoding

variable {κ ι : Type*} (t : TransitiveCoding κ)

/-- The coding of each core role, with none for an oblique. -/
def coding : TermRole → Option κ
  | .S => some t.sole
  | .A => some t.agent
  | .P => some t.patient
  | .X => none

/-- A-alignment, the sole argument coded like A, is accusative alignment. -/
theorem isAccusative_coding_iff :
    Alignment.IsAccusative (t.coding ∘ .ofArgumentRole) ↔ t.sole = t.agent := by
  simp only [Alignment.IsAccusative, Function.comp_apply, TermRole.ofArgumentRole, coding,
    Option.some.injEq, ne_eq, and_iff_left_iff_imp]
  exact fun h ↦ h ▸ t.agent_ne_patient

/-- P-alignment, the sole argument coded like P, is ergative alignment. -/
theorem isErgative_coding_iff :
    Alignment.IsErgative (t.coding ∘ .ofArgumentRole) ↔ t.sole = t.patient := by
  simp only [Alignment.IsErgative, Function.comp_apply, TermRole.ofArgumentRole, coding,
    Option.some.injEq, ne_eq, and_iff_left_iff_imp]
  exact fun h ↦ h ▸ t.agent_ne_patient.symm

section Role

variable [DecidableEq κ] (hA hP : Prop) [Decidable hA] [Decidable hP] {x : κ}

/-- The role of a term coded `x` in a clause, where `hA` and `hP` say whether the clause has a
term with the agent coding and one with the patient coding. -/
def role (x : κ) : TermRole :=
  if x = t.agent then if hP ∨ x ≠ t.sole then .A else .S
  else if x = t.patient then if hA ∨ x ≠ t.sole then .P else .S
  else if x = t.sole then .S else .X

theorem role_eq_A_iff : t.role hA hP x = .A ↔ x = t.agent ∧ (hP ∨ x ≠ t.sole) := by
  unfold role; split_ifs <;> simp_all

theorem role_eq_P_iff : t.role hA hP x = .P ↔ x = t.patient ∧ (hA ∨ x ≠ t.sole) := by
  have := t.agent_ne_patient
  unfold role; split_ifs <;> simp_all

theorem role_eq_S_iff :
    t.role hA hP x = .S ↔ x = t.sole ∧ (x = t.agent → ¬ hP) ∧ (x = t.patient → ¬ hA) := by
  have := t.agent_ne_patient
  unfold role; split_ifs <;> simp_all <;> tauto

end Role

section Roles

variable [Fintype ι] [DecidableEq κ] (c d : ι → Status κ) {i : ι}

/-- The construction of roles of a coded construction. -/
def roles : Construction ι := fun i ↦
  (c i).map (t.role (∃ j, c j = .term t.agent) (∃ j, c j = .term t.patient))

variable {t c d}

theorem roles_eq_term_A_iff :
    t.roles c i = .term .A ↔
      c i = .term t.agent ∧ ((∃ j, c j = .term t.patient) ∨ t.agent ≠ t.sole) := by
  simp only [roles, Status.map_eq_term_iff, role_eq_A_iff]
  exact ⟨by rintro ⟨x, hx, rfl, h⟩; exact ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨_, hx, rfl, h⟩⟩

theorem roles_eq_term_P_iff :
    t.roles c i = .term .P ↔
      c i = .term t.patient ∧ ((∃ j, c j = .term t.agent) ∨ t.patient ≠ t.sole) := by
  simp only [roles, Status.map_eq_term_iff, role_eq_P_iff]
  exact ⟨by rintro ⟨x, hx, rfl, h⟩; exact ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨_, hx, rfl, h⟩⟩

theorem roles_eq_term_S_iff :
    t.roles c i = .term .S ↔ c i = .term t.sole ∧
      (t.sole = t.agent → ¬ ∃ j, c j = .term t.patient) ∧
      (t.sole = t.patient → ¬ ∃ j, c j = .term t.agent) := by
  simp only [roles, Status.map_eq_term_iff, role_eq_S_iff]
  exact ⟨by rintro ⟨x, hx, rfl, h⟩; exact ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨_, hx, rfl, h⟩⟩

@[simp] theorem roles_eq_absent_iff : t.roles c i = .absent ↔ c i = .absent := by
  simp [roles]

/-- The construction of roles is transitive exactly when the coded construction has a term with
the agent coding and a term with the patient coding. -/
theorem transitive_roles_iff :
    (t.roles c).Transitive ↔ (∃ i, c i = .term t.agent) ∧ ∃ j, c j = .term t.patient := by
  simp only [Construction.Transitive, roles_eq_term_A_iff, roles_eq_term_P_iff]
  exact ⟨fun ⟨⟨i, hi, _⟩, j, hj, _⟩ ↦ ⟨⟨i, hi⟩, j, hj⟩,
    fun ⟨⟨i, hi⟩, j, hj⟩ ↦ ⟨⟨i, hi, .inl ⟨j, hj⟩⟩, j, hj, .inl ⟨i, hi⟩⟩⟩

/-- Under A-alignment a construction with an A has a P. -/
theorem exists_term_P_of_term_A (ht : t.sole = t.agent) (h : t.roles c i = .term .A) :
    ∃ j, t.roles c j = .term .P := by
  obtain ⟨hi, ⟨j, hj⟩ | hne⟩ := roles_eq_term_A_iff.mp h
  · exact ⟨j, roles_eq_term_P_iff.mpr ⟨hj, .inl ⟨i, hi⟩⟩⟩
  · exact absurd ht.symm hne

/-- Under P-alignment a construction with a P has an A. -/
theorem exists_term_A_of_term_P (ht : t.sole = t.patient) (h : t.roles c i = .term .P) :
    ∃ j, t.roles c j = .term .A := by
  obtain ⟨hi, ⟨j, hj⟩ | hne⟩ := roles_eq_term_P_iff.mp h
  · exact ⟨j, roles_eq_term_A_iff.mpr ⟨hj, .inl ⟨i, hi⟩⟩⟩
  · exact absurd ht.symm hne

/-- Under A-alignment the construction of roles is impersonal exactly when no term has the agent
coding, the obligatory coding of the language. -/
theorem impersonal_roles_iff (ht : t.sole = t.agent) :
    (t.roles c).Impersonal ↔ ∀ i, c i ≠ .term t.agent := by
  have hne := t.agent_ne_patient
  simp only [Construction.Impersonal, ne_eq, roles_eq_term_A_iff, roles_eq_term_S_iff, ht]
  refine forall_congr' fun i ↦ ⟨fun h hi ↦ ?_, fun h ↦ ⟨fun h' ↦ h h'.1, fun h' ↦ h h'.1⟩⟩
  by_cases hP : ∃ j, c j = .term t.patient
  · exact h.1 ⟨hi, .inl hP⟩
  · exact h.2 ⟨hi, fun _ ↦ hP, fun h' ↦ absurd h' hne⟩

/-- Under P-alignment the construction of roles has neither a P nor an S, an anti-impersonal
construction, exactly when no term has the patient coding. -/
theorem forall_ne_term_P_and_ne_term_S_iff (ht : t.sole = t.patient) :
    (∀ i, t.roles c i ≠ .term .P ∧ t.roles c i ≠ .term .S) ↔ ∀ i, c i ≠ .term t.patient := by
  have hne := t.agent_ne_patient
  simp only [ne_eq, roles_eq_term_P_iff, roles_eq_term_S_iff, ht]
  refine forall_congr' fun i ↦ ⟨fun h hi ↦ ?_, fun h ↦ ⟨fun h' ↦ h h'.1, fun h' ↦ h h'.1⟩⟩
  by_cases hA : ∃ j, c j = .term t.agent
  · exact h.1 ⟨hi, .inl hA⟩
  · exact h.2 ⟨hi, fun h' ↦ absurd h'.symm hne, fun _ ↦ hA⟩

/-- Under P-alignment no alternation is an I-passivization: a P kept in the derived construction
has an A beside it. -/
theorem not_isImpersonalPassivization (ht : t.sole = t.patient) :
    ¬ (t.roles c).IsImpersonalPassivization (t.roles d) := fun h ↦
  let ⟨_, _, hp⟩ := h.transitive
  let ⟨j, hj⟩ := exists_term_A_of_term_P ht (h.eq_term_P hp)
  (h.impersonal j).1 hj

/-- Under A-alignment the derived construction of an antipassivization has a term with the agent
coding. -/
theorem exists_eq_term_agent_of_isAntipassivization (ht : t.sole = t.agent)
    (h : (t.roles c).IsAntipassivization (t.roles d)) : ∃ i, d i = .term t.agent :=
  let ⟨⟨a, ha⟩, _⟩ := h.transitive
  (h.A_to_S_or_A a ha).elim (fun hS ↦ ⟨a, ht ▸ (roles_eq_term_S_iff.mp hS).1⟩)
    fun hA ↦ ⟨a, (roles_eq_term_A_iff.mp hA).1⟩

variable (t c d)

/-- In D-applicativization the applied phrase is a dative oblique, a term with the coding `dat`
of the recipient of a verb of giving ([creissels-2024] §8.3.5). -/
structure IsDApplicativization (dat : κ) (applied : ι) : Prop
    extends (t.roles c).IsApplicativization (t.roles d) applied where
  /-- The applied participant is a dative. -/
  eq_dative : d applied = .term dat

/-- In the reflexivization or reciprocalization of an intransitive construction, the roles
expressed as S and as a dative oblique, a term with the coding `dat`, are cumulated by the S of
the derived construction ([creissels-2024] §8.3.3). -/
def IsDativeCumulation (dat : κ) : Prop :=
  ∃ a p, a ≠ p ∧ t.roles c a = .term .S ∧ c p = .term dat ∧
    t.roles d a = .term .S ∧ t.roles d p = .term .S

end Roles

end TransitiveCoding

/-- The coded construction of a diathesis whose core arguments bear the cases of `a`. A nominal
term is labelled with its case, the subject's or that of its place among the core objects, and
an adpositional or clausal term with none, so that it has no core role. -/
def _root_.Verb.CaseFrame.coded {C : Type*} (a : Verb.CaseFrame C) {n : ℕ} (d : Diathesis n) :
    Fin n → Status (Option C) := fun i ↦
  match d.links.get i with
  | none => .absent
  | some s =>
    match d.get? s with
    | some .incorporated => .incorporated
    | some (.implicit _) => .implicit
    | some p =>
      if p.IsNominal then
        .term <| match s with
          | .external => some a.subject
          | s => (d.coreObjects.idxOf? s).bind (a.objects[·]?)
      else if p.IsExpressed then .term none else .absent
    | none => .absent

end Voice
