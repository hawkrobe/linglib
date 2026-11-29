/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Alternatives.WithAlternatives
public import Linglib.Semantics.Exhaustification.Basic

/-!
# Plain and strong values

Scalar implicatures can be computed in parallel with plain meanings: each constituent has a
*plain value*, a set of *scalar alternatives*, and a *strong value*, the plain value together
with the implicatures computed so far. The alternatives of an application are the alternatives of
the function applied to the plain value of the argument when the function is a scalar term, and
otherwise the plain value of the function applied to the alternatives of the argument. *Krifka's
rule* conjoins the strong value with the denial of the alternatives that asymmetrically entail
the plain value. *Strong Application* applies the strong value of the function to the strong value
of the argument, unless the function is downward entailing: then it applies to the plain value of
the argument, and the images of the argument's alternatives that asymmetrically entail the plain
result are denied.

## Main definitions

* `WithStrong`: a plain value with its alternatives and a strong value.
* `WithStrong.appAlternatives`: the alternatives of an application.
* `WithStrong.strengthen`: Krifka's rule.
* `WithStrong.applyRegular`, `WithStrong.recalibrate`, `WithStrong.strongApply`: Strong
  Application through a function that is not downward entailing, through one that is, and the
  choice between them.
* `WithStrong.doubt`, `WithStrong.conj`, `WithStrong.disj`: complementation and the two
  connectives on the scale of *or* and *and*.

## Main results

* `WithStrong.appAlternatives_eq_seq`: where one daughter is not scalar, the alternatives of an
  application are those of pointwise composition.
* `WithStrong.lexical_strengthen_strong_eq_exh`: on a scale, Krifka's rule is exhaustification.
* `WithStrong.doubt_conj_strong`: under *doubt*, a conjunction implicates the disjunction.

## Implementation notes

* The scalar assertion denies the weakest alternative that asymmetrically entails the plain
  value, and nothing when there is none. `WithStrong.strengthen` denies every alternative that
  asymmetrically entails the plain value, which is the same wherever a weakest one exists.
* A constituent has a set of admissible strong values, Krifka's rule being optional.
  `WithStrong.strong` is one value, and a step of a computation applies the rule or does not.
* A function is a scalar term when its alternatives are more than its own value. Downward
  entailing is `Antitone`, so a constant function counts as downward entailing.

## References

* [chierchia-2004]
* [krifka-1995a]
* [rooth-1992]
-/

@[expose] public section

open Set
open Exhaustification (excludes exh mem_excludes mem_exh)

universe u

variable {α β : Type*} {W W' : Type*}

theorem Set.pair_inter_Iio [Preorder α] {a b : α} (h : b < a) :
    ({a, b} : Set α) ∩ Iio a = {b} := by
  ext c
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Iio]
  constructor
  · rintro ⟨rfl | rfl, hc⟩
    exacts [(lt_irrefl c hc).elim, rfl]
  · rintro rfl
    exact ⟨Or.inr rfl, h⟩

namespace WithStrong

/-! ### Alternatives of an application -/

open Classical in
/-- The alternatives of an application: the function applied to the argument's alternatives when
the function's alternatives are only its value, and otherwise the function's alternatives applied
to the argument. -/
noncomputable def appAlternatives (F : WithAlternatives (α → β)) (x : WithAlternatives α) :
    Set β :=
  if F.Given F.ordinary then F.ordinary '' x.alternatives else (· x.ordinary) '' F.alternatives

section AppAlternatives

variable {F : WithAlternatives (α → β)} {x : WithAlternatives α}

theorem appAlternatives_of_given (h : F.Given F.ordinary) :
    appAlternatives F x = F.ordinary '' x.alternatives :=
  ite_eq_left h

theorem appAlternatives_of_not_given (h : ¬F.Given F.ordinary) :
    appAlternatives F x = (· x.ordinary) '' F.alternatives :=
  ite_eq_right h

theorem appAlternatives_eq_seq {α β : Type u} {F : WithAlternatives (α → β)}
    {x : WithAlternatives α} (h : F.Given F.ordinary ∨ x.Given x.ordinary) :
    appAlternatives F x = (F <*> x).alternatives := by
  by_cases hF : F.Given F.ordinary
  · rw [appAlternatives_of_given hF, hF.alternatives_seq]
  · rw [appAlternatives_of_not_given hF, WithAlternatives.alternatives_seq,
      h.resolve_left hF, seq_singleton]

end AppAlternatives

end WithStrong

/-! ### Plain and strong values -/

/-- The values the parallel recursion assigns to a node: its plain value and scalar alternatives,
a meaning of alternative semantics, together with its strong value. -/
structure WithStrong (α : Type*) extends WithAlternatives α where
  /-- The strong value `‖α‖^S`. -/
  strong : α

namespace WithStrong

/-- A lexical item, whose alternatives are its scale and whose strong value is its plain
value. -/
def lexical (x : α) (ALT : Set α) : WithStrong α :=
  ⟨⟨x, ALT⟩, x⟩

/-- The Strength Condition: the strong value is not strictly weaker than the plain value. -/
def StrengthCondition (m : WithStrong (Set W)) : Prop :=
  ¬m.ordinary ⊂ m.strong

/-- Krifka's rule: at a scope site, conjoin the strong value with the exclusion of the alternatives
that asymmetrically entail the plain value. -/
def strengthen (m : WithStrong (Set W)) : WithStrong (Set W) :=
  { m with strong := m.strong ∩ excludes (m.alternatives ∩ Iio m.ordinary) m.ordinary }

/-- Strong Application to a function that is not downward entailing: the function's strong value
applies to the argument's strong value. -/
noncomputable def applyRegular (F : WithStrong (α → β)) (x : WithStrong α) : WithStrong β :=
  ⟨⟨F.ordinary x.ordinary, appAlternatives F.toWithAlternatives x.toWithAlternatives⟩,
    F.strong x.strong⟩

/-- Strong Application to a downward-entailing function: the function's strong value applies to
the argument's plain value, conjoined with the exclusion of the images of the argument's
alternatives that asymmetrically entail the plain result. -/
noncomputable def recalibrate (F : WithStrong (Set W → Set W')) (x : WithStrong (Set W)) :
    WithStrong (Set W') :=
  ⟨⟨F.ordinary x.ordinary, appAlternatives F.toWithAlternatives x.toWithAlternatives⟩,
    F.strong x.ordinary ∩
      excludes (F.ordinary '' x.alternatives ∩ Iio (F.ordinary x.ordinary)) (F.ordinary x.ordinary)⟩

open Classical in
/-- Strong Application: regular application through a function that is not downward entailing,
recalibration through one that is. -/
noncomputable def strongApply (F : WithStrong (Set W → Set W')) (x : WithStrong (Set W)) :
    WithStrong (Set W') :=
  if Antitone F.ordinary then F.recalibrate x else F.applyRegular x

/-! ### Krifka's rule -/

variable {m : WithStrong (Set W)} {w : W}

@[simp]
theorem mem_strengthen_strong :
    w ∈ m.strengthen.strong ↔ w ∈ m.strong ∧ ∀ a ∈ m.alternatives, a ⊂ m.ordinary → w ∉ a := by
  simp only [strengthen, mem_inter_iff]
  exact and_congr_right fun _ ↦ Exhaustification.mem_excludes_inter_Iio

theorem strengthen_strong_ssubset (hsc : m.strong ⊆ m.ordinary)
    (h : ∃ a ∈ m.alternatives, a ⊂ m.ordinary ∧ a.Nonempty) :
    m.strengthen.strong ⊂ m.ordinary := by
  obtain ⟨a, haALT, haφ, w, hwa⟩ := h
  exact (ssubset_iff_of_subset (inter_subset_left.trans hsc)).2
    ⟨w, haφ.1 hwa, fun hmem ↦ (mem_strengthen_strong.1 hmem).2 a haALT haφ hwa⟩

-- the scalar assertion of the appendix's (2)
theorem strengthen_strong_eq_of_isGreatest {a₀ : Set W}
    (h : IsGreatest (m.alternatives ∩ Iio m.ordinary) a₀) :
    m.strengthen.strong = m.strong ∩ a₀ᶜ := by
  ext w
  simp only [mem_strengthen_strong, mem_inter_iff, mem_compl_iff]
  exact ⟨fun ⟨hw, hall⟩ ↦ ⟨hw, hall a₀ h.1.1 h.1.2⟩,
    fun ⟨hw, h₀⟩ ↦ ⟨hw, fun a haA haφ hwa ↦ h₀ (h.2 ⟨haA, haφ⟩ hwa)⟩⟩

theorem strengthen_strong_eq_sdiff {ψ : Set W} (h : m.alternatives ∩ Iio m.ordinary = {ψ}) :
    m.strengthen.strong = m.strong \ ψ := by
  rw [strengthen_strong_eq_of_isGreatest (h ▸ isGreatest_singleton), sdiff_eq]

-- the contradiction clause of the appendix's (2)
theorem strengthen_strong_eq_self (h : ∀ a ∈ m.alternatives, ¬a ⊂ m.ordinary) :
    m.strengthen.strong = m.strong :=
  inter_subset_left.antisymm fun _ hw ↦
    mem_strengthen_strong.2 ⟨hw, fun a ha hss ↦ (h a ha hss).elim⟩

theorem strengthen_strong_lexical_pair {φ ψ : Set W} (h : ψ ⊂ φ) :
    (lexical φ {φ, ψ}).strengthen.strong = φ \ ψ :=
  strengthen_strong_eq_sdiff (pair_inter_Iio h)

theorem lexical_strengthen_strong_eq_exh {φ : Set W} {ALT : Set (Set W)}
    (h : ∀ a ∈ ALT, a ⊆ φ ∨ φ ⊆ a) : (lexical φ ALT).strengthen.strong = exh ALT φ := by
  rw [← Exhaustification.exh_inter_Iio_eq_exh h]
  rfl

/-! ### Strong Application -/

variable {F : WithStrong (Set W → Set W')} {x : WithStrong (Set W)} {v : W'}

theorem strongApply_of_antitone (h : Antitone F.ordinary) : F.strongApply x = F.recalibrate x :=
  ite_eq_left h

theorem strongApply_of_not_antitone (h : ¬Antitone F.ordinary) :
    F.strongApply x = F.applyRegular x :=
  ite_eq_right h

@[simp]
theorem strongApply_ordinary : (F.strongApply x).ordinary = F.ordinary x.ordinary := by
  unfold strongApply; split_ifs <;> rfl

theorem recalibrate_strong :
    (F.recalibrate x).strong =
      (⟨⟨F.ordinary x.ordinary, F.ordinary '' x.alternatives⟩, F.strong x.ordinary⟩ :
        WithStrong (Set W')).strengthen.strong :=
  rfl

@[simp]
theorem mem_recalibrate_strong :
    v ∈ (F.recalibrate x).strong ↔
      v ∈ F.strong x.ordinary ∧
        ∀ a ∈ x.alternatives, F.ordinary a ⊂ F.ordinary x.ordinary → v ∉ F.ordinary a := by
  rw [recalibrate_strong, mem_strengthen_strong, forall_mem_image]

-- (84)
theorem recalibrate_strong_eq_of_isGreatest {ψ₀ : Set W'}
    (h : IsGreatest (F.ordinary '' x.alternatives ∩ Iio (F.ordinary x.ordinary)) ψ₀) :
    (F.recalibrate x).strong = F.strong x.ordinary ∩ ψ₀ᶜ := by
  rw [recalibrate_strong]
  exact strengthen_strong_eq_of_isGreatest h

theorem applyRegular_strong_subset (hf : Monotone F.ordinary) (hF : F.strong ≤ F.ordinary)
    (hx : x.strong ⊆ x.ordinary) : (F.applyRegular x).strong ⊆ (F.applyRegular x).ordinary :=
  fun _ hv ↦ hf hx (hF _ hv)

theorem recalibrate_strong_subset (hF : F.strong ≤ F.ordinary) :
    (F.recalibrate x).strong ⊆ (F.recalibrate x).ordinary :=
  fun _ hv ↦ hF _ hv.1

/-- Passing a nonvacuous implicature through a strictly antitone function, as *doubt* is,
violates the Strength Condition (79). -/
theorem not_strengthCondition_applyRegular (hf : StrictAnti F.ordinary) (hF : F.strong = F.ordinary)
    (hx : x.strong ⊂ x.ordinary) : ¬(F.applyRegular x).StrengthCondition := fun h ↦
  h (show F.ordinary x.ordinary < F.strong x.strong from hF ▸ hf hx)

/-! ### *Doubt* and the connectives -/

/-- *Doubt*, taken as complementation. -/
def doubt : WithStrong (Set W → Set W) :=
  .lexical compl {compl}

/-- *`A` and*, on the scale of *or* and *and*. -/
def conj (A : Set W) : WithStrong (Set W → Set W) :=
  .lexical (A ∩ ·) {(A ∩ ·), (A ∪ ·)}

/-- *`A` or*, on the scale of *or* and *and*. -/
def disj (A : Set W) : WithStrong (Set W → Set W) :=
  .lexical (A ∪ ·) {(A ∩ ·), (A ∪ ·)}

section Connectives

variable {A B : Set W} {x : WithStrong (Set W)}

@[simp]
theorem mem_doubt_strongApply_strong {v : W} :
    v ∈ (doubt.strongApply x).strong ↔
      v ∉ x.ordinary ∧ ∀ a ∈ x.alternatives, x.ordinary ⊂ a → v ∈ a := by
  rw [strongApply_of_antitone (compl_antitone _), mem_recalibrate_strong]
  simp only [doubt, lexical, mem_compl_iff, not_not]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ imp_congr_left compl_lt_compl_iff_lt

theorem not_antitone_inter (hA : A.Nonempty) : ¬Antitone (A ∩ ·) := fun h ↦
  hA.ne_empty (by simpa using h (empty_subset univ))

theorem not_antitone_union (hA : A ≠ univ) : ¬Antitone (A ∪ ·) := fun h ↦
  hA (eq_univ_of_univ_subset (by simpa using h (empty_subset univ)))

private theorem inter_ne_union [Nonempty W] (A : Set W) : (A ∩ ·) ≠ (A ∪ ·) := fun h ↦ by
  have h₀ : A = ∅ := by simpa using (congrFun h ∅).symm
  have h₁ : A = univ := by simpa using congrFun h univ
  exact (h₀ ▸ empty_ne_univ) h₁

private theorem pair_ne_singleton [Nonempty W] (A : Set W) {f : Set W → Set W} :
    ({(A ∩ ·), (A ∪ ·)} : Set (Set W → Set W)) ≠ {f} := fun h ↦ by
  have h₁ : (A ∩ ·) = f := (Set.ext_iff.1 h _).1 (Or.inl rfl)
  have h₂ : (A ∪ ·) = f := (Set.ext_iff.1 h _).1 (Or.inr rfl)
  exact inter_ne_union A (h₁.trans h₂.symm)

theorem conj_strongApply (hA : A.Nonempty) :
    (conj A).strongApply x =
      ⟨⟨A ∩ x.ordinary, {A ∩ x.ordinary, A ∪ x.ordinary}⟩, A ∩ x.strong⟩ := by
  have : Nonempty W := ⟨hA.some⟩
  rw [strongApply_of_not_antitone (not_antitone_inter hA), applyRegular,
    appAlternatives_of_not_given (F := (conj A).toWithAlternatives) (pair_ne_singleton A)]
  simp [conj, lexical]

theorem disj_strongApply (hA : A.Nonempty) (hA' : A ≠ univ) :
    (disj A).strongApply x =
      ⟨⟨A ∪ x.ordinary, {A ∩ x.ordinary, A ∪ x.ordinary}⟩, A ∪ x.strong⟩ := by
  have : Nonempty W := ⟨hA.some⟩
  rw [strongApply_of_not_antitone (not_antitone_union hA'), applyRegular,
    appAlternatives_of_not_given (F := (disj A).toWithAlternatives) (pair_ne_singleton A)]
  simp [disj, lexical]

/-- Under *doubt*, a conjunction gets the indirect implicature that the disjunction holds
((81)–(83)). -/
theorem doubt_conj_strong (hA : A.Nonempty) (h : A ∩ B ⊂ A ∪ B) :
    (doubt.strongApply ((conj A).strongApply (.lexical B {B}))).strong = (A ∩ B)ᶜ ∩ (A ∪ B) := by
  ext v
  rw [mem_doubt_strongApply_strong, conj_strongApply hA]
  simp only [lexical, forall_mem_insert, mem_singleton_iff, forall_eq]
  exact ⟨fun ⟨h₁, _, h₃⟩ ↦ ⟨h₁, h₃ h⟩, fun ⟨h₁, h₃⟩ ↦ ⟨h₁, fun h' ↦ (h'.2 h'.1).elim, fun _ ↦ h₃⟩⟩

-- (130), and (6) of the appendix
theorem doubt_disj_strong (hA : A.Nonempty) (hA' : A ≠ univ) :
    (doubt.strongApply ((disj A).strongApply (.lexical B {B}))).strong = (A ∪ B)ᶜ := by
  ext v
  rw [mem_doubt_strongApply_strong, disj_strongApply hA hA']
  simp only [lexical, forall_mem_insert, mem_singleton_iff, forall_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ (h'.2 (inter_subset_left.trans subset_union_left)).elim,
    fun h' ↦ (h'.2 h'.1).elim⟩⟩

end Connectives

end WithStrong
