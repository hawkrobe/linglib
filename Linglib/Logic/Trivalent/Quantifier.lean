/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Logic.Trivalent.Supervaluation
public import Mathlib.Data.Fintype.Pi

/-!
# Trivalent quantifiers

The three-valued quantifiers come in families, as the binary connectives do. Wherever they are
defined the families agree: a universal is false if an instance is false and true if none is. They
differ in when the quantifier is defined. The Weak Kleene quantifiers are undefined as soon as an
instance is. The Strong Kleene quantifiers are defined whenever the instances settle the value:
they are the meet and the join of the instances. Haug's quantifiers are undefined only when every
instance is. Restricted to a pair of instances, each family is its binary connective.

Each family is the quantifier of a theory of how a presupposition projects from the scope of a
quantifier. The Weak Kleene quantifiers project universally over the domain, the inference
Chemla's experiments find robust under universal quantifiers and *no* and weaker under numerals.
Haug's quantifiers project existentially. The Strong Kleene existential, which Fox adopts, is
defined exactly where some instance is true or every instance is false. Mayr and Sauerland keep
universal projection in the semantics and derive the weaker inference by accommodation into the
restrictor.

A three-valued quantifier extends a two-valued one when it agrees with it on two-valued predicates,
and is regular when it is monotone for the knowledge order.

## Main definitions

* `Trivalent.forallWith`, `Trivalent.existsWith`: the quantifiers with a given definedness
  condition.
* `Trivalent.forallWeak`, `Trivalent.existsWeak`: the Weak Kleene quantifiers.
* `Trivalent.forallStrong`, `Trivalent.existsStrong`: the Strong Kleene quantifiers.
* `Trivalent.forallHaug`, `Trivalent.existsHaug`: Haug's quantifiers.

## Main results

* `Trivalent.forallWith_eq_forallWith_of_defined`: two universals agree wherever both are defined.
* `Trivalent.compl_forallStrong`: the Strong Kleene quantifiers are dual under negation.
* `Trivalent.forallWith_pair`: a quantifier over a pair of instances is the binary connective
  with the same definedness condition.
* `Trivalent.existsHaug_meetWeak_presuppose`: under Haug's existential a presupposition projects
  as an existentially quantified presupposition.
* `Trivalent.forallStrong_eq_supervaluation`, `Trivalent.existsStrong_eq_supervaluation`: the
  Strong Kleene quantifiers are supervaluations over the readings of their instances, each at a
  standard of its own.

## Implementation notes

The Strong Kleene quantifiers are explicit definitions rather than `⨅` and `⨆`, because a
`CompleteLinearOrder` instance on `Trivalent` would carry a second `LinearOrder` parent that
instance search prefers, making every later `⊓` noncomputable.

## References

* [haug-2014]
* [coppock-beaver-2015]
* [cooper-2023]
* [chemla-2009a]
* [mayr-sauerland-2015]
* [spector-sudo-2017]
* [fox-2013]
* [george-2014]
* [kleene-1952]
-/

@[expose] public section

namespace Trivalent

open Bilattice

variable {W : Type*}

/-! ### Definedness conditions

A family of quantifiers is fixed by its definedness condition. The Weak Kleene quantifiers are
defined when every instance is, the Strong Kleene quantifiers when the instances settle the
value, and Haug's when some instance is defined, so that a presupposition in the scope of Haug's
quantifier projects existentially. Middle Kleene reads its operands from left to right, so no
quantifier restricts to it on a pair of instances. George's deployment, which derives the Middle
Kleene connectives from the classical ones, takes the instances of a quantifier as a single
argument and so gives the Strong Kleene quantifiers. -/

open Classical in
/-- The **universal quantifier with definedness condition** *D* is undefined unless *D* holds, and
otherwise false if an instance is false and true if none is. -/
noncomputable def forallWith {ι : Sort*} (D : Prop) (p : ι → Trivalent) : Trivalent :=
  if D then if ∃ i, p i = .false then .false else .true else .undefined

/-- The **existential quantifier with definedness condition** *D* is undefined unless *D* holds,
and otherwise true if an instance is true and false if none is. -/
noncomputable def existsWith {ι : Sort*} (D : Prop) (p : ι → Trivalent) : Trivalent :=
  (forallWith D fun i ↦ (p i)ᶜ)ᶜ

section WithFamilies

variable {ι : Sort*} {D D' : Prop} {p : ι → Trivalent}

theorem forallWith_eq_undefined_iff : forallWith D p = .undefined ↔ ¬D := by
  unfold forallWith; split_ifs <;> simp_all

theorem forallWith_eq_false_iff : forallWith D p = .false ↔ D ∧ ∃ i, p i = .false := by
  unfold forallWith; split_ifs <;> simp_all

theorem forallWith_eq_true_iff : forallWith D p = .true ↔ D ∧ ∀ i, p i ≠ .false := by
  unfold forallWith; split_ifs <;> simp_all

theorem existsWith_eq_undefined_iff : existsWith D p = .undefined ↔ ¬D := by
  simp [existsWith, forallWith_eq_undefined_iff]

theorem existsWith_eq_true_iff : existsWith D p = .true ↔ D ∧ ∃ i, p i = .true := by
  simp [existsWith, forallWith_eq_false_iff]

theorem existsWith_eq_false_iff : existsWith D p = .false ↔ D ∧ ∀ i, p i ≠ .true := by
  simp [existsWith, forallWith_eq_true_iff]

/-- Two universals over the same instances have the same value wherever both are defined, so the
families differ only in definedness. -/
theorem forallWith_eq_forallWith_of_defined (hD : D) (hD' : D') :
    forallWith D p = forallWith D' p := by
  unfold forallWith
  rw [ite_eq_left hD, ite_eq_left hD']

theorem forallWith_congr (h : D ↔ D') : forallWith D p = forallWith D' p :=
  eq_of_eq_undefined_iff_of_eq_true_iff
    (by rw [forallWith_eq_undefined_iff, forallWith_eq_undefined_iff, h])
    (by rw [forallWith_eq_true_iff, forallWith_eq_true_iff, h])

theorem existsWith_congr (h : D ↔ D') : existsWith D p = existsWith D' p :=
  congrArg compl (forallWith_congr h)

end WithFamilies

/-! ### Weak Kleene quantifiers -/

/-- The **Weak Kleene universal quantifier** is undefined when an instance is, and classical
otherwise. -/
noncomputable def forallWeak {ι : Sort*} (p : ι → Trivalent) : Trivalent :=
  forallWith (∀ i, p i ≠ .undefined) p

/-- The **Weak Kleene existential quantifier** is undefined when an instance is, and classical
otherwise. -/
noncomputable def existsWeak {ι : Sort*} (p : ι → Trivalent) : Trivalent :=
  existsWith (∀ i, p i ≠ .undefined) p

section WeakQuantifiers

variable {ι : Sort*} {p : ι → Trivalent}

@[simp] theorem forallWeak_eq_undefined_iff :
    forallWeak p = .undefined ↔ ∃ i, p i = .undefined := by
  rw [forallWeak, forallWith_eq_undefined_iff, not_forall]
  simp

@[simp] theorem forallWeak_eq_true_iff : forallWeak p = .true ↔ ∀ i, p i = .true := by
  rw [forallWeak, forallWith_eq_true_iff]
  constructor
  · rintro ⟨hd, hf⟩ i
    cases h : p i
    · exact absurd h (hf i)
    · exact absurd h (hd i)
    · rfl
  · exact fun h => ⟨fun i ↦ by rw [h i]; decide, fun i ↦ by rw [h i]; decide⟩

@[simp] theorem forallWeak_eq_false_iff :
    forallWeak p = .false ↔ (∀ i, p i ≠ .undefined) ∧ ∃ i, p i = .false := by
  rw [forallWeak, forallWith_eq_false_iff]

@[simp] theorem existsWeak_eq_undefined_iff :
    existsWeak p = .undefined ↔ ∃ i, p i = .undefined := by
  rw [existsWeak, existsWith_eq_undefined_iff, not_forall]
  simp

@[simp] theorem existsWeak_eq_true_iff :
    existsWeak p = .true ↔ (∀ i, p i ≠ .undefined) ∧ ∃ i, p i = .true := by
  rw [existsWeak, existsWith_eq_true_iff]

@[simp] theorem existsWeak_eq_false_iff : existsWeak p = .false ↔ ∀ i, p i = .false := by
  rw [existsWeak, existsWith_eq_false_iff]
  constructor
  · rintro ⟨hd, hf⟩ i
    cases h : p i
    · rfl
    · exact absurd h (hd i)
    · exact absurd h (hf i)
  · exact fun h => ⟨fun i ↦ by rw [h i]; decide, fun i ↦ by rw [h i]; decide⟩

end WeakQuantifiers

/-! ### Strong Kleene quantifiers -/

/-- The **Strong Kleene universal quantifier** is the meet of its instances: false when an instance
is false, true when all are true, and undefined otherwise. -/
noncomputable def forallStrong {ι : Sort*} (p : ι → Trivalent) : Trivalent :=
  forallWith ((∃ i, p i = .false) ∨ ∀ i, p i = .true) p

/-- The **Strong Kleene existential quantifier** is the join of its instances: true when an
instance is true, false when all are false, and undefined otherwise. -/
noncomputable def existsStrong {ι : Sort*} (p : ι → Trivalent) : Trivalent :=
  existsWith ((∃ i, p i = .true) ∨ ∀ i, p i = .false) p

section StrongQuantifiers

variable {ι : Sort*} {p : ι → Trivalent}

@[simp] theorem forallStrong_eq_false_iff : forallStrong p = .false ↔ ∃ i, p i = .false := by
  rw [forallStrong, forallWith_eq_false_iff, and_iff_right_iff_imp]
  exact fun h => .inl h

@[simp] theorem forallStrong_eq_true_iff : forallStrong p = .true ↔ ∀ i, p i = .true := by
  rw [forallStrong, forallWith_eq_true_iff]
  constructor
  · rintro ⟨⟨i, hi⟩ | h, hf⟩
    · exact absurd hi (hf i)
    · exact h
  · exact fun h => ⟨.inr h, fun i ↦ by rw [h i]; decide⟩

@[simp] theorem forallStrong_eq_undefined_iff :
    forallStrong p = .undefined ↔ (∀ i, p i ≠ .false) ∧ ∃ i, p i = .undefined := by
  rw [forallStrong, forallWith_eq_undefined_iff, not_or, not_exists, not_forall]
  refine and_congr_right fun hne => exists_congr fun i => ?_
  cases h : p i <;> simp_all

theorem forallStrong_ne_undefined_iff :
    forallStrong p ≠ .undefined ↔ (∃ i, p i = .false) ∨ ∀ i, p i ≠ .undefined := by
  rw [ne_eq, forallStrong_eq_undefined_iff, not_and_or, not_forall_not, not_exists]

@[simp] theorem existsStrong_eq_true_iff : existsStrong p = .true ↔ ∃ i, p i = .true := by
  rw [existsStrong, existsWith_eq_true_iff, and_iff_right_iff_imp]
  exact fun h => .inl h

@[simp] theorem existsStrong_eq_false_iff : existsStrong p = .false ↔ ∀ i, p i = .false := by
  rw [existsStrong, existsWith_eq_false_iff]
  constructor
  · rintro ⟨⟨i, hi⟩ | h, hf⟩
    · exact absurd hi (hf i)
    · exact h
  · exact fun h => ⟨.inr h, fun i ↦ by rw [h i]; decide⟩

@[simp] theorem existsStrong_eq_undefined_iff :
    existsStrong p = .undefined ↔ (∀ i, p i ≠ .true) ∧ ∃ i, p i = .undefined := by
  rw [existsStrong, existsWith_eq_undefined_iff, not_or, not_exists, not_forall]
  refine and_congr_right fun hne => exists_congr fun i => ?_
  cases h : p i <;> simp_all

theorem existsStrong_ne_undefined_iff :
    existsStrong p ≠ .undefined ↔ (∃ i, p i = .true) ∨ ∀ i, p i ≠ .undefined := by
  rw [ne_eq, existsStrong_eq_undefined_iff, not_and_or, not_forall_not, not_exists]

/-- The Strong Kleene quantifiers are dual under Kleene's negation. -/
theorem compl_forallStrong : (forallStrong p)ᶜ = existsStrong fun i ↦ (p i)ᶜ :=
  eq_of_eq_true_iff_of_eq_false_iff (by simp) (by simp)

end StrongQuantifiers

/-! ### Haug's quantifiers -/

/-- **Haug's universal quantifier** skips undefined instances: it is undefined only when every
instance is, false when an instance is false, and true otherwise. -/
noncomputable def forallHaug (p : W → Trivalent) : Trivalent :=
  forallWith (∃ w, p w ≠ .undefined) p

/-- **Haug's existential quantifier** skips undefined instances: it is undefined only when every
instance is, true when an instance is true, and false otherwise. -/
noncomputable def existsHaug (p : W → Trivalent) : Trivalent :=
  existsWith (∃ w, p w ≠ .undefined) p

section HaugQuantifiers

variable {p : W → Trivalent}

@[simp] theorem forallHaug_eq_undefined_iff :
    forallHaug p = .undefined ↔ ∀ w, p w = .undefined := by
  rw [forallHaug, forallWith_eq_undefined_iff, not_exists]
  simp

@[simp] theorem forallHaug_eq_false_iff : forallHaug p = .false ↔ ∃ w, p w = .false := by
  rw [forallHaug, forallWith_eq_false_iff, and_iff_right_iff_imp]
  rintro ⟨w, hw⟩
  exact ⟨w, hw ▸ by decide⟩

@[simp] theorem forallHaug_eq_true_iff :
    forallHaug p = .true ↔ (∃ w, p w ≠ .undefined) ∧ ∀ w, p w ≠ .false := by
  rw [forallHaug, forallWith_eq_true_iff]

@[simp] theorem existsHaug_eq_undefined_iff :
    existsHaug p = .undefined ↔ ∀ w, p w = .undefined := by
  rw [existsHaug, existsWith_eq_undefined_iff, not_exists]
  simp

@[simp] theorem existsHaug_eq_true_iff : existsHaug p = .true ↔ ∃ w, p w = .true := by
  rw [existsHaug, existsWith_eq_true_iff, and_iff_right_iff_imp]
  rintro ⟨w, hw⟩
  exact ⟨w, hw ▸ by decide⟩

@[simp] theorem existsHaug_eq_false_iff :
    existsHaug p = .false ↔ (∃ w, p w ≠ .undefined) ∧ ∀ w, p w ≠ .true := by
  rw [existsHaug, existsWith_eq_false_iff]

end HaugQuantifiers

/-! ### Pairs of instances

A quantifier over a pair of instances is the binary connective with the same definedness
condition. So the Weak Kleene quantifiers restrict to the Weak Kleene connectives, the Strong
Kleene quantifiers to the meet and the join, and Haug's quantifiers to Belnap's connectives. -/

section Pairs

variable (a b : Trivalent)

/-- A universal over a pair of instances is the conjunction with the same definedness condition. -/
theorem forallWith_pair {D : Prop} [Decidable D] :
    forallWith D (fun i : Bool => bif i then a else b) = meetWith D a b := by
  refine eq_of_eq_undefined_iff_of_eq_true_iff ?_ ?_
  · rw [forallWith_eq_undefined_iff, meetWith_eq_undefined_iff]
  · rw [forallWith_eq_true_iff, meetWith_eq_true_iff, Bool.forall_bool]
    exact and_congr_right fun _ => and_comm

/-- An existential over a pair of instances is the disjunction with the same definedness condition.
-/
theorem existsWith_pair {D : Prop} [Decidable D] :
    existsWith D (fun i : Bool => bif i then a else b) = joinWith D a b := by
  refine eq_of_eq_undefined_iff_of_eq_true_iff ?_ ?_
  · rw [existsWith_eq_undefined_iff, joinWith_eq_undefined_iff]
  · rw [existsWith_eq_true_iff, joinWith_eq_true_iff, Bool.exists_bool]
    exact and_congr_right fun _ => or_comm

theorem forallWeak_pair : forallWeak (fun i : Bool => bif i then a else b) = meetWeak a b :=
  (forallWith_congr (Bool.forall_bool.trans and_comm)).trans
    ((forallWith_pair a b).trans (meetWeak_eq_meetWith a b).symm)

theorem existsWeak_pair : existsWeak (fun i : Bool => bif i then a else b) = joinWeak a b :=
  (existsWith_congr (Bool.forall_bool.trans and_comm)).trans
    ((existsWith_pair a b).trans (joinWeak_eq_joinWith a b).symm)

theorem forallStrong_pair :
    forallStrong (fun i : Bool => bif i then a else b) = a ⊓ b :=
  (forallWith_congr
      (or_congr (Bool.exists_bool.trans or_comm) (Bool.forall_bool.trans and_comm))).trans
    ((forallWith_pair a b).trans (inf_eq_meetWith a b).symm)

theorem existsStrong_pair :
    existsStrong (fun i : Bool => bif i then a else b) = a ⊔ b :=
  (existsWith_congr
      (or_congr (Bool.exists_bool.trans or_comm) (Bool.forall_bool.trans and_comm))).trans
    ((existsWith_pair a b).trans (sup_eq_joinWith a b).symm)

/-- Haug's universal over a pair of instances is their Belnap conjunction. -/
theorem forallHaug_pair :
    forallHaug (fun i : Bool => bif i then a else b) = meetBelnap a b :=
  (forallWith_congr (Bool.exists_bool.trans or_comm)).trans
    ((forallWith_pair a b).trans (meetBelnap_eq_meetWith a b).symm)

theorem existsHaug_pair :
    existsHaug (fun i : Bool => bif i then a else b) = joinBelnap a b :=
  (existsWith_congr (Bool.exists_bool.trans or_comm)).trans
    ((existsWith_pair a b).trans (joinBelnap_eq_joinWith a b).symm)

end Pairs

/-! ### Projection from the scope of an existential -/

theorem existsHaug_presuppose_ne_false (p : W → Trivalent) :
    existsHaug (fun w => (p w ⊔ .undefined)) ≠ .false := by
  simp

/-- Quantifier Projection ([coppock-beaver-2015]'s appendix) lets a presupposition under the
existential project as an existentially quantified presupposition, over bivalent `φ` and
`ψ`. -/
theorem existsHaug_meetWeak_presuppose {φ ψ : W → Trivalent} (hφ : IsBivalent φ)
    (hψ : IsBivalent ψ) :
    existsHaug (fun w => meetWeak (φ w ⊔ .undefined) (ψ w)) =
      meetWeak (existsHaug fun w => (φ w ⊔ .undefined))
        (existsHaug fun w => meetWeak (φ w) (ψ w)) := by
  refine eq_of_eq_undefined_iff_of_eq_true_iff ?_ ?_
  · simp only [existsHaug_eq_undefined_iff, meetWeak_eq_undefined_iff,
      sup_undefined_eq_undefined_iff, hφ.ne_undefined,
      hψ.ne_undefined, or_false]
    exact ⟨Or.inl, fun h => h.elim id fun h w => (h w).elim⟩
  · simp only [existsHaug_eq_true_iff, meetWeak_eq_true_iff, sup_undefined_eq_true_iff]
    exact ⟨fun ⟨w, h⟩ => ⟨⟨w, h.1⟩, w, h⟩, fun h => h.2⟩

/-! ### Strong Kleene quantifiers as supervaluations -/

section Supervaluation

variable {α ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Finset α} (R : ι → α → Prop)
  [∀ i, DecidablePred (R i)]

/-- Over the choice functions of nonempty families, the supervaluation of independent conditions
on the choices, all holding, is the Strong Kleene universal over their supervaluations. -/
theorem supervaluation_piFinset_forall (hS : ∀ i, (S i).Nonempty) :
    supervaluation (Fintype.piFinset S) (fun c ↦ ∀ i, R i (c i)) =
      Trivalent.forallStrong fun i ↦ supervaluation (S i) (R i) := by
  choose c₀ hc₀ using hS
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · simp only [supervaluation_eq_true_iff, Trivalent.forallStrong_eq_true_iff,
      Fintype.mem_piFinset]
    refine ⟨fun h i a ha ↦ ?_, fun h c hc i ↦ h i (c i) (hc i)⟩
    simpa using h (Function.update c₀ i a) (fun j ↦ by
      rcases eq_or_ne j i with rfl | hj <;> simp [*]) i
  · simp only [supervaluation_eq_false_iff, Trivalent.forallStrong_eq_false_iff,
      Fintype.mem_piFinset, Fintype.piFinset_nonempty, not_forall]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨i, hi, h⟩ ↦ ⟨fun j ↦ ⟨c₀ j, hc₀ j⟩, fun c hc ↦ ⟨i, h _ (hc i)⟩⟩⟩
    by_contra! hc
    choose c hcS hcR using fun i ↦ hc i ⟨c₀ i, hc₀ i⟩
    obtain ⟨i, hi⟩ := h c hcS
    exact hi (hcR i)

/-- Over the choice functions of nonempty families, the supervaluation of independent conditions
on the choices, one holding, is the Strong Kleene existential over their supervaluations. -/
theorem supervaluation_piFinset_exists (hS : ∀ i, (S i).Nonempty) :
    supervaluation (Fintype.piFinset S) (fun c ↦ ∃ i, R i (c i)) =
      Trivalent.existsStrong fun i ↦ supervaluation (S i) (R i) := by
  have h : (fun i ↦ supervaluation (S i) (R i)) = fun i ↦ (supervaluation (S i) (¬R i ·))ᶜ :=
    funext fun i ↦ by rw [supervaluation_not _ (hS i), compl_compl]
  rw [h, ← Trivalent.compl_forallStrong, ← supervaluation_piFinset_forall _ hS,
    ← supervaluation_not _ (Fintype.piFinset_nonempty.2 hS)]
  exact supervaluation_congr fun _ _ ↦ by simp [not_forall_not]

/-- The Strong Kleene universal is the supervaluation over the readings of its instances, each
at a standard of its own. -/
theorem forallStrong_eq_supervaluation (p : ι → Trivalent) :
    forallStrong p = supervaluation Finset.univ fun c : ι → Designation ↦
      ∀ i, (c i).threshold ≤ p i := by
  simpa using (supervaluation_piFinset_forall (S := fun _ ↦ Finset.univ)
    (fun i (d : Designation) ↦ d.threshold ≤ p i) fun _ ↦ Finset.univ_nonempty).symm

/-- The Strong Kleene existential is the supervaluation over the readings of its instances, each
at a standard of its own. -/
theorem existsStrong_eq_supervaluation (p : ι → Trivalent) :
    existsStrong p = supervaluation Finset.univ fun c : ι → Designation ↦
      ∃ i, (c i).threshold ≤ p i := by
  simpa using (supervaluation_piFinset_exists (S := fun _ ↦ Finset.univ)
    (fun i (d : Designation) ↦ d.threshold ≤ p i) fun _ ↦ Finset.univ_nonempty).symm

end Supervaluation

end Trivalent
