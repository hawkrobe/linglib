/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Proposition

/-!
# Trivalent quantifiers

The three-valued quantifiers come in families, as the binary connectives do. The families share
one rule for truth, that a universal is false when an instance is and true otherwise, and differ
in when the quantifier is defined. The Weak Kleene quantifiers are undefined as soon as an instance
is. The Strong Kleene quantifiers are defined whenever the instances settle the value: they are the
meet and the join of the instances. Haug's quantifiers are undefined only when every instance is.
Restricted to a pair of instances, each family is its binary connective.

Each family is the quantifier of a theory of how a presupposition projects from the scope of a
quantifier. Over the members of a domain, the Weak Kleene quantifiers project universally, as
Chemla's experiments support. Haug's project existentially, as Mayr and Sauerland argue for a
semantic projection that pragmatics then strengthens. The Strong Kleene existential of Kleene and
Fox is defined exactly where some instance is true or every instance is false. Spector and Sudo
delimit when each reading surfaces.

A three-valued quantifier extends a classical one when it agrees with it on two-valued predicates,
and is regular when it is monotone for the knowledge order.

## Main definitions

* `Trivalent.forallWith`, `Trivalent.existsWith`: the quantifiers with a given definedness
  condition.
* `Trivalent.forallWeak`, `Trivalent.existsWeak`: the Weak Kleene quantifiers.
* `Trivalent.forallStrong`, `Trivalent.existsStrong`: the Strong Kleene quantifiers.
* `Trivalent.forallHaug`, `Trivalent.existsHaug`: Haug's quantifiers.
* `Trivalent.IsExtensionOf`, `Trivalent.IsRegular`: a three-valued quantifier extends a classical
  one, and is regular.

## Main results

* `Trivalent.forallWith_eq_forallWith_of_defined`: two universals agree wherever both are defined.
* `Trivalent.compl_forallStrong`: the Strong Kleene quantifiers are dual under negation.
* `Trivalent.forallWith_pair`: a quantifier over a pair of instances is the binary connective
  with the same definedness condition.
* `Trivalent.existsHaug_meetWeak_presuppose`: under Haug's existential a presupposition projects
  as an existentially quantified presupposition.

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

/-- A universal with a definedness condition is undefined exactly when the condition fails. -/
theorem forallWith_eq_undefined_iff : forallWith D p = .undefined ↔ ¬D := by
  unfold forallWith; split_ifs <;> simp_all

/-- A universal with a definedness condition is false exactly when the condition holds and an
instance is false. -/
theorem forallWith_eq_false_iff : forallWith D p = .false ↔ D ∧ ∃ i, p i = .false := by
  unfold forallWith; split_ifs <;> simp_all

/-- A universal with a definedness condition is true exactly when the condition holds and no
instance is false. -/
theorem forallWith_eq_true_iff : forallWith D p = .true ↔ D ∧ ∀ i, p i ≠ .false := by
  unfold forallWith; split_ifs <;> simp_all

/-- An existential with a definedness condition is undefined exactly when the condition fails. -/
theorem existsWith_eq_undefined_iff : existsWith D p = .undefined ↔ ¬D := by
  simp [existsWith, forallWith_eq_undefined_iff]

/-- An existential with a definedness condition is true exactly when the condition holds and an
instance is true. -/
theorem existsWith_eq_true_iff : existsWith D p = .true ↔ D ∧ ∃ i, p i = .true := by
  simp [existsWith, forallWith_eq_false_iff]

/-- An existential with a definedness condition is false exactly when the condition holds and no
instance is true. -/
theorem existsWith_eq_false_iff : existsWith D p = .false ↔ D ∧ ∀ i, p i ≠ .true := by
  simp [existsWith, forallWith_eq_true_iff]

/-- Two universals over the same instances have the same value wherever both are defined, so the
families differ only in definedness. -/
theorem forallWith_eq_forallWith_of_defined (hD : D) (hD' : D') :
    forallWith D p = forallWith D' p := by
  unfold forallWith
  rw [ite_eq_left hD, ite_eq_left hD']

/-- A universal depends on its definedness condition only up to equivalence. -/
theorem forallWith_congr (h : D ↔ D') : forallWith D p = forallWith D' p :=
  eq_of_eq_undefined_iff_of_eq_true_iff
    (by rw [forallWith_eq_undefined_iff, forallWith_eq_undefined_iff, h])
    (by rw [forallWith_eq_true_iff, forallWith_eq_true_iff, h])

/-- An existential depends on its definedness condition only up to equivalence. -/
theorem existsWith_congr (h : D ↔ D') : existsWith D p = existsWith D' p :=
  congrArg compl (forallWith_congr h)

end WithFamilies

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

/-- A Weak Kleene universal is undefined exactly when an instance is. -/
@[simp] theorem forallWeak_eq_undefined_iff :
    forallWeak p = .undefined ↔ ∃ i, p i = .undefined := by
  rw [forallWeak, forallWith_eq_undefined_iff, not_forall]
  simp

/-- A Weak Kleene universal is true exactly when every instance is true. -/
@[simp] theorem forallWeak_eq_true_iff : forallWeak p = .true ↔ ∀ i, p i = .true := by
  rw [forallWeak, forallWith_eq_true_iff]
  constructor
  · rintro ⟨hd, hf⟩ i
    cases h : p i
    · exact absurd h (hf i)
    · exact absurd h (hd i)
    · rfl
  · exact fun h => ⟨fun i ↦ by rw [h i]; decide, fun i ↦ by rw [h i]; decide⟩

/-- A Weak Kleene universal is false exactly when every instance is defined and one is false. -/
@[simp] theorem forallWeak_eq_false_iff :
    forallWeak p = .false ↔ (∀ i, p i ≠ .undefined) ∧ ∃ i, p i = .false := by
  rw [forallWeak, forallWith_eq_false_iff]

/-- A Weak Kleene existential is undefined exactly when an instance is. -/
@[simp] theorem existsWeak_eq_undefined_iff :
    existsWeak p = .undefined ↔ ∃ i, p i = .undefined := by
  rw [existsWeak, existsWith_eq_undefined_iff, not_forall]
  simp

/-- A Weak Kleene existential is true exactly when every instance is defined and one is true. -/
@[simp] theorem existsWeak_eq_true_iff :
    existsWeak p = .true ↔ (∀ i, p i ≠ .undefined) ∧ ∃ i, p i = .true := by
  rw [existsWeak, existsWith_eq_true_iff]

/-- A Weak Kleene existential is false exactly when every instance is false. -/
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

/-- A Strong Kleene universal is false exactly when an instance is false. -/
@[simp] theorem forallStrong_eq_false_iff : forallStrong p = .false ↔ ∃ i, p i = .false := by
  rw [forallStrong, forallWith_eq_false_iff, and_iff_right_iff_imp]
  exact fun h => .inl h

/-- A Strong Kleene universal is true exactly when every instance is true. -/
@[simp] theorem forallStrong_eq_true_iff : forallStrong p = .true ↔ ∀ i, p i = .true := by
  rw [forallStrong, forallWith_eq_true_iff]
  constructor
  · rintro ⟨⟨i, hi⟩ | h, hf⟩
    · exact absurd hi (hf i)
    · exact h
  · exact fun h => ⟨.inr h, fun i ↦ by rw [h i]; decide⟩

/-- A Strong Kleene universal is undefined exactly when no instance is false and one is undefined.
-/
@[simp] theorem forallStrong_eq_undefined_iff :
    forallStrong p = .undefined ↔ (∀ i, p i ≠ .false) ∧ ∃ i, p i = .undefined := by
  rw [forallStrong, forallWith_eq_undefined_iff, not_or, not_exists, not_forall]
  refine and_congr_right fun hne => exists_congr fun i => ?_
  cases h : p i <;> simp_all

/-- A Strong Kleene universal is defined exactly when an instance is false or every instance is
defined. -/
theorem forallStrong_ne_undefined_iff :
    forallStrong p ≠ .undefined ↔ (∃ i, p i = .false) ∨ ∀ i, p i ≠ .undefined := by
  rw [ne_eq, forallStrong_eq_undefined_iff, not_and_or, not_forall_not, not_exists]

/-- A Strong Kleene existential is true exactly when an instance is true. -/
@[simp] theorem existsStrong_eq_true_iff : existsStrong p = .true ↔ ∃ i, p i = .true := by
  rw [existsStrong, existsWith_eq_true_iff, and_iff_right_iff_imp]
  exact fun h => .inl h

/-- A Strong Kleene existential is false exactly when every instance is false. -/
@[simp] theorem existsStrong_eq_false_iff : existsStrong p = .false ↔ ∀ i, p i = .false := by
  rw [existsStrong, existsWith_eq_false_iff]
  constructor
  · rintro ⟨⟨i, hi⟩ | h, hf⟩
    · exact absurd hi (hf i)
    · exact h
  · exact fun h => ⟨.inr h, fun i ↦ by rw [h i]; decide⟩

/-- A Strong Kleene existential is undefined exactly when no instance is true and one is undefined.
-/
@[simp] theorem existsStrong_eq_undefined_iff :
    existsStrong p = .undefined ↔ (∀ i, p i ≠ .true) ∧ ∃ i, p i = .undefined := by
  rw [existsStrong, existsWith_eq_undefined_iff, not_or, not_exists, not_forall]
  refine and_congr_right fun hne => exists_congr fun i => ?_
  cases h : p i <;> simp_all

/-- A Strong Kleene existential is defined exactly when an instance is true or every instance is
defined. -/
theorem existsStrong_ne_undefined_iff :
    existsStrong p ≠ .undefined ↔ (∃ i, p i = .true) ∨ ∀ i, p i ≠ .undefined := by
  rw [ne_eq, existsStrong_eq_undefined_iff, not_and_or, not_forall_not, not_exists]

/-- The Strong Kleene quantifiers are dual under Kleene's negation. -/
theorem compl_forallStrong : (forallStrong p)ᶜ = existsStrong fun i ↦ (p i)ᶜ :=
  eq_of_eq_true_iff_of_eq_false_iff (by simp) (by simp)

end StrongQuantifiers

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

/-- Haug's universal is undefined exactly when every instance is. -/
@[simp] theorem forallHaug_eq_undefined_iff :
    forallHaug p = .undefined ↔ ∀ w, p w = .undefined := by
  rw [forallHaug, forallWith_eq_undefined_iff, not_exists]
  simp

/-- Haug's universal is false exactly when an instance is false. -/
@[simp] theorem forallHaug_eq_false_iff : forallHaug p = .false ↔ ∃ w, p w = .false := by
  rw [forallHaug, forallWith_eq_false_iff, and_iff_right_iff_imp]
  rintro ⟨w, hw⟩
  exact ⟨w, hw ▸ by decide⟩

/-- Haug's universal is true exactly when an instance is defined and none is false. -/
@[simp] theorem forallHaug_eq_true_iff :
    forallHaug p = .true ↔ (∃ w, p w ≠ .undefined) ∧ ∀ w, p w ≠ .false := by
  rw [forallHaug, forallWith_eq_true_iff]

/-- Haug's existential is undefined exactly when every instance is. -/
@[simp] theorem existsHaug_eq_undefined_iff :
    existsHaug p = .undefined ↔ ∀ w, p w = .undefined := by
  rw [existsHaug, existsWith_eq_undefined_iff, not_exists]
  simp

/-- Haug's existential is true exactly when an instance is true. -/
@[simp] theorem existsHaug_eq_true_iff : existsHaug p = .true ↔ ∃ w, p w = .true := by
  rw [existsHaug, existsWith_eq_true_iff, and_iff_right_iff_imp]
  rintro ⟨w, hw⟩
  exact ⟨w, hw ▸ by decide⟩

/-- Haug's existential is false exactly when an instance is defined and none is true. -/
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

/-- The Weak Kleene universal over a pair of instances is their Weak Kleene conjunction. -/
theorem forallWeak_pair : forallWeak (fun i : Bool => bif i then a else b) = meetWeak a b :=
  (forallWith_congr (Bool.forall_bool.trans and_comm)).trans
    ((forallWith_pair a b).trans (meetWeak_eq_meetWith a b).symm)

/-- The Weak Kleene existential over a pair of instances is their Weak Kleene disjunction. -/
theorem existsWeak_pair : existsWeak (fun i : Bool => bif i then a else b) = joinWeak a b :=
  (existsWith_congr (Bool.forall_bool.trans and_comm)).trans
    ((existsWith_pair a b).trans (joinWeak_eq_joinWith a b).symm)

/-- The Strong Kleene universal over a pair of instances is their meet. -/
theorem forallStrong_pair :
    forallStrong (fun i : Bool => bif i then a else b) = a ⊓ b :=
  (forallWith_congr
      (or_congr (Bool.exists_bool.trans or_comm) (Bool.forall_bool.trans and_comm))).trans
    ((forallWith_pair a b).trans (inf_eq_meetWith a b).symm)

/-- The Strong Kleene existential over a pair of instances is their join. -/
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

/-- Haug's existential over a pair of instances is their Belnap disjunction. -/
theorem existsHaug_pair :
    existsHaug (fun i : Bool => bif i then a else b) = joinBelnap a b :=
  (existsWith_congr (Bool.exists_bool.trans or_comm)).trans
    ((existsWith_pair a b).trans (joinBelnap_eq_joinWith a b).symm)

end Pairs

/-- Haug's existential over presuppositions is never false, since a presupposition is true or
undefined. -/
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

/-! ### Regular extensions of a quantifier -/

section Regular

variable {U : Type*}

open Classical in
/-- A trivalent quantifier is an extension of `Q` when it has the value of `Q` at every classical
predicate. -/
def IsExtensionOf (Q : Set U → Prop) (T : (U → Trivalent) → Trivalent) : Prop :=
  ∀ R : Set U, T (fun u ↦ ofProp (u ∈ R)) = ofProp (Q R)

/-- A trivalent quantifier is regular when more information about its argument gives more
information about its value ([kleene-1952]). -/
def IsRegular (T : (U → Trivalent) → Trivalent) : Prop :=
  ∀ ⦃A A' : U → Trivalent⦄, (∀ u, A u ≤ₖ A' u) → T A ≤ₖ T A'

end Regular

end Trivalent
