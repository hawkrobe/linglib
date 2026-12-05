/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Knowledge
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.SetNotation

/-!
# Supervaluation

A supervaluation, van Fraassen's notion, gives the verdict of a family of classical valuations: true
if all make the sentence true, false if all make it false, and undefined if they disagree. Over a
nonempty family it is the infimum, in the knowledge order, of the classical values at the members,
so shrinking the family can only add information. Over a product of families the supervaluation of
independent conditions is their Strong Kleene conjunction or disjunction.

A family of propositions is homogeneous at a world when its members are all true there or all
false there, which is where the supervaluation of truth over the family is defined. A homogeneous
predication, in Križ's sense, is such a supervaluation, and presuppositional exhaustification
presupposes homogeneity of its includable alternatives.

## Main definitions

* `Trivalent.supervaluation`: the supervaluation of a property over a finite family.
* `Trivalent.supervaluationOn`: the supervaluation of a predicate over a set.
* `Homogeneity.Homogeneous`: the members of a family of propositions agree at a world.

## Main results

* `Trivalent.toKnow_supervaluation`, `Trivalent.kLE_supervaluation_iff`,
  `Trivalent.kLE_supervaluationOn_iff`: over a nonempty family, the supervaluation is the infimum of
  the classical values in the knowledge order.
* `Trivalent.supervaluation_product_and`, `Trivalent.supervaluation_product_or`: over a product of
  families, supervaluation takes independent conjunctions and disjunctions to `⊓` and `⊔`.
* `Trivalent.supervaluationOn_kLE_forall`, `Trivalent.supervaluationOn_kLE_exists`: over a nonempty
  set, the supervaluation of a predicate has at most the information of its universal and of its
  existential quantification, and it is undefined exactly where the two differ.
* `Trivalent.supervaluationOn_pi_eq_const_of_monotone`: for a monotone `Q`, reading each index at
  a standard of its own gives the supervaluation of reading every index at one.
* `Homogeneity.homogeneous_iff`: a family is homogeneous at a world exactly where the
  supervaluation of truth over it is defined.

## References

* [van-fraassen-1966]
* [lobner-2000]
* [kriz-2016]
* [kriz-2015]
* [delpinal-bassi-sauerland-2024]
-/

@[expose] public section

namespace Trivalent

/-!
### Supervaluation over a finite family

A supervaluation, van Fraassen's notion, gives the verdict of a family of classical valuations: true
if all make the sentence true, false if all make it false, and undefined if they disagree. An empty
family does both vacuously, and here it counts as true.
-/

section Supervaluation

variable {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]

/-- The **supervaluation** of a property over a finite family is true if every member has the
property, false if the family is nonempty and no member has it, and undefined otherwise. -/
def supervaluation : Trivalent :=
  if ∀ a ∈ s, P a then .true else if ∃ a ∈ s, P a then .undefined else .false

theorem supervaluation_eq_true_iff : supervaluation s P = .true ↔ ∀ a ∈ s, P a := by
  unfold supervaluation
  split_ifs with h
  · exact iff_of_true rfl h
  all_goals exact iff_of_false (by decide) h

theorem supervaluation_eq_false_iff :
    supervaluation s P = .false ↔ s.Nonempty ∧ ∀ a ∈ s, ¬ P a := by
  unfold supervaluation
  split_ifs with h₁ h₂
  · simp only [false_iff, not_and, not_forall, not_not]
    exact fun ⟨a, ha⟩ ↦ ⟨a, ha, h₁ a ha⟩
  · simp only [false_iff, not_and, not_forall, not_not]
    exact fun _ ↦ let ⟨a, ha, hp⟩ := h₂; ⟨a, ha, hp⟩
  · push Not at h₁ h₂
    obtain ⟨a, ha, -⟩ := h₁
    exact iff_of_true rfl ⟨⟨a, ha⟩, h₂⟩

theorem supervaluation_eq_undefined_iff :
    supervaluation s P = .undefined ↔ (∃ a ∈ s, P a) ∧ ∃ a ∈ s, ¬ P a := by
  unfold supervaluation; split_ifs <;> simp_all

@[simp] theorem supervaluation_empty : supervaluation ∅ P = .true := by simp [supervaluation]

@[simp] theorem supervaluation_singleton (a : α) : supervaluation {a} P = ofProp (P a) := by
  by_cases h : P a <;> simp [supervaluation, ofProp, h]

variable {s P} in
theorem supervaluation_congr {Q : α → Prop} [DecidablePred Q] (h : ∀ a ∈ s, P a ↔ Q a) :
    supervaluation s P = supervaluation s Q := by
  refine eq_of_eq_undefined_iff_of_eq_true_iff ?_ ?_
  · simp only [supervaluation_eq_undefined_iff]
    exact and_congr (exists_congr fun a ↦ and_congr_right (h a))
      (exists_congr fun a ↦ and_congr_right fun ha ↦ not_congr (h a ha))
  · simp only [supervaluation_eq_true_iff]
    exact forall₂_congr h

theorem supervaluation_image {β : Type*} [DecidableEq β] (f : α → β) (Q : β → Prop)
    [DecidablePred Q] : supervaluation (s.image f) Q = supervaluation s (Q ∘ f) := by
  refine eq_of_eq_undefined_iff_of_eq_true_iff ?_ ?_ <;>
    simp [supervaluation_eq_undefined_iff, supervaluation_eq_true_iff]

variable {s} in
theorem supervaluation_const (hs : s.Nonempty) (q : Prop) [Decidable q] :
    supervaluation s (fun _ ↦ q) = ofProp q := by
  by_cases h : q <;> simp [supervaluation, ofProp, h]
  exact hs

variable {s} in
/-- Over a nonempty family, the supervaluation of the negated property is the negation of the
supervaluation. -/
theorem supervaluation_not (hs : s.Nonempty) :
    supervaluation s (¬ P ·) = (supervaluation s P)ᶜ := by
  cases h : supervaluation s P
  · exact (supervaluation_eq_true_iff ..).2 ((supervaluation_eq_false_iff ..).1 h).2
  · obtain ⟨⟨a, ha, hp⟩, b, hb, hn⟩ := (supervaluation_eq_undefined_iff ..).1 h
    exact (supervaluation_eq_undefined_iff ..).2 ⟨⟨b, hb, hn⟩, a, ha, not_not.2 hp⟩
  · exact (supervaluation_eq_false_iff ..).2
      ⟨hs, fun a ha hn ↦ hn ((supervaluation_eq_true_iff ..).1 h a ha)⟩

/-- Every truth value is the supervaluation, over the two designation standards, of whether it is
designated. True is designated at both standards, false at neither, and undefined at LP alone. -/
@[simp] theorem supervaluation_threshold_le (a : Trivalent) :
    supervaluation Finset.univ (fun d : Designation ↦ d.threshold ≤ a) = a := by
  cases a <;> decide

end Supervaluation

/-! ### The infimum of the knowledge order -/

section Knowledge

open Bilattice

/-- Over a nonempty family, the supervaluation of a property is the meet, in the knowledge order, of
the classical truth values the property has at the members. -/
theorem toKnow_supervaluation {α : Type*} {s : Finset α} (P : α → Prop) [DecidablePred P]
    (hs : s.Nonempty) :
    toKnow (supervaluation s P) = s.inf' hs fun a ↦ toKnow (ofProp (P a)) := by
  cases h : supervaluation s P
  · have := ((supervaluation_eq_false_iff ..).1 h).2
    rw [Finset.inf'_congr hs rfl fun a ha ↦ by rw [ofProp_congr (iff_false_intro (this a ha)),
      ofProp_false], Finset.inf'_const]
  · obtain ⟨⟨a, ha, hp⟩, b, hb, hn⟩ := (supervaluation_eq_undefined_iff ..).1 h
    refine (le_bot_iff.1 ?_).symm
    calc s.inf' hs (fun a ↦ toKnow (ofProp (P a)))
        ≤ toKnow (ofProp (P a)) ⊓ toKnow (ofProp (P b)) :=
          le_inf (Finset.inf'_le _ ha) (Finset.inf'_le _ hb)
      _ = ⊥ := by rw [ofProp_congr (iff_true_intro hp), ofProp_congr (iff_false_intro hn)]; rfl
  · have := (supervaluation_eq_true_iff ..).1 h
    rw [Finset.inf'_congr hs rfl fun a ha ↦ by rw [ofProp_congr (iff_true_intro (this a ha)),
      ofProp_true], Finset.inf'_const]

/-- Over a nonempty family, a value is below the supervaluation in the knowledge order exactly when
it is below the classical value at every member. -/
theorem kLE_supervaluation_iff {α : Type*} {s : Finset α} {P : α → Prop} [DecidablePred P]
    (hs : s.Nonempty) {x : Trivalent} :
    x ≤ₖ supervaluation s P ↔ ∀ a ∈ s, x ≤ₖ ofProp (P a) := by
  rw [kLE_def, toKnow_supervaluation P hs, Finset.le_inf'_iff]
  rfl

/-- Shrinking a family to a nonempty subfamily can only add information to a supervaluation. The
subfamily must be nonempty, since the empty family counts as true by convention, and a larger family
none of whose members has the property is false. -/
theorem supervaluation_kLE_supervaluation {α : Type*} {s t : Finset α} (P : α → Prop)
    [DecidablePred P] (h : s ⊆ t) (hs : s.Nonempty) :
    supervaluation t P ≤ₖ supervaluation s P := by
  rw [kLE_def, toKnow_supervaluation P hs, toKnow_supervaluation P (hs.mono h)]
  exact Finset.inf'_mono _ h hs

end Knowledge

/-! ### Products of families -/

variable {α β ι : Type*} {s : Finset α} {t : Finset β} (P : α → Prop) [DecidablePred P]
  (Q : β → Prop) [DecidablePred Q]

/-- Over a product of nonempty families, the supervaluation of independent conditions on the two
coordinates, conjoined, is the Strong Kleene conjunction of their supervaluations. -/
theorem supervaluation_product_and (hs : s.Nonempty) (ht : t.Nonempty) :
    supervaluation (s ×ˢ t) (fun x ↦ P x.1 ∧ Q x.2) = supervaluation s P ⊓ supervaluation t Q := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · simp only [supervaluation_eq_true_iff, inf_eq_true_iff, Finset.mem_product, and_imp,
      Prod.forall]
    obtain ⟨a₀, ha₀⟩ := hs
    obtain ⟨b₀, hb₀⟩ := ht
    exact ⟨fun h ↦ ⟨fun a ha ↦ (h a b₀ ha hb₀).1, fun b hb ↦ (h a₀ b ha₀ hb).2⟩,
      fun h a b ha hb ↦ ⟨h.1 a ha, h.2 b hb⟩⟩
  · simp only [supervaluation_eq_false_iff, inf_eq_false_iff, hs, ht, hs.product ht,
      true_and, Finset.mem_product, and_imp, Prod.forall, not_and]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_contra! hc
      obtain ⟨⟨a, ha, hPa⟩, b, hb, hQb⟩ := hc
      exact h a b ha hb hPa hQb
    · rintro (h | h) a b ha hb hP hQ
      exacts [h a ha hP, h b hb hQ]

/-- Over a product of nonempty families, the supervaluation of independent conditions on the two
coordinates, disjoined, is the Strong Kleene disjunction of their supervaluations. -/
theorem supervaluation_product_or (hs : s.Nonempty) (ht : t.Nonempty) :
    supervaluation (s ×ˢ t) (fun x ↦ P x.1 ∨ Q x.2) = supervaluation s P ⊔ supervaluation t Q := by
  rw [← compl_compl (supervaluation s P ⊔ _), Trivalent.compl_sup, ← supervaluation_not _ hs,
    ← supervaluation_not _ ht, ← supervaluation_product_and _ _ hs ht,
    ← supervaluation_not _ (hs.product ht)]
  exact supervaluation_congr fun _ _ ↦ by tauto

/-! ### Supervaluation over a set

`supervaluation` decides its cases over a finite family. Over a set they are decided classically,
and over a finite set the two agree. Where the predicate at every member of a set follows from its
value at one member `lo` and implies its value at another `hi`, it holds throughout the set
exactly when it holds at `lo` and fails throughout exactly when it fails at `hi`, so the set has
the supervaluation of the two.

A predication of a whole that is true where the predicate holds of every part and false where it
holds of none is the supervaluation of the predicate over the parts, Löbner's summative
predication. The universal and the existential quantification over the parts agree with it where
it is defined and decide the remaining case, where the predicate holds of some parts only, as
false and as true. -/

section SupervaluationOn

variable {α : Type*} {s : Set α} {P Q : α → Prop}

open Classical in
/-- The supervaluation of `P` over a set is `true` when `P` holds throughout it, `false` when `P`
fails throughout it and it is nonempty, and `undefined` otherwise. -/
noncomputable def supervaluationOn (s : Set α) (P : α → Prop) : Trivalent :=
  if ∀ a ∈ s, P a then .true else if ∃ a ∈ s, P a then .undefined else .false

theorem supervaluationOn_eq_true_iff : supervaluationOn s P = .true ↔ ∀ a ∈ s, P a := by
  unfold supervaluationOn
  split_ifs <;> grind

theorem supervaluationOn_eq_false_iff :
    supervaluationOn s P = .false ↔ s.Nonempty ∧ ∀ a ∈ s, ¬ P a := by
  unfold supervaluationOn
  split_ifs <;> grind [Set.Nonempty]

theorem supervaluationOn_eq_undefined_iff :
    supervaluationOn s P = .undefined ↔ (∃ a ∈ s, P a) ∧ ∃ a ∈ s, ¬ P a := by
  unfold supervaluationOn
  split_ifs <;> simp_all

/-- A supervaluation is defined iff the predicate has one value throughout the set. -/
theorem supervaluationOn_ne_undefined_iff :
    supervaluationOn s P ≠ .undefined ↔ ∀ a ∈ s, ∀ b ∈ s, (P a ↔ P b) := by
  rw [ne_eq, supervaluationOn_eq_undefined_iff]
  grind

open Classical Bilattice in
/-- A supervaluation has at most the information of the universal quantification, which is false
where the predicate holds of some members only. -/
theorem supervaluationOn_kLE_forall : supervaluationOn s P ≤ₖ ofProp (∀ a ∈ s, P a) := by
  rw [kLE_iff_eq_true_imp_eq_false_imp]
  simp only [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff, ofProp_eq_true_iff,
    ofProp_eq_false_iff]
  exact ⟨id, fun ⟨⟨a, ha⟩, h⟩ hall ↦ h a ha (hall a ha)⟩

open Classical Bilattice in
/-- Over a nonempty set, a supervaluation has at most the information of the existential
quantification, which is true where the predicate holds of some members only. -/
theorem supervaluationOn_kLE_exists (hs : s.Nonempty) :
    supervaluationOn s P ≤ₖ ofProp (∃ a ∈ s, P a) := by
  rw [kLE_iff_eq_true_imp_eq_false_imp]
  simp only [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff, ofProp_eq_true_iff,
    ofProp_eq_false_iff]
  exact ⟨fun h ↦ hs.imp fun a ha ↦ ⟨ha, h a ha⟩, fun ⟨_, h⟩ ⟨a, ha, hP⟩ ↦ h a ha hP⟩

open Bilattice in
/-- Over a nonempty set, a value is below the supervaluation in the knowledge order exactly when it
is below the classical value at every member. -/
theorem kLE_supervaluationOn_iff [DecidablePred P] (hs : s.Nonempty) {x : Trivalent} :
    x ≤ₖ supervaluationOn s P ↔ ∀ a ∈ s, x ≤ₖ ofProp (P a) := by
  simp only [kLE_iff_eq_true_imp_eq_false_imp, supervaluationOn_eq_true_iff,
    supervaluationOn_eq_false_iff, ofProp_eq_true_iff, ofProp_eq_false_iff]
  exact ⟨fun h a ha ↦ ⟨fun ht ↦ h.1 ht a ha, fun hf ↦ (h.2 hf).2 a ha⟩,
    fun h ↦ ⟨fun ht a ha ↦ (h a ha).1 ht, fun hf ↦ ⟨hs, fun a ha ↦ (h a ha).2 hf⟩⟩⟩

open Bilattice in
/-- Supervaluation over a smaller nonempty set has at least as much information. -/
theorem supervaluationOn_kLE_supervaluationOn {t : Set α} (h : t ⊆ s) (ht : t.Nonempty) :
    supervaluationOn s P ≤ₖ supervaluationOn t P := by
  classical
  exact (kLE_supervaluationOn_iff ht).2 fun a ha ↦
    (kLE_supervaluationOn_iff (ht.mono h)).1 (kLE_refl _) a (h ha)

/-- Over a nonempty set, a supervaluation is undefined exactly where the universal and the
existential quantification differ. -/
theorem supervaluationOn_eq_undefined_iff_not_forall_iff_exists (hs : s.Nonempty) :
    supervaluationOn s P = .undefined ↔ ¬ ((∀ a ∈ s, P a) ↔ ∃ a ∈ s, P a) := by
  rw [supervaluationOn_eq_undefined_iff]
  constructor
  · rintro ⟨hex, a, ha, hna⟩ h
    exact hna (h.2 hex a ha)
  · intro h
    by_cases hall : ∀ a ∈ s, P a
    · exact absurd ⟨fun _ ↦ hs.imp fun a ha ↦ ⟨ha, hall a ha⟩, fun _ ↦ hall⟩ h
    · refine ⟨by_contra fun hex ↦ h ⟨fun h' ↦ absurd h' hall, fun h' ↦ absurd h' hex⟩, ?_⟩
      push Not at hall
      exact hall

theorem supervaluationOn_singleton (a : α) [Decidable (P a)] :
    supervaluationOn {a} P = ofProp (P a) := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_ <;>
    simp [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff]

theorem nontrivial_of_supervaluationOn_eq_undefined (h : supervaluationOn s P = .undefined) :
    s.Nontrivial :=
  let ⟨⟨_, ha, hPa⟩, _, hb, hPb⟩ := supervaluationOn_eq_undefined_iff.1 h
  Set.nontrivial_of_mem_mem_ne ha hb fun e ↦ hPb (e ▸ hPa)

theorem supervaluationOn_congr (h : ∀ a ∈ s, P a ↔ Q a) :
    supervaluationOn s P = supervaluationOn s Q := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · simp only [supervaluationOn_eq_true_iff]
    exact forall₂_congr h
  · simp only [supervaluationOn_eq_false_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun a ha ↦ not_congr (h a ha)

/-- Over a finite set, supervaluation over the set is the supervaluation of the family. -/
@[simp] theorem supervaluationOn_coe_finset (s : Finset α) [DecidablePred P] :
    supervaluationOn ↑s P = supervaluation s P := by
  simp [supervaluationOn, supervaluation]

theorem supervaluationOn_image {β : Type*} (f : α → β) (Q : β → Prop) :
    supervaluationOn (f '' s) Q = supervaluationOn s (Q ∘ f) := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_ <;>
    simp [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff]

variable {lo hi : α}

/-- Over a set where `P` at each member follows from `P lo` and implies `P hi`, for members `lo`
and `hi`, the supervaluation of `P` is its supervaluation over `lo` and `hi`. -/
theorem supervaluationOn_eq_of_between (hlo : lo ∈ s) (hhi : hi ∈ s)
    (hs : ∀ a ∈ s, (P lo → P a) ∧ (P a → P hi)) :
    supervaluationOn s P = supervaluationOn {lo, hi} P := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · simp only [supervaluationOn_eq_true_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    exact ⟨fun h ↦ ⟨h lo hlo, h hi hhi⟩, fun h a ha ↦ (hs a ha).1 h.1⟩
  · simp only [supervaluationOn_eq_false_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.insert_nonempty, true_and]
    exact ⟨fun h ↦ ⟨h.2 lo hlo, h.2 hi hhi⟩, fun h ↦ ⟨⟨lo, hlo⟩, fun a ha hPa ↦
      h.2 ((hs a ha).2 hPa)⟩⟩

/-- Over a finite family where `P` at each member follows from `P lo` and implies `P hi`, for
members `lo` and `hi`, the supervaluation of `P` is its supervaluation over `lo` and `hi`. -/
theorem supervaluation_eq_of_between [DecidablePred P] [DecidableEq α] {s : Finset α}
    (hlo : lo ∈ s) (hhi : hi ∈ s) (hs : ∀ a ∈ s, (P lo → P a) ∧ (P a → P hi)) :
    supervaluation s P = supervaluation {lo, hi} P := by
  rw [← supervaluationOn_coe_finset, ← supervaluationOn_coe_finset, Finset.coe_insert,
    Finset.coe_singleton]
  exact supervaluationOn_eq_of_between hlo hhi hs

/-- Supervaluation commutes with negation over a nonempty set. -/
theorem supervaluationOn_not (hs : s.Nonempty) :
    supervaluationOn s (¬ P ·) = (supervaluationOn s P)ᶜ := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · simp [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff, hs]
  · simp [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff, hs]

/-- Supervaluation is monotone in the predicate. -/
theorem supervaluationOn_mono (h : ∀ a ∈ s, P a → Q a) :
    supervaluationOn s P ≤ supervaluationOn s Q := by
  rcases trichotomy (supervaluationOn s P) with hP | hP | hP
  · rw [hP]
    exact bot_le
  · rcases trichotomy (supervaluationOn s Q) with hQ | hQ | hQ
    · obtain ⟨⟨a, ha, hPa⟩, -⟩ := supervaluationOn_eq_undefined_iff.1 hP
      exact absurd (h a ha hPa) ((supervaluationOn_eq_false_iff.1 hQ).2 a ha)
    · rw [hP, hQ]
    · rw [hQ]
      exact le_top
  · rw [supervaluationOn_eq_true_iff.2 fun a ha ↦ h a ha (supervaluationOn_eq_true_iff.1 hP a ha)]
    exact le_top

end SupervaluationOn

section Standards

variable {ι : Type*} {Q : (ι → Prop) → Prop} (p : ι → Trivalent)

private theorem between_threshold_le (c : ι → Designation) :
    (fun i ↦ .true ≤ p i) ≤ (fun i ↦ (c i).threshold ≤ p i) ∧
      (fun i ↦ (c i).threshold ≤ p i) ≤ fun i ↦ .undefined ≤ p i := by
  refine ⟨fun i h ↦ le_trans ?_ h, fun i h ↦ le_trans ?_ h⟩ <;> cases c i <;> decide

/-- For a monotone `Q`, reading each index at a standard of its own gives the supervaluation of
reading every index at one standard. -/
theorem supervaluationOn_pi_eq_const_of_monotone (hQ : Monotone Q) :
    supervaluationOn Set.univ (fun c : ι → Designation ↦ Q fun i ↦ (c i).threshold ≤ p i) =
      supervaluationOn Set.univ fun d : Designation ↦ Q fun i ↦ d.threshold ≤ p i := by
  have h := between_threshold_le p
  refine (supervaluationOn_eq_of_between (Set.mem_univ (Function.const ι Designation.k3))
    (Set.mem_univ (Function.const ι Designation.lp)) fun c _ ↦ ⟨hQ (h c).1, hQ (h c).2⟩).trans
    (Eq.trans ?_ (supervaluationOn_eq_of_between (Set.mem_univ Designation.k3)
      (Set.mem_univ Designation.lp) fun d _ ↦ ⟨hQ (h (Function.const ι d)).1,
        hQ (h (Function.const ι d)).2⟩).symm)
  rw [← Set.image_pair, supervaluationOn_image]
  rfl

/-- For an antitone `Q`, reading each index at a standard of its own gives the supervaluation of
reading every index at one standard. -/
theorem supervaluationOn_pi_eq_const_of_antitone (hQ : Antitone Q) :
    supervaluationOn Set.univ (fun c : ι → Designation ↦ Q fun i ↦ (c i).threshold ≤ p i) =
      supervaluationOn Set.univ fun d : Designation ↦ Q fun i ↦ d.threshold ≤ p i := by
  have h := between_threshold_le p
  refine (supervaluationOn_eq_of_between (Set.mem_univ (Function.const ι Designation.lp))
    (Set.mem_univ (Function.const ι Designation.k3)) fun c _ ↦ ⟨hQ (h c).2, hQ (h c).1⟩).trans
    (Eq.trans ?_ (supervaluationOn_eq_of_between (Set.mem_univ Designation.lp)
      (Set.mem_univ Designation.k3) fun d _ ↦ ⟨hQ (h (Function.const ι d)).2,
        hQ (h (Function.const ι d)).1⟩).symm)
  rw [← Set.image_pair, supervaluationOn_image]
  rfl

end Standards

end Trivalent

/-! ### Homogeneous families of propositions -/

namespace Homogeneity

variable {W : Type*}

/-- The propositions of `S` are homogeneous at `w` when they are all true there or all false
there. -/
def Homogeneous (S : Set (Set W)) (w : W) : Prop :=
  (∀ α ∈ S, w ∈ α) ∨ ∀ α ∈ S, w ∉ α

section Homogeneous

variable {S : Set (Set W)} {φ : Set W} {w : W}

@[simp] theorem homogeneous_empty : Homogeneous (∅ : Set (Set W)) w :=
  .inl fun _ h ↦ h.elim

@[simp] theorem homogeneous_pair {p q : Set W} : Homogeneous {p, q} w ↔ (w ∈ p ↔ w ∈ q) := by
  grind [Homogeneous]

/-- Homogeneity at `w` is definedness at `w` of the supervaluation of truth over the family. -/
theorem homogeneous_iff :
    Homogeneous S w ↔ Trivalent.supervaluationOn S (w ∈ ·) ≠ .undefined := by
  rw [Trivalent.supervaluationOn_ne_undefined_iff]
  grind [Homogeneous]

/-- On a finite family, homogeneity at `w` is definedness at `w` of the supervaluation of truth
over the family. -/
theorem homogeneous_coe_iff (s : Finset (Set W)) [DecidablePred fun α : Set W ↦ w ∈ α] :
    Homogeneous (s : Set (Set W)) w ↔ Trivalent.supervaluation s (w ∈ ·) ≠ .undefined := by
  rw [Ne, Trivalent.supervaluation_eq_undefined_iff]
  grind [Homogeneous]

theorem Homogeneous.mem_iff (h : Homogeneous S w) (hl : ⋂₀ S ⊆ φ) (hu : φ ⊆ ⋃₀ S) :
    w ∈ φ ↔ ∀ α ∈ S, w ∈ α := by
  grind [Homogeneous]

theorem Homogeneous.notMem_iff (h : Homogeneous S w) (hl : ⋂₀ S ⊆ φ) (hu : φ ⊆ ⋃₀ S) :
    w ∉ φ ↔ ∀ α ∈ S, w ∉ α := by
  grind [Homogeneous]

end Homogeneous

end Homogeneity
