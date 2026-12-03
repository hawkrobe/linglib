/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Knowledge
public import Linglib.Logic.Trivalent.Quantifier
public import Linglib.Logic.Propositional.Trivalent
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Pi

/-!
# Strong Kleene logic as supervaluation

A trivalent value is the supervaluation of its two bivalent readings, true where it is `true` and
true where it is not `false`, its designation at K3 and at LP. Reading each occurrence of an atom at
a standard of its own, independently of its other occurrences, gives the bivalent variants of a
formula, and the Strong Kleene value of the formula is the supervaluation of its bivalent
variants. The same holds of the Strong Kleene quantifiers, each instance read at its own
standard. Spector states the propositional case and uses it to read an occurrence of
presuppositional exhaustification as underspecified between a parse with an exhaustivity operator
and one without.

Uniform supervaluation, which reads every occurrence of an atom at the same standard, is not
Strong Kleene: `p ∨ ¬p` is supertrue where `p` is `undefined`, and Strong Kleene leaves it
undefined.

## Main definitions

* `Propositional.Formula.bivalentVariants`: the formulas over atoms paired with standards that read
  each occurrence of an atom at a standard.
* `Trivalent.supervaluationOn`: the supervaluation of a predicate over a set.

## Main results

* `Trivalent.supervaluation_product_and`, `Trivalent.supervaluation_product_or`: over a product of
  families, supervaluation takes independent conjunctions and disjunctions to `⊓` and `⊔`.
* `Propositional.Formula.eval_strongKleene_eq_supervaluation`: the Strong Kleene value of a formula
  is the supervaluation of its bivalent variants.
* `Trivalent.forallStrong_eq_supervaluation`, `Trivalent.existsStrong_eq_supervaluation`: the
  Strong Kleene quantifiers are supervaluations over the readings of their instances.
* `Trivalent.supervaluationOn_kLE_forall`, `Trivalent.supervaluationOn_kLE_exists`: over a nonempty
  set, the supervaluation of a predicate has at most the information of its universal and of its
  existential quantification, and it is undefined exactly where the two differ.
* `Trivalent.supervaluationOn_pi_eq_const_of_monotone`: for a monotone `Q`, reading each index at
  a standard of its own gives the supervaluation of reading every index at one.

## References

* [spector-2025]
* [lobner-2000]
* [kleene-1952]
* [van-fraassen-1966]
-/

@[expose] public section

namespace Trivalent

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

variable [Fintype ι] [DecidableEq ι] {S : ι → Finset α} (R : ι → α → Prop)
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

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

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

end Trivalent

namespace Propositional.Formula

open Trivalent

variable {Atom : Type*} [DecidableEq Atom]

/-- The bivalent variants of a formula ([spector-2025]) read each occurrence of an atom at a
standard, independently of its other occurrences. -/
def bivalentVariants : Formula Connective Atom → Finset (Formula Connective (Atom × Designation))
  | atom a => Finset.univ.image fun d ↦ atom (a, d)
  | neg φ => φ.bivalentVariants.image neg
  | bin b φ ψ => Finset.image₂ (bin b) φ.bivalentVariants ψ.bivalentVariants

theorem bivalentVariants_nonempty (φ : Formula Connective Atom) : φ.bivalentVariants.Nonempty := by
  induction φ with
  | atom => exact Finset.univ_nonempty.image _
  | neg _ ih => exact ih.image _
  | bin _ _ _ ihφ ihψ => exact ihφ.image₂ ihψ

/-- The Strong Kleene value of a formula is the supervaluation of its bivalent variants, each
occurrence of an atom designated at its standard ([spector-2025], §5). -/
theorem eval_strongKleene_eq_supervaluation (M : Model Atom) (φ : Formula Connective Atom) :
    eval .strongKleene M φ = supervaluation φ.bivalentVariants
      fun ψ ↦ evalBool (fun x ↦ decide (x.2.threshold ≤ M x.1)) ψ = Bool.true := by
  induction φ with
  | atom a =>
    simp only [bivalentVariants, supervaluation_image]
    exact (supervaluation_threshold_le (M a)).symm.trans (supervaluation_congr fun _ _ ↦ by simp)
  | neg φ ih =>
    rw [eval_compl, ih, ← supervaluation_not _ φ.bivalentVariants_nonempty]
    simp only [bivalentVariants, supervaluation_image]
    exact supervaluation_congr fun _ _ ↦ by simp
  | bin b φ ψ ihφ ihψ =>
    cases b
    · simp only [eval_conj, Connectives.strongKleene_conj, ihφ, ihψ]
      rw [← supervaluation_product_and _ _ φ.bivalentVariants_nonempty ψ.bivalentVariants_nonempty]
      simp only [bivalentVariants, ← Finset.image_uncurry_product, supervaluation_image]
      exact supervaluation_congr fun _ _ ↦ by simp [Function.uncurry_def]
    · simp only [eval_disj, Connectives.strongKleene_disj, ihφ, ihψ]
      rw [← supervaluation_product_or _ _ φ.bivalentVariants_nonempty ψ.bivalentVariants_nonempty]
      simp only [bivalentVariants, ← Finset.image_uncurry_product, supervaluation_image]
      exact supervaluation_congr fun _ _ ↦ by simp [Function.uncurry_def]
    · simp only [eval_cond, Connectives.strongKleene_cond, ihφ, ihψ]
      rw [← supervaluation_not _ φ.bivalentVariants_nonempty,
        ← supervaluation_product_or _ _ φ.bivalentVariants_nonempty ψ.bivalentVariants_nonempty]
      simp only [bivalentVariants, ← Finset.image_uncurry_product, supervaluation_image]
      exact supervaluation_congr fun _ _ ↦ by simp [Function.uncurry_def]

end Propositional.Formula
