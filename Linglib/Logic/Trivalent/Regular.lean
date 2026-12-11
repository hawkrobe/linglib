/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Deployment
public import Mathlib.Data.Finset.NAry

/-!
# Regular extensions

A three-valued operation is regular when it is monotone for the knowledge order: more information
about its arguments gives more information about its value. Among the regular operations that agree
with a classical one on classical arguments there is a greatest, the supervaluation of the classical
operation over the classical values its arguments leave open. For a binary Boolean operation this is
its strong extension, and for a quantifier it is its deployment. Kleene's strong tables are the
strong extensions of the classical ones, and his weak tables are regular extensions that say less.

A binary operation is incremental when an undefined first argument is either never tolerated or
always ignored, whatever the second argument is. The left-to-right deployment of a truth function is
its greatest incremental regular extension. For the classical connectives these are the tables of
Peters, which Krahmer calls Middle Kleene. Haug's universal is not regular.

## Main definitions

* `Trivalent.strongExtension₂`: the strong extension of a binary Boolean operation.
* `Trivalent.IsIncremental`: a binary trivalent operation treats an undefined first argument the
  same way whatever its second argument is.
* `Trivalent.IsExtensionOf`, `Trivalent.IsRegular`: a three-valued quantifier extends a classical
  one, and is regular.

## Main results

* `Trivalent.kLE_strongExtension₂`: the strong extension is the greatest regular extension.
* `Trivalent.strongExtension₂_and`, `Trivalent.strongExtension₂_or`,
  `Trivalent.strongExtension₂_imp`, `Trivalent.strongExtension₂_beq`: the Strong Kleene
  connectives are the strong extensions of `&&`, `||`, the material conditional and `==`.
* `Trivalent.meetWeak_kLE_inf`, `Trivalent.joinWeak_kLE_sup`: the Weak Kleene connectives say at
  most what the strong ones do.
* `Trivalent.IsIncremental.kLE_deploy₂`: the deployment of a binary truth function is its greatest
  incremental regular extension.
* `Trivalent.IsIncremental.kLE_meetMiddle`, `Trivalent.IsIncremental.kLE_joinMiddle`,
  `Trivalent.IsIncremental.kLE_joinMiddle_compl`: the Middle Kleene connectives are the greatest
  incremental regular extensions of the classical ones.
* `Trivalent.IsRegular.kLE_deployQuantifier`: the deployment of a quantifier is its greatest
  regular extension.
* `Trivalent.not_isRegular_forallHaug`: Haug's universal is not regular.

## References

* [kleene-1952]
* [george-2014]
* [fox-2008]
* [peters-1979]
* [krahmer-1998]
-/

@[expose] public section

namespace Trivalent

open Bilattice

/-! ### Strong extensions of Boolean operations -/

section StrongExtension

variable {f : Bool → Bool → Bool} {a a' b b' : Trivalent}

/-- The **strong extension** of a binary Boolean operation is its supervaluation over the classical
values its arguments leave open: true or false where every way of settling the arguments gives that
value, and undefined otherwise. -/
def strongExtension₂ (f : Bool → Bool → Bool) (a b : Trivalent) : Trivalent :=
  supervaluation (toFinset a ×ˢ toFinset b) fun p ↦ f p.1 p.2

/-- The strong extension leaves open the values of the operation on the classical values its
arguments leave open. -/
theorem toFinset_strongExtension₂ (f : Bool → Bool → Bool) (a b : Trivalent) :
    toFinset (strongExtension₂ f a b) = Finset.image₂ f (toFinset a) (toFinset b) := by
  rw [strongExtension₂,
    toFinset_supervaluation _ ((toFinset_nonempty a).product (toFinset_nonempty b))]
  simp [Finset.image₂, Function.uncurry_def]

/-- The strong extension agrees with the operation on classical values. -/
@[simp] theorem strongExtension₂_ofProp (f : Bool → Bool → Bool) (P Q : Prop) [Decidable P]
    [Decidable Q] :
    strongExtension₂ f (ofProp P) (ofProp Q) = ofProp (f (decide P) (decide Q)) := by
  simp [strongExtension₂]

/-- The strong extension is regular: more information about the arguments gives more information
about the value. -/
theorem strongExtension₂_kLE_strongExtension₂ (f : Bool → Bool → Bool) (ha : a ≤ₖ a')
    (hb : b ≤ₖ b') : strongExtension₂ f a b ≤ₖ strongExtension₂ f a' b' :=
  supervaluation_kLE_supervaluation _
    (Finset.product_subset_product (kLE_iff_toFinset_subset.1 ha) (kLE_iff_toFinset_subset.1 hb))
    ((toFinset_nonempty a').product (toFinset_nonempty b'))

/-- The strong extension is the greatest regular extension: a regular operation that agrees with a
Boolean operation on classical values has the strong extension's value wherever it is defined.
This is the sense in which [kleene-1952] calls the strong tables the strongest regular extensions
of the classical ones. -/
theorem kLE_strongExtension₂ {g : Trivalent → Trivalent → Trivalent}
    (hg : ∀ ⦃a a' b b'⦄, a ≤ₖ a' → b ≤ₖ b' → g a b ≤ₖ g a' b')
    (hf : ∀ x y : Bool, g (ofProp x) (ofProp y) = ofProp (f x y)) (a b : Trivalent) :
    g a b ≤ₖ strongExtension₂ f a b := by
  refine (kLE_supervaluation_iff ((toFinset_nonempty a).product (toFinset_nonempty b))).2
    fun p hp ↦ ?_
  rw [Finset.mem_product, mem_toFinset, mem_toFinset] at hp
  exact hf p.1 p.2 ▸ hg hp.1 hp.2

/-- Strong Kleene conjunction is the strong extension of `&&`. -/
@[simp] theorem strongExtension₂_and (a b : Trivalent) :
    strongExtension₂ (· && ·) a b = a ⊓ b := by
  revert a b; decide

/-- Strong Kleene disjunction is the strong extension of `||`. -/
@[simp] theorem strongExtension₂_or (a b : Trivalent) :
    strongExtension₂ (· || ·) a b = a ⊔ b := by
  revert a b; decide

/-- The Strong Kleene conditional is the strong extension of the material conditional. -/
@[simp] theorem strongExtension₂_imp (a b : Trivalent) :
    strongExtension₂ (fun x y ↦ !x || y) a b = aᶜ ⊔ b := by
  revert a b; decide

/-- The Strong Kleene biconditional is the strong extension of `==`. -/
@[simp] theorem strongExtension₂_beq (a b : Trivalent) :
    strongExtension₂ (· == ·) a b = (aᶜ ⊔ b) ⊓ (a ⊔ bᶜ) := by
  revert a b; decide

/-- Weak Kleene conjunction is a regular extension of `&&`, so it says at most what the strong
conjunction does. -/
theorem meetWeak_kLE_inf (a b : Trivalent) : meetWeak a b ≤ₖ a ⊓ b :=
  strongExtension₂_and a b ▸ kLE_strongExtension₂ (by decide) (by decide) a b

/-- Weak Kleene disjunction is a regular extension of `||`, so it says at most what the strong
disjunction does. -/
theorem joinWeak_kLE_sup (a b : Trivalent) : joinWeak a b ≤ₖ a ⊔ b :=
  strongExtension₂_or a b ▸ kLE_strongExtension₂ (by decide) (by decide) a b

/-- Weak Kleene conjunction is the strong extension of no Boolean operation, since an undefined
operand makes it undefined even where every way of settling the operand gives the same value. -/
theorem meetWeak_ne_strongExtension₂ (f : Bool → Bool → Bool) :
    meetWeak ≠ strongExtension₂ f := by
  revert f; decide

/-- Weak Kleene disjunction is the strong extension of no Boolean operation. -/
theorem joinWeak_ne_strongExtension₂ (f : Bool → Bool → Bool) :
    joinWeak ≠ strongExtension₂ f := by
  revert f; decide

end StrongExtension

/-! ### Incremental extensions of truth functions -/

section Incremental

variable {f : Prop → Prop} {g : Prop → Prop → Prop} {S : Trivalent → Trivalent}
  {T : Trivalent → Trivalent → Trivalent} {a a' b b' : Trivalent}

theorem repairSet_anti (h : a ≤ₖ b) : b.repairSet ⊆ a.repairSet := by
  rcases kLE_iff.1 h with rfl | rfl
  · simp
  · rfl

theorem kLE_ofProp_of_mem_repairSet {P : Prop} [Decidable P] (h : P ∈ a.repairSet) :
    a ≤ₖ ofProp P := by
  have := mem_repairSet_iff.1 h
  rw [kLE_ofProp_iff]
  cases a <;> simp_all

/-- The deployment of a unary truth function is regular. -/
theorem deploy₁_kLE_deploy₁ (f : Prop → Prop) (h : a ≤ₖ a') : deploy₁ f a ≤ₖ deploy₁ f a' := by
  rw [deploy₁_eq_supervaluationOn, deploy₁_eq_supervaluationOn]
  exact supervaluationOn_kLE_supervaluationOn (repairSet_anti h) a'.repairSet_nonempty

/-- The deployment of a unary truth function is its greatest regular extension. -/
theorem kLE_deploy₁ (hS : ∀ ⦃a a'⦄, a ≤ₖ a' → S a ≤ₖ S a')
    (hf : ∀ (P : Prop) [Decidable P] [Decidable (f P)], S (ofProp P) = ofProp (f P))
    (a : Trivalent) : S a ≤ₖ deploy₁ f a := by
  classical
  rw [deploy₁_eq_supervaluationOn]
  refine (kLE_supervaluationOn_iff a.repairSet_nonempty).2 fun P hP ↦ ?_
  rw [← hf P]
  exact hS (kLE_ofProp_of_mem_repairSet hP)

/-- A binary trivalent operation is **incremental** when an undefined first argument either makes it
undefined whatever its second argument is, or is ignored whatever its second argument is. This is
the condition of [fox-2008] that an undefined value may be ignored only if it can be for every
continuation. -/
def IsIncremental (T : Trivalent → Trivalent → Trivalent) : Prop :=
  (∀ b, T .undefined b = .undefined) ∨ ∀ a b, T .undefined b = T a b

/-- The deployment of a binary truth function is incremental. -/
theorem isIncremental_deploy₂ (g : Prop → Prop → Prop) : IsIncremental (deploy₂ g) := by
  by_cases h : g True = g False
  · exact .inr fun a b ↦ by rw [deploy₂_of_eq _ _ h, deploy₂_of_eq _ _ h]
  · exact .inl fun b ↦ deploy₂_undefined_of_ne b h

/-- The deployment of a binary truth function is regular. -/
theorem deploy₂_kLE_deploy₂ (g : Prop → Prop → Prop) (ha : a ≤ₖ a') (hb : b ≤ₖ b') :
    deploy₂ g a b ≤ₖ deploy₂ g a' b' := by
  by_cases h : g True = g False
  · rw [deploy₂_of_eq a b h, deploy₂_of_eq a' b' h]
    exact deploy₁_kLE_deploy₁ _ hb
  · rcases kLE_iff.1 ha with rfl | rfl
    · rw [deploy₂_undefined_of_ne b h]
      exact undefined_kLE _
    · cases a
      · rw [deploy₂_false, deploy₂_false]
        exact deploy₁_kLE_deploy₁ _ hb
      · rw [deploy₂_undefined_of_ne b h]
        exact undefined_kLE _
      · rw [deploy₂_true, deploy₂_true]
        exact deploy₁_kLE_deploy₁ _ hb

/-- The deployment of a binary truth function is its greatest incremental regular extension: an
incremental regular operation that agrees with the truth function on classical values has the
deployed value wherever it is defined. -/
theorem IsIncremental.kLE_deploy₂ (hi : IsIncremental T)
    (hT : ∀ ⦃a a' b b'⦄, a ≤ₖ a' → b ≤ₖ b' → T a b ≤ₖ T a' b')
    (hg : ∀ (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (g P Q)],
      T (ofProp P) (ofProp Q) = ofProp (g P Q)) (a b : Trivalent) :
    T a b ≤ₖ deploy₂ g a b := by
  classical
  have keyT (b : Trivalent) : T .true b ≤ₖ deploy₁ (g True) b :=
    kLE_deploy₁ (fun _ _ h ↦ hT (kLE_refl _) h) (fun Q _ _ ↦ by simpa using hg True Q) b
  have keyF (b : Trivalent) : T .false b ≤ₖ deploy₁ (g False) b :=
    kLE_deploy₁ (fun _ _ h ↦ hT (kLE_refl _) h) (fun Q _ _ ↦ by simpa using hg False Q) b
  cases a
  · rw [deploy₂_false]
    exact keyF b
  · rcases hi with hu | hig
    · rw [hu]
      exact undefined_kLE _
    · have h : g True = g False := funext fun Q ↦ by
        have e := (hig .true (ofProp Q)).symm.trans (hig .false (ofProp Q))
        have e₁ := hg True Q
        have e₂ := hg False Q
        rw [ofProp_true] at e₁
        rw [ofProp_false] at e₂
        rw [e₁, e₂] at e
        exact propext ⟨fun hq ↦ ofProp_eq_true_iff.1 (e ▸ ofProp_eq_true_iff.2 hq),
          fun hq ↦ ofProp_eq_true_iff.1 (e ▸ ofProp_eq_true_iff.2 hq)⟩
      rw [deploy₂_undefined_of_eq b h, hig .true b]
      exact keyT b
  · rw [deploy₂_true]
    exact keyT b

/-- Middle Kleene conjunction is the greatest incremental regular extension of conjunction. -/
theorem IsIncremental.kLE_meetMiddle (hi : IsIncremental T)
    (hT : ∀ ⦃a a' b b'⦄, a ≤ₖ a' → b ≤ₖ b' → T a b ≤ₖ T a' b')
    (hg : ∀ (P Q : Prop) [Decidable P] [Decidable Q], T (ofProp P) (ofProp Q) = ofProp (P ∧ Q))
    (a b : Trivalent) : T a b ≤ₖ meetMiddle a b := by
  simpa using hi.kLE_deploy₂ (g := And) hT (fun P Q _ _ _ ↦ by convert hg P Q) a b

/-- Middle Kleene disjunction is the greatest incremental regular extension of disjunction. -/
theorem IsIncremental.kLE_joinMiddle (hi : IsIncremental T)
    (hT : ∀ ⦃a a' b b'⦄, a ≤ₖ a' → b ≤ₖ b' → T a b ≤ₖ T a' b')
    (hg : ∀ (P Q : Prop) [Decidable P] [Decidable Q], T (ofProp P) (ofProp Q) = ofProp (P ∨ Q))
    (a b : Trivalent) : T a b ≤ₖ joinMiddle a b := by
  simpa using hi.kLE_deploy₂ (g := Or) hT (fun P Q _ _ _ ↦ by convert hg P Q) a b

/-- The Middle Kleene conditional is the greatest incremental regular extension of the material
conditional. -/
theorem IsIncremental.kLE_joinMiddle_compl (hi : IsIncremental T)
    (hT : ∀ ⦃a a' b b'⦄, a ≤ₖ a' → b ≤ₖ b' → T a b ≤ₖ T a' b')
    (hg : ∀ (P Q : Prop) [Decidable P] [Decidable Q], T (ofProp P) (ofProp Q) = ofProp (P → Q))
    (a b : Trivalent) : T a b ≤ₖ joinMiddle aᶜ b := by
  simpa using hi.kLE_deploy₂ (g := (· → ·)) hT (fun P Q _ _ _ ↦ by convert hg P Q) a b

/-- Strong Kleene conjunction is not incremental: a false second conjunct rescues an undefined
first conjunct, and a true one does not. -/
theorem not_isIncremental_inf : ¬ IsIncremental (· ⊓ · : Trivalent → Trivalent → Trivalent) := by
  rintro (h | h)
  · exact absurd (h .false) (by decide)
  · exact absurd (h .true .true) (by decide)

end Incremental

/-! ### Regular extensions of a quantifier -/

section Regular

variable {U : Type*} {Q : Set U → Prop}

open Classical in
/-- A trivalent quantifier is an extension of `Q` when it has the value of `Q` at every classical
predicate. -/
def IsExtensionOf (Q : Set U → Prop) (T : (U → Trivalent) → Trivalent) : Prop :=
  ∀ R : Set U, T (fun u ↦ ofProp (u ∈ R)) = ofProp (Q R)

/-- A trivalent quantifier is regular when more information about its argument gives more
information about its value ([kleene-1952]). -/
def IsRegular (T : (U → Trivalent) → Trivalent) : Prop :=
  ∀ ⦃A A' : U → Trivalent⦄, (∀ u, A u ≤ₖ A' u) → T A ≤ₖ T A'

variable {T : (U → Trivalent) → Trivalent}

/-- The interval of one predicate is contained in that of another exactly when the first is at
least as informative as the second at every individual. -/
theorem interval_le_interval {A A' : U → Trivalent} :
    Trivalent.interval A' ≤ Trivalent.interval A ↔ ∀ u, A u ≤ₖ A' u := by
  simp only [NonemptyInterval.le_def, fst_interval, snd_interval,
    kLE_iff_eq_true_imp_eq_false_imp]
  exact ⟨fun h u ↦ ⟨fun ht ↦ h.1 ht, fun hf ↦ by_contra fun hn ↦ h.2 hn hf⟩,
    fun h ↦ ⟨fun u hu ↦ (h u).1 hu, fun u hu hn ↦ hu ((h u).2 hn)⟩⟩

/-- The deployment of a quantifier agrees with the quantifier on two-valued predicates. -/
theorem isExtensionOf_deployQuantifier (Q : Set U → Prop) : IsExtensionOf Q (deployQuantifier Q) :=
  fun R ↦ by classical exact deployQuantifier_ofProp Q R

/-- The deployment of a quantifier is regular. -/
theorem isRegular_deployQuantifier (Q : Set U → Prop) : IsRegular (deployQuantifier Q) :=
  fun A A' h ↦ by
    rw [deployQuantifier_eq_supervaluationOn, deployQuantifier_eq_supervaluationOn]
    exact supervaluationOn_kLE_supervaluationOn
      (NonemptyInterval.coe_subset_coe.2 (interval_le_interval.2 h))
      (Trivalent.interval A').coe_nonempty

/-- The deployment of a quantifier is its greatest regular extension in the knowledge order: a
regular extension has the deployed value wherever it is defined. -/
theorem IsRegular.kLE_deployQuantifier (hT : IsRegular T) (hQ : IsExtensionOf Q T)
    (A : U → Trivalent) : T A ≤ₖ deployQuantifier Q A := by
  classical
  rw [deployQuantifier_eq_supervaluationOn]
  refine (kLE_supervaluationOn_iff (Trivalent.interval A).coe_nonempty).2 fun X hX ↦ ?_
  have h := hT (A := A) (A' := fun u ↦ ofProp (u ∈ X))
    (interval_le_interval.1 (by rw [interval_ofProp]; exact hX))
  rwa [hQ X] at h

/-- The Weak Kleene universal quantifier is regular. -/
theorem isRegular_forallWeak : IsRegular (forallWeak (ι := U)) := fun A A' h ↦ by
  rw [kLE_iff]
  by_cases hd : ∀ u, A u ≠ .undefined
  · exact .inr (congrArg _ (funext fun u ↦ (kLE_iff.1 (h u)).resolve_left (hd u)))
  · exact .inl (by simpa using hd)

/-- The Weak Kleene universal quantifier agrees with the classical universal on two-valued
predicates. -/
theorem isExtensionOf_forallWeak : IsExtensionOf (· = Set.univ) (forallWeak (ι := U)) := fun R ↦ by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_ <;> simp [Set.eq_univ_iff_forall]

/-- Haug's universal is not regular: over an undefined instance and a true one it is true, and
making the undefined instance false makes it false. -/
theorem not_isRegular_forallHaug [Nontrivial U] : ¬ IsRegular (forallHaug (W := U)) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne U
  intro h
  have := h (A := fun u ↦ if u = a then .undefined else .true)
    (A' := fun u ↦ if u = a then .false else .true) fun u ↦ by
      split_ifs
      exacts [undefined_kLE _, kLE_iff.2 (.inr rfl)]
  have h₁ : forallHaug (fun u ↦ if u = a then Trivalent.undefined else .true) = .true := by
    rw [forallHaug_eq_true_iff]
    exact ⟨⟨b, by simp [hab.symm]⟩, fun w ↦ by split_ifs <;> decide⟩
  have h₂ : forallHaug (fun u ↦ if u = a then Trivalent.false else .true) = .false := by
    rw [forallHaug_eq_false_iff]
    exact ⟨a, by simp⟩
  rw [h₁, h₂] at this
  exact absurd this (by decide)

end Regular

end Trivalent
