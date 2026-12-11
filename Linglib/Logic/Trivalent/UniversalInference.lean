/-
Copyright (c) 2026 Patrick Elliott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Elliott, Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Regular

import Mathlib.Order.Cover

/-!
# Universal inferences of trivalent quantifiers

A trivalent quantifier `T` has a universal entailment over a domain `R` when `T A` is true only if
the predicate `A` is defined throughout `R`, a universal anti-entailment when `T A` is false only
then, and a universal presupposition when it has both, so that `T A` is defined only if `A` is
defined throughout `R`.

For the Peters-Kleene deployment of a quantifier `Q` these properties turn on single steps. The
deployment has a universal entailment over `R` when `Q` never holds of both a set and the set with
one more element of `R`, and a universal presupposition when `Q` flips at every such step.

The deployment of `Q` presupposing `R` is the deployment of `Q` at the predicates defined
throughout `R` and is undefined at any other. It is the greatest regular extension of `Q` with a
universal presupposition over `R`, as deployment is the greatest regular extension of `Q`, and the
two coincide exactly when the deployment has a universal presupposition over `R`. The universal
projection of `Q` over `R` has the value of `Q` at the positive extension of a predicate defined
throughout `R` and is undefined at any other. It is regular exactly when `Q` lives on `R`, and it is
then the deployment of `Q` presupposing `R`.

## Main definitions

* `Trivalent.UniversalEntailment`, `Trivalent.UniversalAntiEntailment`,
  `Trivalent.UniversalPresupposition`: the universal inferences of a trivalent quantifier over a
  domain.
* `Trivalent.deployQuantifierPresupposing`: the deployment of a quantifier presupposing a domain.
* `Quantifier.universalProjection`, `Quantifier.Det.universalProjection`: the universal projection
  of a quantifier over a domain, and of a determiner over its restrictor.

## Main results

* `Trivalent.universalEntailment_deployQuantifier_iff`,
  `Trivalent.universalPresupposition_deployQuantifier_iff`: the universal inferences of a deployed
  quantifier, by single steps.
* `Trivalent.UniversalPresupposition.kLE_deployQuantifierPresupposing`: deployment presupposing `R`
  is the greatest regular extension with a universal presupposition over `R`.
* `Trivalent.deployQuantifierPresupposing_eq_deployQuantifier_iff`: it is the deployment exactly
  when the deployment has a universal presupposition over `R`.
* `Quantifier.isRegular_universalProjection_iff`: universal projection over `R` is regular exactly
  when the quantifier lives on `R`.
* `Quantifier.universalProjection_eq_deployQuantifierPresupposing`: the universal projection of a
  quantifier that lives on `R` is its deployment presupposing `R`.

## Implementation notes

The definitions take any `(α → Trivalent) → Trivalent`, so they apply to the other trivalent
quantifiers of `Linglib.Logic.Trivalent.Quantifier` as well as to deployed ones. The domain lets one
notion cover quantifiers, over the whole universe, and determiners, over the restrictor.

## References

* [george-2014]
-/

@[expose] public section

namespace Trivalent

open Bilattice

variable {α : Type*} {R : Set α} {T : (α → Trivalent) → Trivalent} {Q : Set α → Prop}

/-- A trivalent quantifier has a **universal entailment** over a domain when it is true of a
predicate only if the predicate is defined throughout the domain. -/
def UniversalEntailment (R : Set α) (T : (α → Trivalent) → Trivalent) : Prop :=
  ∀ A, T A = .true → ∀ a ∈ R, A a ≠ .undefined

/-- A trivalent quantifier has a **universal anti-entailment** over a domain when it is false of a
predicate only if the predicate is defined throughout the domain. -/
def UniversalAntiEntailment (R : Set α) (T : (α → Trivalent) → Trivalent) : Prop :=
  ∀ A, T A = .false → ∀ a ∈ R, A a ≠ .undefined

/-- A trivalent quantifier has a **universal presupposition** over a domain when it has a universal
entailment and a universal anti-entailment there. -/
structure UniversalPresupposition (R : Set α) (T : (α → Trivalent) → Trivalent) : Prop where
  /-- The quantifier is true of a predicate only if the predicate is defined throughout the
  domain. -/
  entailment : UniversalEntailment R T
  /-- The quantifier is false of a predicate only if the predicate is defined throughout the
  domain. -/
  antiEntailment : UniversalAntiEntailment R T

/-- A trivalent quantifier has a universal presupposition over a domain exactly when it is defined
only at the predicates defined throughout the domain. -/
theorem universalPresupposition_iff_forall_ne_undefined :
    UniversalPresupposition R T ↔ ∀ A, T A ≠ .undefined → ∀ a ∈ R, A a ≠ .undefined := by
  refine ⟨fun h A hA ↦ ?_, fun h ↦ ⟨fun A hA ↦ h A (by simp [hA]), fun A hA ↦ h A (by simp [hA])⟩⟩
  cases hT : T A
  exacts [h.antiEntailment A hT, absurd hT hA, h.entailment A hT]

/-- A universal anti-entailment is a universal entailment of the negation. -/
theorem universalAntiEntailment_iff_universalEntailment_compl :
    UniversalAntiEntailment R T ↔ UniversalEntailment R fun A ↦ (T A)ᶜ := by
  simp [UniversalAntiEntailment, UniversalEntailment]

/-- Over a domain `R`, a property of sets that holds throughout the interval of a trivalent
predicate only when the predicate is defined throughout `R` is one that never holds of both a set
and the set with one more element of `R`. -/
theorem forall_mem_interval_imp_iff (P : Set α → Prop) (R : Set α) :
    (∀ A : α → Trivalent, (∀ X ∈ Trivalent.interval A, P X) → ∀ a ∈ R, A a ≠ .undefined) ↔
      ∀ B, ∀ a ∈ R, a ∉ B → ¬ (P B ∧ P (insert a B)) := by
  constructor
  · rintro h B a haR haB ⟨hB, hC⟩
    refine h (ofIcc B (insert a B)) (fun X hX ↦ ?_) a haR (by simp [ofIcc, haB])
    rw [interval_ofIcc (Set.subset_insert a B)] at hX
    rcases (Set.covBy_insert haB).eq_or_eq hX.1 hX.2 with rfl | rfl <;> assumption
  · intro h A hA a haR ha0
    simp only [mem_interval] at hA
    exact h (posExt A) a haR (by simp [ha0]) ⟨hA _ ⟨le_rfl, posExt_subset A⟩,
      hA _ ⟨Set.subset_insert _ _, Set.insert_subset (by simp [ha0]) (posExt_subset A)⟩⟩

/-! ### Deployed quantifiers: single steps -/

/-- A deployed quantifier has a universal entailment over `R` when it never holds of both a set and
the set with one more element of `R`. -/
theorem universalEntailment_deployQuantifier_iff :
    UniversalEntailment R (deployQuantifier Q) ↔
      ∀ B, ∀ a ∈ R, a ∉ B → ¬ (Q B ∧ Q (insert a B)) := by
  rw [← forall_mem_interval_imp_iff]
  simp [UniversalEntailment, deployQuantifier_eq_supervaluationOn, supervaluationOn_eq_true_iff]

/-- A deployed quantifier has a universal anti-entailment exactly when its complement has a
universal entailment. -/
theorem universalAntiEntailment_deployQuantifier_iff_compl :
    UniversalAntiEntailment R (deployQuantifier Q) ↔
      UniversalEntailment R (deployQuantifier Qᶜ) := by
  simp only [universalAntiEntailment_iff_universalEntailment_compl, ← deployQuantifier_compl]

/-- A deployed quantifier has a universal anti-entailment over `R` when it never fails of both a set
and the set with one more element of `R`. -/
theorem universalAntiEntailment_deployQuantifier_iff :
    UniversalAntiEntailment R (deployQuantifier Q) ↔
      ∀ B, ∀ a ∈ R, a ∉ B → ¬ (¬ Q B ∧ ¬ Q (insert a B)) :=
  universalAntiEntailment_deployQuantifier_iff_compl.trans universalEntailment_deployQuantifier_iff

/-- A deployed quantifier has a universal presupposition over `R` when it flips at every step in
`R`. -/
theorem universalPresupposition_deployQuantifier_iff :
    UniversalPresupposition R (deployQuantifier Q) ↔
      ∀ B, ∀ a ∈ R, a ∉ B → (Q (insert a B) ↔ ¬ Q B) := by
  refine ⟨fun h B a haR ha ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · have := universalEntailment_deployQuantifier_iff.1 h.entailment B a haR ha
    have := universalAntiEntailment_deployQuantifier_iff.1 h.antiEntailment B a haR ha
    tauto
  · exact universalEntailment_deployQuantifier_iff.2 fun B a haR ha ↦ by
      have := h B a haR ha; tauto
  · exact universalAntiEntailment_deployQuantifier_iff.2 fun B a haR ha ↦ by
      have := h B a haR ha; tauto

/-! ### Deployment presupposing a domain -/

variable {A : α → Trivalent}

open Classical in
/-- The **deployment** of a quantifier **presupposing** a domain is the deployment of the quantifier
at the predicates defined throughout the domain, and is undefined at any other. -/
noncomputable def deployQuantifierPresupposing (Q : Set α → Prop) (R : Set α) (A : α → Trivalent) :
    Trivalent :=
  transplication (ofProp (∀ a ∈ R, A a ≠ .undefined)) (deployQuantifier Q A)

theorem deployQuantifierPresupposing_of_forall_ne_undefined (h : ∀ a ∈ R, A a ≠ .undefined) :
    deployQuantifierPresupposing Q R A = deployQuantifier Q A := by
  classical rw [deployQuantifierPresupposing, ofProp_eq_true_iff.2 h, transplication_true_left]

theorem deployQuantifierPresupposing_of_not_forall_ne_undefined
    (h : ¬ ∀ a ∈ R, A a ≠ .undefined) : deployQuantifierPresupposing Q R A = .undefined := by
  classical rw [deployQuantifierPresupposing, ofProp_eq_false_iff.2 h, transplication_false_left]

/-- Presupposing the empty domain, deployment is deployment. -/
@[simp] theorem deployQuantifierPresupposing_empty (Q : Set α → Prop) :
    deployQuantifierPresupposing Q ∅ = deployQuantifier Q :=
  funext fun _ ↦ deployQuantifierPresupposing_of_forall_ne_undefined (by simp)

theorem deployQuantifierPresupposing_kLE_deployQuantifier :
    deployQuantifierPresupposing Q R A ≤ₖ deployQuantifier Q A :=
  transplication_kLE _ _

/-- Deployment presupposing a domain has a universal presupposition over it. -/
theorem universalPresupposition_deployQuantifierPresupposing (Q : Set α → Prop) (R : Set α) :
    UniversalPresupposition R (deployQuantifierPresupposing Q R) :=
  universalPresupposition_iff_forall_ne_undefined.2 fun _ hA ↦
    by_contra fun h ↦ hA (deployQuantifierPresupposing_of_not_forall_ne_undefined h)

/-- Deployment presupposing a domain agrees with the quantifier on two-valued predicates. -/
theorem isExtensionOf_deployQuantifierPresupposing (Q : Set α → Prop) (R : Set α) :
    IsExtensionOf Q (deployQuantifierPresupposing Q R) := fun S ↦ by
  classical
  rw [deployQuantifierPresupposing_of_forall_ne_undefined fun _ _ ↦ ofProp_ne_undefined]
  exact isExtensionOf_deployQuantifier Q S

/-- Deployment presupposing a domain is regular. -/
theorem isRegular_deployQuantifierPresupposing (Q : Set α → Prop) (R : Set α) :
    IsRegular (deployQuantifierPresupposing Q R) := fun A A' hAA' ↦ by
  by_cases h : ∀ a ∈ R, A a ≠ .undefined
  · have h' : ∀ a ∈ R, A' a ≠ .undefined := fun a ha ↦
      (kLE_iff.1 (hAA' a)).resolve_left (h a ha) ▸ h a ha
    rw [deployQuantifierPresupposing_of_forall_ne_undefined h,
      deployQuantifierPresupposing_of_forall_ne_undefined h']
    exact isRegular_deployQuantifier Q hAA'
  · rw [deployQuantifierPresupposing_of_not_forall_ne_undefined h]
    exact undefined_kLE _

/-- Deployment presupposing `R` is the greatest regular extension with a universal presupposition
over `R`: a regular extension of `Q` with a universal presupposition over `R` has the value of the
deployment of `Q` presupposing `R` wherever it is defined. -/
theorem UniversalPresupposition.kLE_deployQuantifierPresupposing
    (hR : UniversalPresupposition R T) (hT : IsRegular T) (hQ : IsExtensionOf Q T)
    (A : α → Trivalent) : T A ≤ₖ deployQuantifierPresupposing Q R A := by
  by_cases h : ∀ a ∈ R, A a ≠ .undefined
  · rw [deployQuantifierPresupposing_of_forall_ne_undefined h]
    exact hT.kLE_deployQuantifier hQ A
  · exact kLE_iff.2 (.inl (by_contra fun hTA ↦
      h (universalPresupposition_iff_forall_ne_undefined.1 hR A hTA)))

/-- Deployment presupposing `R` is the deployment exactly when the deployment has a universal
presupposition over `R`. -/
theorem deployQuantifierPresupposing_eq_deployQuantifier_iff :
    deployQuantifierPresupposing Q R = deployQuantifier Q ↔
      UniversalPresupposition R (deployQuantifier Q) :=
  ⟨fun h ↦ h ▸ universalPresupposition_deployQuantifierPresupposing Q R, fun h ↦ funext fun A ↦
    kLE_antisymm deployQuantifierPresupposing_kLE_deployQuantifier
      (h.kLE_deployQuantifierPresupposing (isRegular_deployQuantifier Q)
        (isExtensionOf_deployQuantifier Q) A)⟩

end Trivalent

/-! ### Universal projection -/

namespace Quantifier

open Trivalent Bilattice

variable {α : Type*} {R : Set α} {Q : Quantifier α} {A : α → Trivalent}

open Classical in
/-- The **universal projection** of a quantifier over a domain has the quantifier's value at the
positive extension of its argument where the argument is defined throughout the domain, and is
undefined elsewhere. -/
noncomputable def universalProjection (Q : Quantifier α) (R : Set α) (A : α → Trivalent) :
    Trivalent :=
  transplication (ofProp (∀ u ∈ R, A u ≠ .undefined)) (ofProp (Q (posExt A)))

/-- The **universal projection** of a determiner reads the restrictor at its positive extension
and is defined where the scope is defined throughout it. -/
noncomputable def Det.universalProjection (D : Det α) (B A : α → Trivalent) : Trivalent :=
  (D (posExt B)).universalProjection (posExt B) A

open Classical in
theorem universalProjection_of_forall_ne_undefined (h : ∀ u ∈ R, A u ≠ .undefined) :
    Q.universalProjection R A = ofProp (Q (posExt A)) := by
  rw [universalProjection, ofProp_eq_true_iff.2 h, transplication_true_left]

@[simp]
theorem universalProjection_eq_undefined_iff :
    Q.universalProjection R A = .undefined ↔ ¬ ∀ u ∈ R, A u ≠ .undefined := by
  simp [universalProjection]

@[simp]
theorem universalProjection_eq_true_iff :
    Q.universalProjection R A = .true ↔ (∀ u ∈ R, A u ≠ .undefined) ∧ Q (posExt A) := by
  simp [universalProjection]

@[simp]
theorem universalProjection_eq_false_iff :
    Q.universalProjection R A = .false ↔ (∀ u ∈ R, A u ≠ .undefined) ∧ ¬ Q (posExt A) := by
  simp [universalProjection]

@[simp]
theorem Det.universalProjection_eq_undefined_iff {D : Det α} {B : α → Trivalent} :
    D.universalProjection B A = .undefined ↔ ¬ ∀ u, B u = .true → A u ≠ .undefined :=
  Quantifier.universalProjection_eq_undefined_iff

@[simp]
theorem Det.universalProjection_eq_true_iff {D : Det α} {B : α → Trivalent} :
    D.universalProjection B A = .true ↔
      (∀ u, B u = .true → A u ≠ .undefined) ∧ D (posExt B) (posExt A) :=
  Quantifier.universalProjection_eq_true_iff

/-- The universal projection of a quantifier presupposes that the predicate is defined throughout
the domain. -/
theorem universalPresupposition_universalProjection (Q : Quantifier α) (R : Set α) :
    UniversalPresupposition R (Q.universalProjection R) :=
  ⟨fun _ h ↦ (universalProjection_eq_true_iff.1 h).1,
    fun _ h ↦ (universalProjection_eq_false_iff.1 h).1⟩

/-- The universal projection of a quantifier agrees with the quantifier on two-valued predicates. -/
theorem isExtensionOf_universalProjection (Q : Quantifier α) (R : Set α) :
    IsExtensionOf Q (Q.universalProjection R) := fun S ↦ by
  classical
  rw [universalProjection_of_forall_ne_undefined fun _ _ ↦ ofProp_ne_undefined,
    show posExt (fun u ↦ ofProp (u ∈ S)) = S from Set.ext fun _ ↦ ofProp_eq_true_iff]

/-! ### Regularity -/

/-- The universal projection of a quantifier that lives on `R` is its deployment presupposing
`R`. -/
theorem universalProjection_eq_deployQuantifierPresupposing (hQ : Set.DependsOn Q R) :
    Q.universalProjection R = deployQuantifierPresupposing Q R := funext fun A ↦ by
  classical
  by_cases h : ∀ u ∈ R, A u ≠ .undefined
  · rw [universalProjection_of_forall_ne_undefined h,
      deployQuantifierPresupposing_of_forall_ne_undefined h, deployQuantifier_of_dependsOn hQ h]
  · rw [universalProjection_eq_undefined_iff.2 h,
      deployQuantifierPresupposing_of_not_forall_ne_undefined h]

/-- Universal projection of a quantifier that lives on `R` is regular. -/
theorem isRegular_universalProjection (hQ : Set.DependsOn Q R) :
    IsRegular (Q.universalProjection R) :=
  universalProjection_eq_deployQuantifierPresupposing hQ ▸
    isRegular_deployQuantifierPresupposing Q R

/-- Universal projection over `R` is regular exactly when the quantifier lives on `R`. -/
theorem isRegular_universalProjection_iff :
    IsRegular (Q.universalProjection R) ↔ Set.DependsOn Q R := by
  classical
  refine ⟨fun h ↦ Set.dependsOn_iff.2 fun X ↦ ?_, isRegular_universalProjection⟩
  have hA : ∀ u ∈ R, ofIcc (R ∩ X) X u ≠ .undefined := fun u hu ↦ by
    by_cases hX : u ∈ X <;> simp [ofIcc, hu, hX]
  have hle := h (A := ofIcc (R ∩ X) X) (A' := fun u ↦ ofProp (u ∈ X)) (interval_le_interval.1 (by
    rw [interval_ofProp, interval_ofIcc Set.inter_subset_right]
    exact NonemptyInterval.le_def.2 ⟨Set.inter_subset_right, le_rfl⟩))
  rw [universalProjection_of_forall_ne_undefined hA, isExtensionOf_universalProjection Q R X,
    show posExt (ofIcc (R ∩ X) X) = R ∩ X from Set.ext fun _ ↦ ofIcc_eq_true_iff,
    kLE_ofProp_iff] at hle
  exact propext (by simpa using hle)

/-! ### Universal projection and deployment -/

/-- For a quantifier that lives on `R`, universal projection has the deployed value wherever it
is defined. -/
theorem universalProjection_kLE_deployQuantifier (hQ : Set.DependsOn Q R) :
    Q.universalProjection R A ≤ₖ deployQuantifier Q A :=
  universalProjection_eq_deployQuantifierPresupposing hQ ▸
    deployQuantifierPresupposing_kLE_deployQuantifier

/-- The deployment of a quantifier that lives on `R` is its universal projection over `R` exactly
when it has a universal presupposition over `R`. -/
theorem deployQuantifier_eq_universalProjection_iff (hQ : Set.DependsOn Q R) :
    deployQuantifier Q = Q.universalProjection R ↔
      UniversalPresupposition R (deployQuantifier Q) := by
  rw [universalProjection_eq_deployQuantifierPresupposing hQ, eq_comm,
    deployQuantifierPresupposing_eq_deployQuantifier_iff]

/-- A deployed quantifier that lives on `R` and has a universal entailment over `R` is true of the
predicates its universal projection over `R` is true of. -/
theorem _root_.Trivalent.UniversalEntailment.deployQuantifier_eq_true_iff
    (h : UniversalEntailment R (deployQuantifier Q)) (hQ : Set.DependsOn Q R) :
    deployQuantifier Q A = .true ↔ Q.universalProjection R A = .true := by
  have hle := universalProjection_kLE_deployQuantifier (A := A) hQ
  refine ⟨fun hA ↦ ?_, (kLE_iff_eq_true_imp_eq_false_imp.1 hle).1⟩
  rcases kLE_iff.1 hle with hu | he
  · exact absurd (h A hA) (universalProjection_eq_undefined_iff.1 hu)
  · exact he.trans hA

end Quantifier
