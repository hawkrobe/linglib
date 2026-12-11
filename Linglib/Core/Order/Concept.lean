/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Concept
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.UpperLower.Basic

/-!
# Formal concepts: attribute implication and restriction

This file adds to mathlib's concept lattice of a relation `r : α → β → Prop` between objects and
attributes.

The object concept of `a` lies below that of `a'` exactly when every attribute of `a'` is one of
`a`, and the attribute concept of `b` lies below that of `b'` exactly when every object with `b`
has `b'`, the *attribute implication* from `b` to `b'`. A preorder on the attributes is reversed
by the attribute concepts exactly when the attributes of each object form a lower set.

A map `f` into the objects pulls a concept back to the concept with the same attributes in the
context `fun a ↦ r (f a)`. The pullback preserves all meets and is surjective.

The extents of the negation of a relation are the sets `{a | {b | r a b} ⊆ t}` cut out by a set
`t` of permitted attributes, and a set is one exactly when it contains every object whose
attributes all belong to its members.

On finite types with a decidable relation, membership in a polar and being an extent are
decidable.

## References

* [birkhoff-1940]
-/

@[expose] public section

open Order Set

namespace Order

section Decidable

variable {α β : Type*} {r : α → β → Prop} {s : Set α} {t : Set β}

theorem isExtent_iff_lowerPolar_upperPolar_subset :
    IsExtent r s ↔ lowerPolar r (upperPolar r s) ⊆ s :=
  isExtent_iff.trans ⟨Eq.subset, fun h ↦ h.antisymm (subset_lowerPolar_upperPolar r s)⟩

variable [∀ a b, Decidable (r a b)]

instance [Fintype α] [DecidablePred (· ∈ s)] (b : β) : Decidable (b ∈ upperPolar r s) :=
  inferInstanceAs (Decidable (∀ a, a ∈ s → r a b))

instance [Fintype β] [DecidablePred (· ∈ t)] (a : α) : Decidable (a ∈ lowerPolar r t) :=
  inferInstanceAs (Decidable (∀ b, b ∈ t → r a b))

instance [Fintype α] [Fintype β] [DecidablePred (· ∈ s)] : Decidable (IsExtent r s) :=
  decidable_of_iff (∀ a, a ∈ lowerPolar r (upperPolar r s) → a ∈ s)
    isExtent_iff_lowerPolar_upperPolar_subset.symm

end Decidable

/-! ### Polars of a negated relation -/

section Not

variable {α β : Type*} (r : α → β → Prop) {s : Set α} {a : α}

theorem lowerPolar_not (t : Set β) :
    lowerPolar (fun a b ↦ ¬ r a b) t = {a | Disjoint {b | r a b} t} :=
  Set.ext fun a ↦ (disjoint_right (s := {b | r a b})).symm

theorem upperPolar_not (s : Set α) :
    upperPolar (fun a b ↦ ¬ r a b) s = (⋃ a ∈ s, {b | r a b})ᶜ :=
  Set.ext fun b ↦ by simp [mem_upperPolar_iff]

theorem mem_extentClosure_not :
    a ∈ extentClosure (fun a b ↦ ¬ r a b) s ↔ {b | r a b} ⊆ ⋃ a' ∈ s, {b | r a' b} := by
  change a ∈ lowerPolar _ (upperPolar _ s) ↔ _
  rw [upperPolar_not, lowerPolar_not, mem_ofPred_eq, disjoint_compl_right_iff_subset]

/-- The extents of the negation of a relation are the sets cut out by a set of permitted
attributes. -/
theorem isExtent_not_iff_exists_subset :
    IsExtent (fun a b ↦ ¬ r a b) s ↔ ∃ t : Set β, s = {a | {b | r a b} ⊆ t} :=
  compl_surjective.exists.trans <| exists_congr fun t ↦ by
    rw [lowerPolar_not, eq_comm]; simp only [disjoint_compl_right_iff_subset]

/-- A set is an extent of the negation of a relation exactly when it contains every object whose
attributes all belong to its members. -/
theorem isExtent_not_iff :
    IsExtent (fun a b ↦ ¬ r a b) s ↔ ∀ a, {b | r a b} ⊆ ⋃ a' ∈ s, {b | r a' b} → a ∈ s :=
  isExtent_iff_lowerPolar_upperPolar_subset.trans
    (forall_congr' fun _ ↦ imp_congr_left (mem_extentClosure_not r))

end Not

end Order

namespace Concept

/-! ### Object and attribute concepts -/

section Implication

variable {α β : Type*} {r : α → β → Prop}

/-- The extent of the object concept of `a` is the objects with every attribute of `a`. -/
theorem mem_extent_ofObject_iff {a a' : α} :
    a' ∈ (ofObject r a).extent ↔ ∀ ⦃b⦄, r a b → r a' b := by
  simp [mem_lowerPolar_iff, mem_upperPolar_iff]

/-- The intent of the attribute concept of `b` is the attributes of every object with `b`. -/
theorem mem_intent_ofAttribute_iff {b b' : β} :
    b' ∈ (ofAttribute r b).intent ↔ ∀ ⦃a⦄, r a b → r a b' := by
  simp [mem_lowerPolar_iff, mem_upperPolar_iff]

/-- The object concept of `a` lies below that of `a'` exactly when every attribute of `a'` is
one of `a`. -/
theorem ofObject_le_ofObject_iff {a a' : α} :
    ofObject r a ≤ ofObject r a' ↔ ∀ ⦃b⦄, r a' b → r a b := by
  rw [ofObjects_le_iff, singleton_subset_iff, mem_extent_ofObject_iff]

/-- The attribute concept of `b` lies below that of `a` exactly when every object with `b`
has `a`. -/
theorem ofAttribute_le_ofAttribute_iff {a b : β} :
    ofAttribute r b ≤ ofAttribute r a ↔ ∀ ⦃x⦄, r x b → r x a := by
  rw [le_ofAttributes_iff, singleton_subset_iff, mem_intent_ofAttribute_iff]

/-- The object concepts follow a preorder on the objects exactly when the objects with each
attribute form a lower set of it. -/
theorem monotone_ofObject_iff [Preorder α] :
    Monotone (ofObject r) ↔ ∀ b, IsLowerSet {a | r a b} := by
  simp only [Monotone, ofObject_le_ofObject_iff, IsLowerSet, Set.mem_ofPred_eq]
  exact ⟨fun h _ _ _ hab hb ↦ h hab hb, fun h _ _ hab _ hb ↦ h _ hab hb⟩

/-- The attribute concepts reverse a preorder on the attributes exactly when the attributes of
every object form a lower set of it. -/
theorem antitone_ofAttribute_iff [Preorder β] :
    Antitone (ofAttribute r) ↔ ∀ x, IsLowerSet {b | r x b} := by
  simp only [Antitone, ofAttribute_le_ofAttribute_iff, IsLowerSet, Set.mem_ofPred_eq]
  exact ⟨fun h _ _ _ hab hb ↦ h hab hb, fun h _ _ hab _ hb ↦ h _ hab hb⟩

end Implication

/-! ### Restricting the objects -/

section Comap

variable {α α' β : Type*} {r : α → β → Prop} (f : α' → α)

/-- Pulling the concepts of `r` back along a map `f` of objects, to the concepts of the context
whose objects are those of `f`'s domain: a concept goes to the one with the same attributes. The
map preserves all meets. -/
def comap : sInfHom (Concept α β r) (Concept α' β fun a ↦ r (f a)) where
  toFun c := ofAttributes _ c.intent
  map_sInf' S := by
    ext a
    simp only [extent_ofAttributes, extent_sInf, Set.biInter_image, mem_lowerPolar_iff,
      Set.mem_iInter₂]
    rw [← mem_lowerPolar_iff, lowerPolar_intent, extent_sInf, Set.mem_iInter₂]
    exact forall₂_congr fun c _ ↦ by rw [← c.lowerPolar_intent]; rfl

variable {f}

@[simp] theorem extent_comap (c : Concept α β r) : (comap f c).extent = f ⁻¹' c.extent := by
  rw [← c.lowerPolar_intent]; rfl

@[simp] theorem comap_ofAttributes (t : Set β) :
    comap f (ofAttributes r t) = ofAttributes _ t :=
  ext (by rw [extent_comap]; rfl)

variable (r f) in
/-- Every concept of the restricted context is the restriction of one of the whole context. -/
theorem comap_surjective : Function.Surjective (comap (r := r) f) :=
  fun c ↦ ⟨ofAttributes r c.intent, (comap_ofAttributes _).trans ofAttributes_intent⟩

end Comap

section Generated

variable {α β : Type*} {r : α → β → Prop}

/-- The join of the concepts two sets of objects generate is the concept their union generates. -/
theorem ofObjects_sup_ofObjects (s s' : Set α) :
    ofObjects r s ⊔ ofObjects r s' = ofObjects r (s ∪ s') :=
  ext' (upperPolar_union r s s').symm

/-- The meet of the concepts two sets of attributes generate is the concept their union
generates. -/
theorem ofAttributes_inf_ofAttributes (t t' : Set β) :
    ofAttributes r t ⊓ ofAttributes r t' = ofAttributes r (t ∪ t') :=
  ext (lowerPolar_union r t t').symm

/-- Adding an attribute to a description leaves its concept unchanged exactly when the
description implies the attribute. -/
theorem ofAttributes_pair_eq_left_iff {b b' : β} :
    ofAttributes r {b, b'} = ofAttribute r b ↔ ofAttribute r b ≤ ofAttribute r b' := by
  rw [← Set.singleton_union, ← ofAttributes_inf_ofAttributes, inf_eq_left]

end Generated

end Concept
