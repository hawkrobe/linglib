/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.Minimal
public import Mathlib.Order.Preorder.Finite

/-!
# Coloops of a set under a predicate on its subsets

For a predicate `P` on sets, the coloops of a set `A` are the members of `A` that belong to every
maximal subset of `A` satisfying `P`. When `P` is independence in a matroid these are the coloops
of its restriction to `A`, the members of every basis of `A`.

A member `a` of `A` such that `P (insert a X)` whenever `X ⊆ A` and `P X` is a coloop. When `A` is
finite and `P` passes to subsets the converse holds, since every subset satisfying `P` extends to
a maximal one, and all the coloops can then be added at once to a subset satisfying `P`.

## Main definitions

* `Set.coloops`: the members of every maximal subset satisfying a predicate.

## Main statements

* `Set.mem_coloops_of_forall_insert`, `Set.Finite.mem_coloops_iff_forall_insert`: a coloop is a
  member whose insertion preserves the predicate.
* `Set.Finite.union_coloops`: the coloops can be added to a subset satisfying the predicate.
* `Set.Finite.mem_coloops_of_mem_coloops_union`: a coloop of `B ∪ A` in `A` is a coloop of `A`
  under the predicate `fun X ↦ P (B ∪ X)`.
* `Set.coloops_image`: coloops of an image under an injective map.
-/

@[expose] public section

namespace Set

variable {α β : Type*} {P : Set α → Prop} {A B X : Set α} {a : α}

/-- The coloops of `A` under `P`: the members of `A` that belong to every maximal subset of `A`
satisfying `P`. -/
def coloops (P : Set α → Prop) (A : Set α) : Set α :=
  {a ∈ A | ∀ X, Maximal (fun X ↦ X ⊆ A ∧ P X) X → a ∈ X}

theorem mem_coloops :
    a ∈ coloops P A ↔ a ∈ A ∧ ∀ X, Maximal (fun X ↦ X ⊆ A ∧ P X) X → a ∈ X :=
  Iff.rfl

theorem coloops_subset : coloops P A ⊆ A := fun _ h ↦ h.1

theorem _root_.Maximal.coloops_subset (hX : Maximal (fun X ↦ X ⊆ A ∧ P X) X) :
    coloops P A ⊆ X :=
  fun _ h ↦ h.2 X hX

theorem mem_coloops_of_forall_insert (ha : a ∈ A) (h : ∀ X ⊆ A, P X → P (insert a X)) :
    a ∈ coloops P A :=
  ⟨ha, fun X hX ↦ hX.mem_of_prop_insert ⟨insert_subset ha hX.prop.1, h X hX.prop.1 hX.prop.2⟩⟩

theorem Finite.exists_subset_maximal (hA : A.Finite) (hX : X ⊆ A) (hPX : P X) :
    ∃ Y, X ⊆ Y ∧ Maximal (fun Y ↦ Y ⊆ A ∧ P Y) Y :=
  have h : {Y | Y ⊆ A ∧ P Y}.Finite := hA.finite_subsets.subset fun _ h ↦ h.1
  h.exists_le_maximal (a := X) ⟨hX, hPX⟩

/-- The coloops of a finite set can be added to any of its subsets satisfying a predicate that
passes to subsets. -/
theorem Finite.union_coloops (hA : A.Finite) (hP : ∀ ⦃X Y⦄, P Y → X ⊆ Y → P X) (hX : X ⊆ A)
    (hPX : P X) : P (X ∪ coloops P A) :=
  let ⟨_, hXY, hY⟩ := hA.exists_subset_maximal hX hPX
  hP hY.prop.2 (union_subset hXY hY.coloops_subset)

theorem Finite.insert_of_mem_coloops (hA : A.Finite) (hP : ∀ ⦃X Y⦄, P Y → X ⊆ Y → P X)
    (ha : a ∈ coloops P A) (hX : X ⊆ A) (hPX : P X) : P (insert a X) :=
  hP (hA.union_coloops hP hX hPX) (insert_subset (.inr ha) subset_union_left)

/-- A member of a finite set is a coloop iff inserting it preserves the predicate. -/
theorem Finite.mem_coloops_iff_forall_insert (hA : A.Finite)
    (hP : ∀ ⦃X Y⦄, P Y → X ⊆ Y → P X) :
    a ∈ coloops P A ↔ a ∈ A ∧ ∀ X ⊆ A, P X → P (insert a X) :=
  ⟨fun h ↦ ⟨h.1, fun _ ↦ hA.insert_of_mem_coloops hP h⟩,
    fun h ↦ mem_coloops_of_forall_insert h.1 h.2⟩

/-- A coloop of `B ∪ A` that lies in `A` is a coloop of `A` among the sets whose union with `B`
satisfies the predicate. -/
theorem Finite.mem_coloops_of_mem_coloops_union (hA : (B ∪ A).Finite)
    (hP : ∀ ⦃X Y⦄, P Y → X ⊆ Y → P X) (ha : a ∈ coloops P (B ∪ A)) (haA : a ∈ A) :
    a ∈ coloops (fun X ↦ P (B ∪ X)) A :=
  mem_coloops_of_forall_insert haA fun X hX hPX ↦ by
    rw [union_insert]
    exact hA.insert_of_mem_coloops hP ha (union_subset_union_right B hX) hPX

section Image

variable {f : α → β} {Q : Set β → Prop}

theorem maximal_image_iff (hf : f.Injective) :
    Maximal (fun Y ↦ Y ⊆ f '' A ∧ Q Y) (f '' X) ↔ Maximal (fun X ↦ X ⊆ A ∧ Q (f '' X)) X := by
  refine ⟨fun h ↦ ⟨⟨(image_subset_image_iff hf).1 h.prop.1, h.prop.2⟩, fun Z hZ hXZ ↦
    (image_subset_image_iff hf).1 (h.le_of_ge ⟨image_mono hZ.1, hZ.2⟩ (image_mono hXZ))⟩,
    fun h ↦ ⟨⟨image_mono h.prop.1, h.prop.2⟩, fun Y hY hXY ↦ ?_⟩⟩
  have hYf : f '' (f ⁻¹' Y) = Y :=
    image_preimage_eq_of_subset (hY.1.trans (image_subset_range f A))
  have hYA : f ⁻¹' Y ⊆ A := fun x hx ↦ (hf.mem_set_image).1 (hY.1 hx)
  rw [← hYf]
  exact image_mono (h.le_of_ge ⟨hYA, hYf.symm ▸ hY.2⟩ fun x hx ↦ hXY (mem_image_of_mem f hx))

/-- The coloops of the image of a set under an injective map are the images of its coloops under
the predicate pulled back along the map. -/
theorem coloops_image (hf : f.Injective) (Q : Set β → Prop) (A : Set α) :
    coloops Q (f '' A) = f '' coloops (fun X ↦ Q (f '' X)) A := by
  ext b
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ⟨ha, fun X hX ↦ (hf.mem_set_image).1 (h _ ((maximal_image_iff hf).2 hX))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨mem_image_of_mem f ha.1, fun Y hY ↦ ?_⟩
    have hYf : f '' (f ⁻¹' Y) = Y :=
      image_preimage_eq_of_subset (hY.prop.1.trans (image_subset_range f A))
    exact ha.2 _ ((maximal_image_iff hf).1 (hYf.symm ▸ hY))

end Image

end Set
