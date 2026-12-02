module

public import Linglib.Core.Order.OfLowerSets.Lattice
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Families of sets as bases of the lower-set topology

A family `A` of sets induces a preorder `≤[A]`, and the lower sets of a preorder are the open sets
of a topology. Every member of `A` is open in the lower-set topology of `≤[A]`. This file says when
`A` is a basis of that topology: exactly when every principal lower set `{b | b ≤[A] a}` is a
member of `A`. In that case every lower set is a union of members.

On a finite type, or more generally in an Alexandrov-discrete space, a basis of any topology
contains the principal lower sets of the preorder it induces, so there a family contains them just
in case it is a basis of some topology.

Since the complements of the members of `A` induce the reverse preorder, the same results applied
to them describe intersections of members: `A` contains the complement of every principal upper
set just in case every lower set is an intersection of members.

## Main results

* `Preorder.isTopologicalBasis_lowerSet_ofLowerSets_iff`: `A` is a basis of the lower-set topology
  of `≤[A]` just in case it contains every principal lower set.
* `Preorder.forall_setOf_ofLowerSets_le_mem_iff_exists_isTopologicalBasis`: on a finite type, `A`
  contains every principal lower set just in case it is a basis of some topology.
* `Preorder.image_sUnion_powerset_eq_image_sInter_powerset_iff`: the unions of members are the
  intersections of members just in case `A` contains every principal lower set and the complement
  of every principal upper set.

## References

* [kratzer-1981]
* [lewis-1981]
-/

@[expose] public section

open scoped PremiseOrdering
open TopologicalSpace Set

namespace Preorder

variable {α : Type*} {A : Set (Set α)} {a : α} {s : Set α}

theorem setOf_ofLowerSets_le_subset (hs : s ∈ A) (ha : a ∈ s) : {b | b ≤[A] a} ⊆ s :=
  fun b hb ↦ (ofLowerSets_le_iff A b a).1 hb s hs ha

theorem subset_compl_setOf_ofLowerSets_le (hs : s ∈ A) (ha : a ∉ s) : s ⊆ {b | a ≤[A] b}ᶜ :=
  fun b hb hab ↦ ha ((ofLowerSets_le_iff A a b).1 hab s hs hb)

/-! ### Bases -/

/-- A family of sets is a basis of the lower-set topology of the preorder it induces just in case
it contains every principal lower set of that preorder. -/
theorem isTopologicalBasis_lowerSet_ofLowerSets_iff :
    @IsTopologicalBasis α (@Topology.lowerSet α (≤[A])) A ↔ ∀ a, {b | b ≤[A] a} ∈ A := by
  let : Preorder α := ≤[A]
  let : TopologicalSpace α := Topology.lowerSet α
  refine ⟨fun h a ↦ ?_, fun h ↦ isTopologicalBasis_of_isOpen_of_nhds
    (fun s hs ↦ subset_lowerSets_ofLowerSets A hs) fun a u hau hu ↦
      ⟨_, h a, le_refl a, fun b hb ↦ hu hb hau⟩⟩
  obtain ⟨s, hs, has, hsa⟩ := (h.isOpen_iff (s := Iic a)).1 (IsLowerSet.Iic a) a (mem_Iic.2 le_rfl)
  have hsa' : s = {b | b ≤[A] a} := hsa.antisymm (setOf_ofLowerSets_le_subset hs has)
  exact hsa' ▸ hs

/-- A basis of an Alexandrov-discrete topology contains every principal lower set of the preorder
it induces. -/
theorem setOf_ofLowerSets_le_mem_of_isTopologicalBasis [TopologicalSpace α] [AlexandrovDiscrete α]
    (h : IsTopologicalBasis A) (a : α) : {b | b ≤[A] a} ∈ A := by
  obtain ⟨s, hs, has, hsa⟩ :=
    h.isOpen_iff.1 (isOpen_nhdsKer (s := {a})) a (subset_nhdsKer rfl)
  have hsa' : s = {b | b ≤[A] a} := subset_antisymm
    (fun b hb ↦ (ofLowerSets_le_iff A b a).2 fun t ht hat ↦
      nhdsKer_minimal (singleton_subset_iff.2 hat) (h.isOpen ht) (hsa hb))
    (setOf_ofLowerSets_le_subset hs has)
  exact hsa' ▸ hs

/-- On a finite type, a family of sets contains every principal lower set of the preorder it
induces just in case it is a basis of some topology. -/
theorem forall_setOf_ofLowerSets_le_mem_iff_exists_isTopologicalBasis [Finite α] :
    (∀ a, {b | b ≤[A] a} ∈ A) ↔ ∃ t : TopologicalSpace α, @IsTopologicalBasis α t A :=
  ⟨fun h ↦ ⟨_, isTopologicalBasis_lowerSet_ofLowerSets_iff.2 h⟩,
    fun ⟨_, h⟩ a ↦ setOf_ofLowerSets_le_mem_of_isTopologicalBasis h a⟩

/-! ### Unions and intersections of members -/

theorem sUnion_mem_lowerSets_ofLowerSets {S : Set (Set α)} (hS : S ⊆ A) :
    ⋃₀ S ∈ (≤[A]).lowerSets :=
  fun _ _ hba ⟨s, hs, ha⟩ ↦ ⟨s, hs, (ofLowerSets_le_iff A _ _).1 hba s (hS hs) ha⟩

theorem sInter_mem_lowerSets_ofLowerSets {S : Set (Set α)} (hS : S ⊆ A) :
    ⋂₀ S ∈ (≤[A]).lowerSets :=
  fun _ _ hba ha s hs ↦ (ofLowerSets_le_iff A _ _).1 hba s (hS hs) (ha s hs)

theorem setOf_ofLowerSets_le_mem_of_mem_image_sUnion
    (h : {b | b ≤[A] a} ∈ sUnion '' 𝒫 A) : {b | b ≤[A] a} ∈ A := by
  obtain ⟨S, hS, hSa⟩ := h
  obtain ⟨s, hs, has⟩ : a ∈ ⋃₀ S := by
    rw [hSa]
    exact (ofLowerSets_le_iff A a a).2 fun _ _ h ↦ h
  exact ((subset_sUnion_of_mem hs).trans hSa.subset).antisymm
    (setOf_ofLowerSets_le_subset (hS hs) has) ▸ hS hs

theorem compl_setOf_ofLowerSets_le_mem_of_mem_image_sInter
    (h : {b | a ≤[A] b}ᶜ ∈ sInter '' 𝒫 A) : {b | a ≤[A] b}ᶜ ∈ A := by
  obtain ⟨S, hS, hSa⟩ := h
  obtain ⟨s, hs, has⟩ : ∃ s ∈ S, a ∉ s := by
    by_contra hall
    have ha : a ∈ ⋂₀ S := fun s hs ↦ by_contra fun has ↦ hall ⟨s, hs, has⟩
    exact hSa.subset ha ((ofLowerSets_le_iff A a a).2 fun _ _ h ↦ h)
  exact (subset_compl_setOf_ofLowerSets_le (hS hs) has).antisymm
    (hSa.symm.subset.trans (sInter_subset_of_mem hs)) ▸ hS hs

/-- The unions of members of a family are the lower sets of the preorder it induces just in case
the family contains every principal lower set. -/
theorem image_sUnion_powerset_eq_lowerSets_iff :
    sUnion '' 𝒫 A = (≤[A]).lowerSets ↔ ∀ a, {b | b ≤[A] a} ∈ A := by
  refine ⟨fun h a ↦ setOf_ofLowerSets_le_mem_of_mem_image_sUnion ?_,
    fun h ↦ subset_antisymm (image_subset_iff.2 fun S hS ↦ sUnion_mem_lowerSets_ofLowerSets hS)
      fun s hs ↦ ⟨(fun a ↦ {b | (≤[A]).le b a}) '' s, image_subset_iff.2 fun a _ ↦ h a, ?_⟩⟩
  · rw [h]
    exact fun b c hcb hba ↦ (≤[A]).le_trans c b a hcb hba
  · ext b
    simp only [sUnion_image, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨a, ha, hba⟩ ↦ hs hba ha,
      fun hb ↦ ⟨b, hb, (ofLowerSets_le_iff A b b).2 fun _ _ h ↦ h⟩⟩

/-- The intersections of members of a family are the lower sets of the preorder it induces just in
case the family contains the complement of every principal upper set. -/
theorem image_sInter_powerset_eq_lowerSets_iff :
    sInter '' 𝒫 A = (≤[A]).lowerSets ↔ ∀ a, {b | a ≤[A] b}ᶜ ∈ A := by
  refine ⟨fun h a ↦ compl_setOf_ofLowerSets_le_mem_of_mem_image_sInter ?_,
    fun h ↦ subset_antisymm (image_subset_iff.2 fun S hS ↦ sInter_mem_lowerSets_ofLowerSets hS)
      fun s hs ↦ ⟨(fun a ↦ {b | (≤[A]).le a b}ᶜ) '' sᶜ, image_subset_iff.2 fun a _ ↦ h a, ?_⟩⟩
  · rw [h]
    exact fun b c hcb hb hac ↦ hb ((≤[A]).le_trans a c b hac hcb)
  · ext b
    simp only [sInter_image, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    exact ⟨fun hb ↦ by_contra fun hbs ↦ hb b hbs ((ofLowerSets_le_iff A b b).2 fun _ _ h ↦ h),
      fun hb a ha hab ↦ ha (hs hab hb)⟩

/-- The unions of members of a family are the intersections of members just in case the family
contains every principal lower set of the preorder it induces and the complement of every
principal upper set. -/
theorem image_sUnion_powerset_eq_image_sInter_powerset_iff :
    sUnion '' 𝒫 A = sInter '' 𝒫 A ↔
      (∀ a, {b | b ≤[A] a} ∈ A) ∧ ∀ a, {b | a ≤[A] b}ᶜ ∈ A := by
  refine ⟨fun h ↦ ⟨fun a ↦ setOf_ofLowerSets_le_mem_of_mem_image_sUnion ?_,
      fun a ↦ compl_setOf_ofLowerSets_le_mem_of_mem_image_sInter ?_⟩,
    fun h ↦ (image_sUnion_powerset_eq_lowerSets_iff.2 h.1).trans
      (image_sInter_powerset_eq_lowerSets_iff.2 h.2).symm⟩
  · rw [h]
    refine ⟨{s ∈ A | a ∈ s}, sep_subset _ _, ?_⟩
    ext b
    simp only [mem_sInter, mem_ofPred_eq, ofLowerSets_le_iff, and_imp]
  · rw [← h]
    refine ⟨{s ∈ A | a ∉ s}, sep_subset _ _, ?_⟩
    ext b
    simp only [mem_sUnion, mem_ofPred_eq, mem_compl_iff, ofLowerSets_le_iff]
    push Not
    exact ⟨fun ⟨s, ⟨hs, has⟩, hb⟩ ↦ ⟨s, hs, hb, has⟩, fun ⟨s, hs, hb, has⟩ ↦ ⟨s, ⟨hs, has⟩, hb⟩⟩

end Preorder
