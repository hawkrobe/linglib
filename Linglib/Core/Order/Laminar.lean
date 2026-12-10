module

public import Linglib.Core.Order.ForestOrder
public import Mathlib.Order.Antichain
public import Mathlib.Order.Disjoint

/-!
# Laminar sets

A set of elements of an order with a bottom is *laminar* when any two of its members are
comparable or disjoint, as a family of sets is when any two are nested or share no element.
Chains and pairwise disjoint sets are the two extreme cases, and the antichains of a laminar set
are its pairwise disjoint subsets.

Laminar sets are the set-theoretic form of forests. An order is a forest exactly when its
principal up-sets `Set.Ici a` form a laminar set, and the members of a laminar set other than the
bottom are a forest under the reverse order.

## Main definitions

* `IsLaminar`: any two members of the set are comparable or disjoint.

## Main results

* `isLaminar_insert`, `isLaminar_range`: laminarity of a set with one more member, and of the
  range of a family.
* `IsLaminar.pairwiseDisjoint`: an antichain in a laminar set is pairwise disjoint.
* `Antitone.isLaminar_range`: an antitone family that sends incomparable indices to disjoint
  elements has a laminar range.
* `isForestOrder_iff_isLaminar_range_Ici`: an order is a forest exactly when its principal
  up-sets are laminar.
* `IsLaminar.isForestOrder`: the members of a laminar set other than the bottom form a forest
  under the reverse order.
-/

@[expose] public section

open Set

variable {α ι : Type*} [PartialOrder α] [OrderBot α] {S T : Set α} {a b m : α}

/-- A set of elements of an order with a bottom is laminar when any two of its members are
comparable or disjoint. -/
def IsLaminar (S : Set α) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ≤ b ∨ b ≤ a ∨ Disjoint a b

@[simp] theorem isLaminar_empty : IsLaminar (∅ : Set α) := fun _ ha ↦ ha.elim

@[simp] theorem isLaminar_singleton : IsLaminar ({a} : Set α) := by
  rintro _ rfl _ rfl
  exact .inl le_rfl

theorem isLaminar_insert :
    IsLaminar (insert a S) ↔ IsLaminar S ∧ ∀ b ∈ S, a ≤ b ∨ b ≤ a ∨ Disjoint a b := by
  refine ⟨fun h ↦ ⟨fun _ hb _ hc ↦ h (.inr hb) (.inr hc), fun b hb ↦ h (.inl rfl) (.inr hb)⟩, ?_⟩
  rintro ⟨hS, ha⟩ _ (rfl | hb) _ (rfl | hc)
  · exact .inl le_rfl
  · exact ha _ hc
  · exact (ha _ hb).elim (.inr ∘ .inl) (.imp id fun h ↦ .inr h.symm)
  · exact hS hb hc

theorem isLaminar_range {f : ι → α} :
    IsLaminar (range f) ↔ ∀ i j, f i ≤ f j ∨ f j ≤ f i ∨ Disjoint (f i) (f j) :=
  ⟨fun h i j ↦ h (mem_range_self i) (mem_range_self j), by
    rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact h i j⟩

/-- A chain is laminar. -/
theorem IsChain.isLaminar (hS : IsChain (· ≤ ·) S) : IsLaminar S :=
  fun _ ha _ hb ↦ or_assoc.1 (.inl (hS.total ha hb))

/-- A pairwise disjoint set is laminar. -/
theorem Set.PairwiseDisjoint.isLaminar (hS : S.PairwiseDisjoint id) : IsLaminar S :=
  fun a ha b hb ↦ (eq_or_ne a b).elim (fun h ↦ .inl h.le) fun h ↦ .inr (.inr (hS ha hb h))

/-- An antitone family that sends incomparable indices to disjoint elements has a laminar
range. -/
theorem Antitone.isLaminar_range [Preorder ι] {f : ι → α} (hf : Antitone f)
    (hd : ∀ ⦃i j⦄, IncompRel (· ≤ ·) i j → Disjoint (f i) (f j)) : IsLaminar (range f) :=
  _root_.isLaminar_range.2 fun i j ↦ by
    by_cases hij : i ≤ j
    · exact .inr (.inl (hf hij))
    by_cases hji : j ≤ i
    · exact .inl (hf hji)
    · exact .inr (.inr (hd ⟨hij, hji⟩))

namespace IsLaminar

theorem mono (hT : IsLaminar T) (h : S ⊆ T) : IsLaminar S :=
  fun _ ha _ hb ↦ hT (h ha) (h hb)

/-- An antichain in a laminar set is pairwise disjoint. -/
protected theorem pairwiseDisjoint (hS : IsLaminar S) (hA : IsAntichain (· ≤ ·) S) :
    S.PairwiseDisjoint id := fun _ ha _ hb hab ↦
  ((hS ha hb).resolve_left (hA ha hb hab)).resolve_left (hA hb ha hab.symm)

/-- Two members of a laminar set above a common element other than the bottom are comparable. -/
theorem le_total_of_le (hS : IsLaminar S) (ha : a ∈ S) (hb : b ∈ S) (hm : m ≠ ⊥)
    (hma : m ≤ a) (hmb : m ≤ b) : a ≤ b ∨ b ≤ a :=
  (or_assoc.2 (hS ha hb)).resolve_right fun h ↦ hm (le_bot_iff.1 (h hma hmb))

/-- The members of a laminar set other than the bottom form a forest under the reverse order. -/
theorem isForestOrder (hS : IsLaminar S) : IsForestOrder {a // a ∈ S ∧ a ≠ ⊥}ᵒᵈ :=
  isForestOrder_orderDual_iff.2 fun a b c ha hb ↦ hS.le_total_of_le a.2.1 b.2.1 c.2.2 ha hb

end IsLaminar

/-- An order is a forest exactly when its principal up-sets are laminar. -/
theorem isForestOrder_iff_isLaminar_range_Ici {M : Type*} [Preorder M] :
    IsForestOrder M ↔ IsLaminar (range (Ici : M → Set M)) :=
  ⟨fun _ ↦ Antitone.isLaminar_range (fun _ _ ↦ Ici_subset_Ici.2)
      fun _ _ ↦ IsForestOrder.disjoint_Ici_iff.2,
    fun h ↦ ⟨fun a b c ha hb ↦ ((h.le_total_of_le (mem_range_self a) (mem_range_self b)
      (singleton_ne_empty c) (singleton_subset_iff.2 ha) (singleton_subset_iff.2 hb)).imp
        Ici_subset_Ici.1 Ici_subset_Ici.1).symm⟩⟩
