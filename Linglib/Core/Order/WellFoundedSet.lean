/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.Minimals
public import Mathlib.Order.WellFoundedSet

/-!
# Minimal elements of well-founded sets

`Set.WellFoundedOn.exists_forall_not`: a nonempty subset of a set on which `r` is well-founded has
an element with no `r`-predecessor in the subset. `Set.IsWF.exists_forall_not_lt` is the case of
the image of a set under `f`, which needs no order on the codomain beyond `<`, where mathlib's
`Set.IsPWO.exists_minimalFor` assumes a preorder.

`Preorder.wellFoundedOn_lt_iff`: the strict order of a preorder is well founded on a set exactly
when every nonempty subset of the set has a minimal element.
-/

public section

namespace Set

variable {ι β : Type*} {r : ι → ι → Prop} {s t : Set ι}

theorem WellFoundedOn.exists_forall_not (h : t.WellFoundedOn r) (hst : s ⊆ t) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, ¬ r j i := by
  obtain ⟨i, hi, hmin⟩ := (wellFoundedOn_iff.1 (h.subset hst)).has_min s hs
  exact ⟨i, hi, fun j hj hr ↦ hmin j hj ⟨hr, hj, hi⟩⟩

variable [LT β] {f : ι → β}

theorem IsWF.exists_forall_not_lt (h : (f '' s).IsWF) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, ¬ f j < f i :=
  (wellFoundedOn_image.1 h).exists_forall_not subset_rfl hs

end Set

namespace Preorder

variable {α : Type*} {p : Preorder α} {s t : Set α} {a : α}

/-- Where the strict order is well founded on `s`, every element of a subset of `s` lies above a
minimal element of the subset. -/
theorem exists_le_mem_minimals_of_wellFoundedOn (hs : s.WellFoundedOn p.lt) (hts : t ⊆ s)
    (ha : a ∈ t) : ∃ b ∈ p.minimals t, p.le b a := by
  let := p
  obtain ⟨b, ⟨hbt, hba⟩, hb⟩ := (hs.subset (Set.inter_subset_left.trans hts)).exists_minimal
    (s := t ∩ {x | x ≤ a}) ⟨a, ha, le_rfl⟩
  exact ⟨b, ⟨hbt, fun c hc hcb ↦ hb ⟨hc, hcb.trans hba⟩ hcb⟩, hba⟩

/-- The strict order is well founded on `s` exactly when every nonempty subset of `s` has a
minimal element. -/
theorem wellFoundedOn_lt_iff :
    s.WellFoundedOn p.lt ↔ ∀ t ⊆ s, t.Nonempty → (p.minimals t).Nonempty := by
  refine ⟨fun hs t hts ⟨a, ha⟩ ↦ (exists_le_mem_minimals_of_wellFoundedOn hs hts ha).imp
    fun _ h ↦ h.1, fun h ↦ Set.wellFoundedOn_iff.2 (WellFounded.wellFounded_iff_has_min.2
      fun t ht ↦ ?_)⟩
  rcases (t ∩ s).eq_empty_or_nonempty with he | hne
  · obtain ⟨m, hm⟩ := ht
    exact ⟨m, hm, fun x hx h ↦ Set.notMem_empty m (he ▸ ⟨hm, h.2.2⟩)⟩
  · obtain ⟨m, hm⟩ := h _ Set.inter_subset_right hne
    exact ⟨m, hm.1.1, fun x hx hxm ↦ ((p.lt_iff_le_not_ge _ _).1 hxm.1).2
      (hm.2 ⟨hx, hxm.2.1⟩ ((p.lt_iff_le_not_ge _ _).1 hxm.1).1)⟩

end Preorder
