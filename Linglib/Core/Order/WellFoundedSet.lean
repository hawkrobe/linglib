/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.WellFoundedSet

/-!
# Minimal elements of well-founded sets

`Set.WellFoundedOn.exists_forall_not`: a nonempty subset of a set on which `r` is well-founded has
an element with no `r`-predecessor in the subset. `Set.IsWF.exists_forall_not_lt` is the case of
the image of a set under `f`, which needs no order on the codomain beyond `<`, where mathlib's
`Set.IsPWO.exists_minimalFor` assumes a preorder.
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
