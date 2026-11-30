module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Disjoint

/-!
# Rotstein and Winter (2004): Total Adjectives vs. Partial Adjectives

[rotstein-winter-2004] give an antonym pair such as *dry* and *wet* two scales that are
stretches of one line of degrees. The scale of the partial adjective runs from a lower bound
`pmin`, the least amount of the property that counts in the context, up to `pmax`, and the scale
of the total adjective from `tmax` up to `pmin`. The standard of the total adjective is fixed at
`pmin`, so that the adjective holds of the degrees from `tmax` to `pmin`. The standard `dP` of the
partial adjective is set by the context, at or above `pmin`, and the adjective holds of the
degrees of its scale from `dP` on.

The two denotations are always disjoint, which gives the entailments from *wet* to *not dry* and
from *dry* to *not wet*. The degrees of which neither adjective holds are those strictly between
`pmin` and `dP`. So the pair is complementary when the partial standard is at its default, the
lower bound of its scale, and leaves a gap when the context raises it.

## Implementation notes

Degrees are those of the partial adjective's ordering, in which the total adjective's scale lies
below the partial one's; the paper writes the total adjective's own ordering in the other
direction. The total scale is taken with its upper bound `pmin` included, as the paper's standard
for the total adjective lies in the closure of that scale.

## References

* [rotstein-winter-2004]
-/

@[expose] public section

namespace RotsteinWinter2004

open Set

variable {D : Type*} [LinearOrder D] {tmax pmin pmax dP : D}

/-- (24): the total adjective holds of the degrees from the bottom of its scale to its standard,
which is the lower bound of the partial adjective's scale. -/
def totalExt (tmax pmin : D) : Set D := Icc tmax pmin

/-- The partial adjective holds of the degrees of its scale at or above its standard. -/
def partialExt (pmin pmax dP : D) : Set D := Ioo pmin pmax ∩ Ici dP

-- the three cases for the partial adjective
theorem partialExt_of_lt (h : pmin < dP) : partialExt pmin pmax dP = Ico dP pmax := by
  ext x
  simp only [partialExt, mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
  exact ⟨fun ⟨⟨_, hx⟩, hd⟩ ↦ ⟨hd, hx⟩, fun ⟨hd, hx⟩ ↦ ⟨⟨h.trans_le hd, hx⟩, hd⟩⟩

theorem partialExt_self : partialExt pmin pmax pmin = Ioo pmin pmax :=
  inter_eq_left.2 fun _ hx ↦ hx.1.le

theorem partialExt_top : partialExt pmin pmax pmax = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦ hx.1.2.not_ge hx.2

-- a total adjective whose scale is a single degree holds of that degree alone
theorem totalExt_self : totalExt tmax tmax = {tmax} := Icc_self tmax

/-- (25): the total and the partial adjective never hold of one degree, so *wet* entails *not
dry* and *dry* entails *not wet*. -/
theorem disjoint_totalExt_partialExt : Disjoint (totalExt tmax pmin) (partialExt pmin pmax dP) :=
  disjoint_left.2 fun _ hT hP ↦ hT.2.not_gt hP.1.1

/-- The degrees of which neither adjective holds are those strictly between the lower bound of
the partial scale and the partial standard. -/
theorem sdiff_union_eq_Ioo (ht : tmax ≤ pmin) (hd : dP ≤ pmax) :
    Ico tmax pmax \ (totalExt tmax pmin ∪ partialExt pmin pmax dP) = Ioo pmin dP := by
  ext x
  simp only [totalExt, partialExt, mem_sdiff, mem_union, mem_Ico, mem_Icc, mem_inter_iff, mem_Ioo,
    mem_Ici, not_or, not_and, not_le]
  refine ⟨fun ⟨⟨hx, hxp⟩, h₁, h₂⟩ ↦ ⟨h₁ hx, ?_⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨⟨ht.trans h₁.le, h₂.trans_le hd⟩, fun _ ↦ h₁, fun _ ↦ h₂⟩⟩
  exact h₂ ⟨h₁ hx, hxp⟩

/-- With the partial standard at the lower bound of its scale, every degree of the two scales
falls under one of the two adjectives. -/
theorem sdiff_union_eq_empty (ht : tmax ≤ pmin) (hp : pmin ≤ pmax) :
    Ico tmax pmax \ (totalExt tmax pmin ∪ partialExt pmin pmax pmin) = ∅ := by
  rw [sdiff_union_eq_Ioo ht hp, Ioo_self]

end RotsteinWinter2004
