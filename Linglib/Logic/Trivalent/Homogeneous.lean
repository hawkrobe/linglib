module

public import Linglib.Logic.Trivalent.Supervaluation
public import Mathlib.Order.SetNotation

/-!
# Homogeneous families of propositions

A family of propositions is homogeneous at a world when its members are all true there or all
false there. This is the condition under which the supervaluation of truth over the family is
defined. A homogeneous predication, in Križ's sense, is such a supervaluation: true when the
predicate holds at every specification point, false when it holds at none, and undefined in
between. Presuppositional exhaustification presupposes homogeneity of its includable
alternatives.

## Main definitions

* `Homogeneity.Homogeneous`: the members of a family of propositions agree at a world.

## Main results

* `Homogeneity.homogeneous_iff`: agreement is definedness of the supervaluation over the family.
* `Homogeneity.Homogeneous.mem_iff`: where a family is homogeneous, a proposition between its
  intersection and its union is true exactly where every member is.

## References

* [kriz-2016]
* [kriz-2015]
* [delpinal-bassi-sauerland-2024]
-/

@[expose] public section

namespace Homogeneity

variable {W : Type*}

/-- The propositions of `S` are homogeneous at `w` when they are all true there or all false
there. -/
def Homogeneous (S : Set (Set W)) (w : W) : Prop :=
  (∀ α ∈ S, w ∈ α) ∨ ∀ α ∈ S, w ∉ α

section Homogeneous

variable {S : Set (Set W)} {φ : Set W} {w : W}

@[simp] theorem homogeneous_empty : Homogeneous (∅ : Set (Set W)) w :=
  .inl fun _ h ↦ h.elim

@[simp] theorem homogeneous_pair {p q : Set W} : Homogeneous {p, q} w ↔ (w ∈ p ↔ w ∈ q) := by
  grind [Homogeneous]

/-- Homogeneity at `w` is definedness at `w` of the supervaluation of truth over the family. -/
theorem homogeneous_iff :
    Homogeneous S w ↔ Trivalent.supervaluationOn S (w ∈ ·) ≠ .undefined := by
  rw [Trivalent.supervaluationOn_ne_undefined_iff]
  grind [Homogeneous]

/-- On a finite family, homogeneity at `w` is definedness at `w` of the supervaluation of truth
over the family. -/
theorem homogeneous_coe_iff (s : Finset (Set W)) [DecidablePred fun α : Set W ↦ w ∈ α] :
    Homogeneous (s : Set (Set W)) w ↔ Trivalent.supervaluation s (w ∈ ·) ≠ .undefined := by
  rw [Ne, Trivalent.supervaluation_eq_undefined_iff]
  grind [Homogeneous]

theorem Homogeneous.mem_iff (h : Homogeneous S w) (hl : ⋂₀ S ⊆ φ) (hu : φ ⊆ ⋃₀ S) :
    w ∈ φ ↔ ∀ α ∈ S, w ∈ α := by
  grind [Homogeneous]

theorem Homogeneous.notMem_iff (h : Homogeneous S w) (hl : ⋂₀ S ⊆ φ) (hu : φ ⊆ ⋃₀ S) :
    w ∉ φ ↔ ∀ α ∈ S, w ∉ α := by
  grind [Homogeneous]

end Homogeneous

end Homogeneity
