module

public import Linglib.Logic.Nonmonotonic.Rational
public import Linglib.Core.Order.Filter.AtBotOn
public import Linglib.Core.Order.Minimals
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Sum.Order

/-!
# The consequence relation of an ordering of worlds

A ranking of worlds by normality defines a consequence relation: `ψ` follows from `φ` when `ψ`
holds toward the bottom of the ranking on the `φ`-worlds, that is, when it is in the filter
`Filter.atBotOn`. This needs no Limit Assumption: following Burgess the relation is preferential
over every ranking, and it is rational over every total one.

## Main results

* `Nonmonotonic.isPreferential_atBotOn`: every ranking defines a preferential relation.
* `Nonmonotonic.isRational_atBotOn`: every total ranking defines a rational relation.
* `Nonmonotonic.exists_not_isRational_atBotOn`: a ranking that is not total can define a relation
  that is not rational.

## Implementation notes

The consequence relation is that of a ranking `f : W → β` into a preordered type, so that
ordering sources, ranking functions and epistemic states each determine their own order on the
same worlds; a preorder on the worlds is the ranking `id` under that order.

## References

* [burgess-1981]
* [kraus-lehmann-magidor-1990]
-/

@[expose] public section

namespace Nonmonotonic

open Filter

variable {W : Type*} {r : Set W → Set W → Prop} {φ ψ χ : Set W}

/-! ### The consequence relation of a ranking -/

/-- The consequence relation of a ranking, under which `ψ` follows from `φ` when it holds toward
the bottom of the ranking on the `φ`-worlds, is preferential, with no Limit Assumption
([burgess-1981]). -/
theorem isPreferential_atBotOn {β : Type*} [Preorder β] (f : W → β) :
    IsPreferential fun φ ψ ↦ ψ ∈ atBotOn f φ where
  refl _ := self_mem_atBotOn
  rightWeakening := mem_of_superset
  and := inter_mem
  or h h' := atBotOn_union_le (mem_sup.2 ⟨h, h'⟩)
  cautiousMonotonicity h h' := (atBotOn_inter_of_mem h).le h'

/-- The consequence relation of a total ranking is rational. -/
theorem isRational_atBotOn {β : Type*} [Preorder β] [Std.Total (α := β) (· ≤ ·)] (f : W → β) :
    IsRational fun φ ψ ↦ ψ ∈ atBotOn f φ where
  toIsPreferential := isPreferential_atBotOn f
  rationalMonotonicity h h' := (atBotOn_inter_of_frequently h').le (mem_inf_of_left h)

/-- Totality cannot be dropped. Let `0` be more normal than `2` and `1` comparable to
neither. Then normally `0` or `1` holds and it is not normal that `0` holds, yet given `1` or
`2` it is not normal that `0` or `1` holds, since `2` is then minimal. -/
theorem exists_not_isRational_atBotOn :
    ∃ p : Preorder (Fin 3), ¬ IsRational fun φ ψ ↦ ψ ∈ atBotOn[p] φ := by
  let p : Preorder (Fin 3) :=
    Preorder.ofLE (fun w v ↦ w = v ∨ w = 0 ∧ v = 2) (fun _ ↦ Or.inl rfl) (by decide)
  have hle : ∀ w v, p.le w v ↔ w = v ∨ w = 0 ∧ v = 2 := fun _ _ ↦ Iff.rfl
  refine ⟨p, fun h ↦ ?_⟩
  let := p
  simp only [atBotOn_eq_principal_of_wellFoundedLT, mem_principal, minimalFor_id] at h
  have h₁ : p.minimals Set.univ ⊆ {0, 1} := fun w hw ↦ by
    have := hw.2 (Set.mem_univ 0)
    simp only [hle] at this
    clear hw
    revert w; decide
  have h1 : (1 : Fin 3) ∈ p.minimals Set.univ :=
    ⟨trivial, fun v _ hv ↦ by revert hv; simp only [hle]; revert v; decide⟩
  have h2 : (2 : Fin 3) ∈ p.minimals (Set.univ ∩ {1, 2}) :=
    ⟨⟨trivial, by simp⟩, fun v hv hv2 ↦ by
      rcases hv.2 with rfl | rfl
      · revert hv2; simp only [hle]; decide
      · exact Or.inl rfl⟩
  have h₃ := h.rationalMonotonicity h₁ (fun h' ↦ absurd (h' h1) (by simp)) h2
  simp at h₃

end Nonmonotonic
