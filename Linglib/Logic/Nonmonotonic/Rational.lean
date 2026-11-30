module

public import Linglib.Logic.Nonmonotonic.Preferential

/-!
# Rational consequence relations

Lehmann and Magidor call a preferential consequence relation *rational* when it also satisfies
rational monotonicity: a premise may be strengthened by any proposition whose negation is not
among its consequences. A rational relation is disjunctively rational: a consequence of a
disjunction is a consequence of one of the disjuncts.

## Main definitions

* `Nonmonotonic.IsRational`: a preferential relation that satisfies rational monotonicity.

## Main results

* `Nonmonotonic.IsRational.disjunctiveRationality`: a rational relation is disjunctively
  rational.

## TODO

* Disjunctive rationality and negation rationality as conditions of their own, strictly between
  the preferential and the rational relations.

## References

* [lehmann-magidor-1992]
-/

@[expose] public section

namespace Nonmonotonic

variable {W : Type*} {r : Set W → Set W → Prop} {φ ψ χ : Set W}

/-- A preferential relation is *rational* when it also satisfies rational monotonicity. -/
structure IsRational (r : Set W → Set W → Prop) : Prop extends IsPreferential r where
  /-- A premise may be strengthened by any proposition whose negation is not among its
  consequences (rational monotonicity). -/
  rationalMonotonicity : ∀ {φ ψ χ}, r φ χ → ¬ r φ ψᶜ → r (φ ∩ ψ) χ

/-- Under a rational relation, a consequence of a disjunction is a consequence of one of the
disjuncts (disjunctive rationality). -/
theorem IsRational.disjunctiveRationality (h : IsRational r) (hχ : r (φ ∪ ψ) χ) :
    r φ χ ∨ r ψ χ := by
  by_cases hφ : r (φ ∪ ψ) φᶜ
  · by_cases hψ : r (φ ∪ ψ) ψᶜ
    · have hφ' : r (φ ∪ ψ) φ := h.rightWeakening (h.and (h.refl _) (h.and hφ hψ))
        fun _ hw ↦ (hw.1.elim hw.2.1 hw.2.2).elim
      exact .inl (Set.union_inter_cancel_left (s := φ) (t := ψ) ▸ h.cautiousMonotonicity hφ' hχ)
    · exact .inr (Set.union_inter_cancel_right (s := φ) (t := ψ) ▸ h.rationalMonotonicity hχ hψ)
  · exact .inl (Set.union_inter_cancel_left (s := φ) (t := ψ) ▸ h.rationalMonotonicity hχ hφ)

end Nonmonotonic
