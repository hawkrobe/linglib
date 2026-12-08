module

public import Linglib.Logic.Nonmonotonic.Selection.Rational
public import Linglib.Semantics.Conditionals.Basic

/-!
# The consequence relation of the closest worlds

At a world a conditional relates each antecedent to its consequents, and this relation is a
nonmonotonic consequence relation. The conditional of the closest worlds is the relation of the
minimal worlds, which satisfies the rules of system P when the preorder is well-founded, and
rational monotonicity when it is also total. On a preorder that is not total, such as an
ordering source can induce, rational monotonicity can fail.

## Main results

* `Conditional.isPreferential_closestImp`, `Conditional.isRational_closestImp`: the conditional
  of the closest worlds on a well-founded preorder.
* `Conditional.exists_not_isRational_closestImp`: rational monotonicity fails on some preorder
  that is not total.

## References

* [kraus-lehmann-magidor-1990]
* [lehmann-magidor-1992]
-/

@[expose] public section

namespace Conditional

open scoped Filter

variable {W : Type*} {w : W} {ord : W → Preorder W}

/-- On a well-founded preorder the conditional of the closest worlds is preferential. -/
theorem isPreferential_closestImp (hwf : WellFounded (ord w).lt) :
    Nonmonotonic.IsPreferential fun p q ↦ w ∈ closestImp ord p q :=
  Nonmonotonic.isPreferential_minimals hwf

/-- On a well-founded total preorder the conditional of the closest worlds is rational. -/
theorem isRational_closestImp (hwf : WellFounded (ord w).lt) [Std.Total (ord w).le] :
    Nonmonotonic.IsRational fun p q ↦ w ∈ closestImp ord p q :=
  Nonmonotonic.isRational_minimals hwf

theorem exists_not_isRational_closestImp :
    ∃ ord : Fin 3 → Preorder (Fin 3),
      ¬ Nonmonotonic.IsRational fun p q ↦ (0 : Fin 3) ∈ closestImp ord p q := by
  obtain ⟨p, hp⟩ := Nonmonotonic.exists_not_isRational_atBotOn
  refine ⟨fun _ ↦ p, ?_⟩
  let := p
  simp only [Filter.atBotOn_eq_principal_of_wellFoundedLT, Filter.mem_principal,
    minimalFor_id] at hp
  exact hp

end Conditional
