module

public import Linglib.Logic.Nonmonotonic.Preferential
public import Mathlib.Order.Closure

/-!
# Entailment from conditional assertions

A set of conditional assertions is a relation between propositions. It *preferentially entails*
an assertion when the assertion belongs to every preferential relation that contains the set, so
the assertions entailed form the least preferential relation containing it, its preferential
closure. Ranked models entail no more: an assertion satisfied by every ranked model of the set is
satisfied by every preferential model of it.

## Main definitions

* `Nonmonotonic.preferentialClosure`: the closure operator sending a set of conditional
  assertions to the least preferential relation containing it.

## Main results

* `Nonmonotonic.isPreferential_preferentialClosure`: the preferential closure is preferential.
* `Nonmonotonic.IsPreferential.preferentialClosure_le`: it lies in every preferential relation
  containing the set.

## TODO

* Satisfaction of a set of conditional assertions by a model, and preferential entailment as
  satisfaction in every preferential model of the set.
* Entailment over ranked models agrees with preferential entailment.
* The rational closure of a set of conditional assertions.

## References

* [kraus-lehmann-magidor-1990]
* [lehmann-magidor-1992]
-/

@[expose] public section

namespace Nonmonotonic

variable {W : Type*} {K r : Set W → Set W → Prop} {φ ψ : Set W}

/-- The preferential closure of a set of conditional assertions: the assertions that belong to
every preferential relation containing the set. -/
def preferentialClosure : ClosureOperator (Set W → Set W → Prop) :=
  .ofPred (fun K φ ψ ↦ ∀ r, IsPreferential r → K ≤ r → r φ ψ) IsPreferential
    (fun _ _ _ h _ _ hK ↦ hK _ _ h)
    (fun _ ↦
      { refl := fun φ _ hr _ ↦ hr.refl φ
        rightWeakening := fun h hψχ r hr hK ↦ hr.rightWeakening (h r hr hK) hψχ
        and := fun h h' r hr hK ↦ hr.and (h r hr hK) (h' r hr hK)
        or := fun h h' r hr hK ↦ hr.or (h r hr hK) (h' r hr hK)
        cautiousMonotonicity := fun h h' r hr hK ↦
          hr.cautiousMonotonicity (h r hr hK) (h' r hr hK) })
    (fun _ r hK hr _ _ h ↦ h r hr hK)

theorem preferentialClosure_iff :
    preferentialClosure K φ ψ ↔ ∀ r, IsPreferential r → K ≤ r → r φ ψ := Iff.rfl

/-- The preferential closure of a set of conditional assertions is preferential. -/
theorem isPreferential_preferentialClosure (K : Set W → Set W → Prop) :
    IsPreferential (preferentialClosure K) :=
  preferentialClosure.isClosed_closure K

/-- The preferential closure of a set lies in every preferential relation containing the set. -/
theorem IsPreferential.preferentialClosure_le (hr : IsPreferential r) (h : K ≤ r) :
    preferentialClosure K ≤ r :=
  preferentialClosure.closure_min h hr

end Nonmonotonic
