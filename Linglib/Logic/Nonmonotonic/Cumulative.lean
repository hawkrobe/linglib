module

public import Linglib.Logic.Nonmonotonic.Preferential

/-!
# Cumulative consequence relations

A consequence relation `φ |~ ψ` between propositions is *cumulative* when it satisfies
reflexivity, right weakening, cut and cautious monotonicity. This is the system C of Kraus,
Lehmann and Magidor, the weakest of their systems: a consequence may be added to the premise,
and a premise that is a consequence may be dropped, without changing what follows. And is
derivable in it, and Or is not, so a preferential relation is a cumulative one that satisfies Or.

## Main definitions

* `Nonmonotonic.IsCumulative`: the rules of system C.

## Main results

* `Nonmonotonic.IsCumulative.and`: two consequences of one premise conjoin.
* `Nonmonotonic.IsPreferential.isCumulative`: a preferential relation is cumulative.

## Implementation notes

Propositions are sets of worlds, so left logical equivalence holds by extensionality and is not
a field.

## TODO

* The loop rule and system CL, whose relations are those of the cumulative models with a
  transitive preference.
* Cumulative models, whose states are labelled with sets of worlds, and the representation
  theorem for cumulative relations.
* The systems with monotonicity, CM and M, and their models.

## References

* [kraus-lehmann-magidor-1990]
-/

@[expose] public section

namespace Nonmonotonic

variable {W : Type*} {r : Set W → Set W → Prop} {φ ψ χ : Set W}

/-- A consequence relation between propositions is *cumulative* when it satisfies the rules of
system C. -/
structure IsCumulative (r : Set W → Set W → Prop) : Prop where
  /-- Every proposition is a consequence of itself (reflexivity). -/
  refl : ∀ φ, r φ φ
  /-- A consequence may be weakened (right weakening). -/
  rightWeakening : ∀ {φ ψ χ}, r φ ψ → ψ ⊆ χ → r φ χ
  /-- A premise that is a consequence of the others may be dropped (cut). -/
  cut : ∀ {φ ψ χ}, r φ ψ → r (φ ∩ ψ) χ → r φ χ
  /-- A premise may be strengthened by one of its consequences (cautious monotonicity). -/
  cautiousMonotonicity : ∀ {φ ψ χ}, r φ ψ → r φ χ → r (φ ∩ ψ) χ

/-- Two consequences of one premise conjoin in a cumulative relation. -/
theorem IsCumulative.and (h : IsCumulative r) (hψ : r φ ψ) (hχ : r φ χ) : r φ (ψ ∩ χ) :=
  h.cut hψ <| h.cut (h.cautiousMonotonicity hψ hχ) <|
    h.rightWeakening (h.refl _) fun _ hx ↦ ⟨hx.1.2, hx.2⟩

/-- A preferential relation is cumulative. -/
theorem IsPreferential.isCumulative (h : IsPreferential r) : IsCumulative r :=
  ⟨h.refl, h.rightWeakening, h.cut, h.cautiousMonotonicity⟩

end Nonmonotonic
