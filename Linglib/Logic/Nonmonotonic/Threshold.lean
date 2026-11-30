module

public import Mathlib.Order.BooleanAlgebra.Set

/-!
# Rules of threshold consequence

A probability function `p` and a threshold `t` define a consequence relation: `x` follows from
`a` when the probability of `x` conditional on `a` is at least `t`. Such relations satisfy
reflexivity, right weakening and left equivalence, and for every threshold strictly between
zero and one some probability function violates And, Or, cautious monotonicity and cut.

Hawthorne's family O holds the closure conditions tailored to them. It keeps reflexivity, right
weakening and left equivalence, takes very cautious monotony, from `a |~ x ∧ y` to
`a ∧ x |~ y`, and weakens Or and And: a consequence of `a ∧ b` and of `a ∧ ¬b` is a consequence
of `a`, and from `a |~ x` and `a ∧ ¬y |~ y` follows `a |~ x ∧ y`. In the presence of the other
rules the weak Or is Or restricted to incompatible premises.

## Main definitions

* `Nonmonotonic.IsSystemO`: the closure conditions of the family O.

## Main results

* `Nonmonotonic.IsSystemO.xor`: a common consequence of two incompatible premises follows from
  their disjunction.

## Implementation notes

Propositions are sets of worlds, so left equivalence holds by extensionality and is not a
field.

## TODO

* The preface and lottery conditions, which depend on the threshold.
* The converse of `Nonmonotonic.IsSystemO.xor`: with the other rules, Or on incompatible
  premises gives the weak Or.

## References

* [hawthorne-makinson-2007]
-/

@[expose] public section

namespace Nonmonotonic

variable {W : Type*} {r : Set W → Set W → Prop} {φ ψ χ : Set W}

/-- A consequence relation between propositions satisfies the family O when it has the closure
conditions that hold of every probability function at every threshold. -/
structure IsSystemO (r : Set W → Set W → Prop) : Prop where
  /-- Every proposition is a consequence of itself (reflexivity). -/
  refl : ∀ φ, r φ φ
  /-- A consequence may be weakened (right weakening). -/
  rightWeakening : ∀ {φ ψ χ}, r φ ψ → ψ ⊆ χ → r φ χ
  /-- A premise may be strengthened by a conjunct of a consequence, leaving the other conjunct
  (very cautious monotony). -/
  veryCautiousMonotonicity : ∀ {φ ψ χ}, r φ (ψ ∩ χ) → r (φ ∩ ψ) χ
  /-- A consequence of a premise with a proposition and with its negation is a consequence of
  the premise (weak Or). -/
  weakOr : ∀ {φ ψ χ}, r (φ ∩ ψ) χ → r (φ ∩ ψᶜ) χ → r φ χ
  /-- A consequence conjoins with a proposition that follows from the premise and its own
  negation (weak And). -/
  weakAnd : ∀ {φ ψ χ}, r φ ψ → r (φ ∩ χᶜ) χ → r φ (ψ ∩ χ)

/-- Under the family O a common consequence of two incompatible premises follows from their
disjunction. -/
theorem IsSystemO.xor (h : IsSystemO r) (hd : Disjoint φ ψ) (hφ : r φ χ) (hψ : r ψ χ) :
    r (φ ∪ ψ) χ := by
  have e : (φ ∪ ψ) ∩ φᶜ = ψ := by
    rw [Set.union_inter_distrib_right, Set.inter_compl_self, Set.empty_union,
      Set.inter_eq_left.2 hd.subset_compl_left]
  refine h.weakOr (ψ := φ) ?_ ?_
  · rwa [Set.union_inter_cancel_left]
  · rwa [e]

end Nonmonotonic
