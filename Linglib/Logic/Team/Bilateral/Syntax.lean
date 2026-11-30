module

public import Mathlib.Order.Basic

/-!
# Syntax of bilateral state-based modal logic

Bilateral state-based modal logic (BSML) extends classical modal logic with the non-emptiness atom
`NE`. Its formulas are built from proposition letters, `⊥` and `NE` by negation, conjunction,
disjunction and the possibility modality `◇`. Classical modal logic is the fragment without `NE`.

## Main definitions

* `Bilateral.Formula`: the formulas.
* `Bilateral.Formula.nec`: the necessity modality `□`, defined as `¬◇¬`.
* `Bilateral.Formula.IsClassical`: the formulas without `NE`.

## References

* [aloni-2022]
* [aloni-anttila-yang-2024]
-/

@[expose] public section

namespace Bilateral

/-- The formulas of bilateral state-based modal logic over the proposition letters `Atom`
([aloni-anttila-yang-2024] Definition 2.1). -/
inductive Formula (Atom : Type*) where
  | atom (p : Atom)
  | bot
  | ne
  | neg (φ : Formula Atom)
  | conj (φ ψ : Formula Atom)
  | disj (φ ψ : Formula Atom)
  | poss (φ : Formula Atom)
  deriving DecidableEq

namespace Formula

variable {Atom : Type*}

/-- The necessity modality `□φ` is `¬◇¬φ`. -/
def nec (φ : Formula Atom) : Formula Atom := neg (poss (neg φ))

/-- A formula is classical if `NE` does not occur in it. -/
def IsClassical : Formula Atom → Prop
  | atom _ | bot => True
  | ne => False
  | neg φ | poss φ => φ.IsClassical
  | conj φ ψ | disj φ ψ => φ.IsClassical ∧ ψ.IsClassical

end Formula

end Bilateral
