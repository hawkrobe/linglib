module

public import Mathlib.Order.Basic

/-!
# Syntax of quantified bilateral state-based modal logic (QBSML)

QBSML is the first-order extension of bilateral state-based modal logic. Its formulas are built
from monadic predicates applied to a variable or an individual constant and from the non-emptiness
atom `NE` by negation, conjunction, disjunction, the possibility modality and the two quantifiers.

## Main definitions

* `Bilateral.FirstOrder.Formula`: the formulas.
* `Bilateral.FirstOrder.Formula.nec`: the derived necessity modality `¬◇¬`.
* `Bilateral.FirstOrder.Formula.NEFree`: the formulas without `NE`.
* `Bilateral.FirstOrder.Formula.mapAtoms`: substitution of formulas for atoms.

## References

* [aloni-vanormondt-2023] Aloni and van Ormondt, Modified Numerals and Split Disjunction: The
  First-Order Case
* [yan-2023] Yan, Monotonicity in Intensional Contexts: Weakening and Pragmatic Effects under
  Modals and Attitudes
-/

@[expose] public section

namespace Bilateral.FirstOrder

variable {Var Const Pred : Type*}

/-- The formulas of QBSML ([aloni-vanormondt-2023] Definition 4.1) over variables `Var`,
individual constants `Const` and monadic predicates `Pred`. The terms `t := c | x` appear as
the two atom constructors, and `□` is the abbreviation `Formula.nec`. -/
inductive Formula (Var : Type*) (Const : Type*) (Pred : Type*) where
  /-- A predicate applied to a variable. -/
  | pred : Pred → Var → Formula Var Const Pred
  /-- A predicate applied to an individual constant. -/
  | predc : Pred → Const → Formula Var Const Pred
  /-- The non-emptiness atom. -/
  | ne : Formula Var Const Pred
  /-- Negation, which swaps support and anti-support. -/
  | neg : Formula Var Const Pred → Formula Var Const Pred
  /-- Conjunction. -/
  | conj : Formula Var Const Pred → Formula Var Const Pred → Formula Var Const Pred
  /-- Split disjunction. -/
  | disj : Formula Var Const Pred → Formula Var Const Pred → Formula Var Const Pred
  /-- The possibility modality. -/
  | poss : Formula Var Const Pred → Formula Var Const Pred
  /-- The existential quantifier. -/
  | exi : Var → Formula Var Const Pred → Formula Var Const Pred
  /-- The universal quantifier. -/
  | univ : Var → Formula Var Const Pred → Formula Var Const Pred
  deriving Repr

/-- Necessity `□φ` abbreviates `¬◇¬φ`. -/
def Formula.nec (φ : Formula Var Const Pred) : Formula Var Const Pred :=
  .neg (.poss (.neg φ))

/-- The `NE`-free fragment, on which QBSML is classical first-order modal logic
([aloni-vanormondt-2023] Proposition 4.1). -/
inductive Formula.NEFree : Formula Var Const Pred → Prop
  | pred (P : Pred) (x : Var) : NEFree (.pred P x)
  | predc (P : Pred) (c : Const) : NEFree (.predc P c)
  | neg {φ : Formula Var Const Pred} : NEFree φ → NEFree (.neg φ)
  | conj {φ ψ : Formula Var Const Pred} : NEFree φ → NEFree ψ → NEFree (.conj φ ψ)
  | disj {φ ψ : Formula Var Const Pred} : NEFree φ → NEFree ψ → NEFree (.disj φ ψ)
  | poss {φ : Formula Var Const Pred} : NEFree φ → NEFree (.poss φ)
  | exi (x : Var) {φ : Formula Var Const Pred} : NEFree φ → NEFree (.exi x φ)
  | univ (x : Var) {φ : Formula Var Const Pred} : NEFree φ → NEFree (.univ x φ)

/-! ### Atom substitution -/

/-- Substitute a formula for each atom, commuting with the connectives and quantifiers and fixing
`NE`; [yan-2023]'s reinterpretation function is an instance. -/
def Formula.mapAtoms (fp : Pred → Var → Formula Var Const Pred)
    (fc : Pred → Const → Formula Var Const Pred) :
    Formula Var Const Pred → Formula Var Const Pred
  | .pred P x => fp P x
  | .predc P c => fc P c
  | .ne => .ne
  | .neg φ => .neg (φ.mapAtoms fp fc)
  | .conj φ ψ => .conj (φ.mapAtoms fp fc) (ψ.mapAtoms fp fc)
  | .disj φ ψ => .disj (φ.mapAtoms fp fc) (ψ.mapAtoms fp fc)
  | .poss φ => .poss (φ.mapAtoms fp fc)
  | .exi x φ => .exi x (φ.mapAtoms fp fc)
  | .univ x φ => .univ x (φ.mapAtoms fp fc)

theorem Formula.NEFree.mapAtoms {fp : Pred → Var → Formula Var Const Pred}
    {fc : Pred → Const → Formula Var Const Pred} (hfp : ∀ P x, (fp P x).NEFree)
    (hfc : ∀ P c, (fc P c).NEFree) {φ : Formula Var Const Pred} (h : φ.NEFree) :
    (φ.mapAtoms fp fc).NEFree := by
  induction h with
  | pred P x => exact hfp P x
  | predc P c => exact hfc P c
  | neg _ ih => exact .neg ih
  | conj _ _ ih₁ ih₂ => exact .conj ih₁ ih₂
  | disj _ _ ih₁ ih₂ => exact .disj ih₁ ih₂
  | poss _ ih => exact .poss ih
  | exi x _ ih => exact .exi x ih
  | univ x _ ih => exact .univ x ih

end Bilateral.FirstOrder
