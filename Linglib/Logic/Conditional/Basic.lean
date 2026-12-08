module

public import Linglib.Logic.Propositional.Basic

/-!
# Formulas of conditional logic

The language of conditional logic is built from sentence letters by negation, material
implication `⊃` and a conditional connective `>`, the corner. A formula expresses a set of worlds
once the corner is interpreted by a binary operation on sets of worlds: the conditional of a
selection function, a variably strict conditional, a strict conditional. Necessity, possibility
and the biconditional are defined from the corner.

## Main definitions

* `Conditional.Connective`: the binary connectives, material implication and the corner.
* `Conditional.Formula`: the formulas, propositional formulas over these connectives.
* `Conditional.interpretation`: the interpretation in sets of worlds given by an operation for
  the corner.
* `Conditional.Formula.eval`: the set of worlds a formula expresses.
* `Conditional.Formula.box`, `Conditional.Formula.dia`, `Conditional.Formula.bicond`: necessity
  `¬A > A`, possibility `¬(A > ¬A)` and the biconditional `(A > B) & (B > A)`.
* `Conditional.Formula.IsTautology`: truth under every valuation of the formulas that respects
  negation and material implication.

## References

* [stalnaker-1968]
* [lewis-1973b]
-/

@[expose] public section

namespace Conditional

/-- The binary connectives of conditional logic: material implication and the corner. -/
inductive Connective
  | imp
  | corner
  deriving DecidableEq

/-- The formulas of conditional logic over the sentence letters `α`. -/
abbrev Formula (α : Type*) : Type _ := Propositional.Formula Connective α

/-- The interpretation of the connectives in sets of worlds: complement, material implication,
and the operation `op` for the corner. -/
def interpretation {W : Type*} (op : Set W → Set W → Set W) :
    Propositional.Interpretation Connective (Set W) where
  neg := (·ᶜ)
  bin
    | .imp, p, q => {w | w ∈ p → w ∈ q}
    | .corner, p, q => op p q

namespace Formula

variable {α W : Type*} {op : Set W → Set W → Set W} {V : α → Set W} {w : W} {A B : Formula α}

/-- A sentence letter. -/
@[match_pattern] abbrev atom (a : α) : Formula α := Propositional.Formula.atom a

/-- The negation `¬A`. -/
@[match_pattern] abbrev neg (A : Formula α) : Formula α := Propositional.Formula.neg A

/-- Material implication `A ⊃ B`. -/
@[match_pattern] abbrev imp (A B : Formula α) : Formula α := .bin .imp A B

/-- The corner `A > B`. -/
@[match_pattern] abbrev corner (A B : Formula α) : Formula α := .bin .corner A B

/-- Disjunction, `A ∨ B = ¬A ⊃ B`. -/
def or (A B : Formula α) : Formula α := imp (neg A) B

/-- Conjunction, `A & B = ¬(A ⊃ ¬B)`. -/
def and (A B : Formula α) : Formula α := neg (imp A (neg B))

/-- Material equivalence. -/
def iff (A B : Formula α) : Formula α := and (imp A B) (imp B A)

/-- Necessity, `□A = ¬A > A`. -/
def box (A : Formula α) : Formula α := corner (neg A) A

/-- Possibility, `◇A = ¬(A > ¬A)`. -/
def dia (A : Formula α) : Formula α := neg (corner A (neg A))

/-- The biconditional, `(A > B) & (B > A)`. -/
def bicond (A B : Formula α) : Formula α := and (corner A B) (corner B A)

/-- The set of worlds a formula expresses when the corner is interpreted by `op`, given the sets
the sentence letters express. -/
def eval (op : Set W → Set W → Set W) (V : α → Set W) : Formula α → Set W
  | .atom a => V a
  | .neg A => (eval op V A)ᶜ
  | .bin .imp A B => {w | w ∈ eval op V A → w ∈ eval op V B}
  | .bin .corner A B => op (eval op V A) (eval op V B)

/-- The set a formula expresses is its value under the interpretation in sets of worlds. -/
theorem eval_eq_eval_interpretation (A : Formula α) :
    A.eval op V = Propositional.Formula.eval (interpretation op) V A := by
  induction A with
  | atom => rfl
  | neg A ih => exact congrArg (·ᶜ) ih
  | bin b A B ihA ihB => cases b <;> simp only [eval, ihA, ihB] <;> rfl

@[simp] theorem eval_atom {a : α} : (atom a).eval op V = V a := rfl

@[simp] theorem eval_neg : A.neg.eval op V = (A.eval op V)ᶜ := rfl

theorem mem_eval_neg : w ∈ A.neg.eval op V ↔ w ∉ A.eval op V := Iff.rfl

@[simp] theorem mem_eval_imp : w ∈ (A.imp B).eval op V ↔ (w ∈ A.eval op V → w ∈ B.eval op V) :=
  Iff.rfl

@[simp] theorem eval_corner : (A.corner B).eval op V = op (A.eval op V) (B.eval op V) := rfl

@[simp] theorem mem_eval_and : w ∈ (A.and B).eval op V ↔ w ∈ A.eval op V ∧ w ∈ B.eval op V := by
  simp [and]

@[simp] theorem eval_and : (A.and B).eval op V = A.eval op V ∩ B.eval op V :=
  Set.ext fun _ ↦ mem_eval_and

theorem mem_eval_iff : w ∈ (A.iff B).eval op V ↔ (w ∈ A.eval op V ↔ w ∈ B.eval op V) := by
  simp [iff, iff_def]

theorem eval_box : A.box.eval op V = op (A.eval op V)ᶜ (A.eval op V) := rfl

/-- Interchanging formulas that express the same set does not change the set a formula
expresses. -/
theorem eval_eq_of_interchange {C C' : Formula α}
    (h : Propositional.Formula.Interchange A B C C') (hAB : A.eval op V = B.eval op V) :
    C.eval op V = C'.eval op V := by
  simp only [eval_eq_eval_interpretation] at hAB ⊢
  exact h.eval_eq hAB

/-- A tautology is true under every valuation of the formulas that respects negation and material
implication, the conditional formulas valued freely. -/
def IsTautology (A : Formula α) : Prop :=
  ∀ val : Formula α → Prop, (∀ B, val B.neg ↔ ¬ val B) →
    (∀ B C, val (B.imp C) ↔ (val B → val C)) → val A

end Formula

end Conditional
