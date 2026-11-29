/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.Edge
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Tactic.DeriveFintype

/-!
# CCG categories

A category of combinatory categorial grammar is an atom, such as `S` or `NP`, or a slash category.
`X/Y` combines with a `Y` on its right to give an `X`, and `X\Y` with a `Y` on its left. Each
slash carries a modality, which limits the rules the slash may take part in: a modality is
associative or not and permutative or not, and the four modalities are the four choices. Every
category is in exactly one way an atom, its *target*, followed by a sequence of *arguments*,
each a slash with the category it seeks (`Cat.equivTargetArgs`). A transitive verb `(S\NP)/NP`
has target `S` and two arguments. Categories are stated over an arbitrary type of atoms, so that
a grammar chooses its own.

## Notation

* `X / Y`, `X \ Y`: slashes with the unrestricted modality `dot`, written unannotated as in
  Steedman's presentation.
* `X /⋄ Y`, `X \⋄ Y`, `X /× Y`, `X \× Y`, `X /⋆ Y`, `X \⋆ Y`: slashes with the annotated
  modality.

All are scoped to the `CCG` namespace. Because `/` overloads division, categories are written
fully parenthesized (`(S \ NP) / NP`).

## References

* [steedman-2000]
* [steedman-2019]
* [baldridge-2002]
* [baldridge-kruijff-2003]
* [kuhlmann-koller-satta-2015]
-/

@[expose] public section

namespace CCG

/-! ### Slash modalities -/

/-- The modality a slash carries, determining which rule classes it licenses. The order is
reverse inclusion of licenses, `s ≤ m` iff `s` licenses every rule class `m` does, so composition
gates on `s ≤ diamond` (harmonic) and `s ≤ cross` (crossing), while application is licensed by
every modality (`s ≤ ⊤`). -/
inductive Modality where
  /-- The unrestricted modality, written as an unannotated slash, combining by any rule. -/
  | dot
  /-- The order-preserving `⋄`, licensing application and harmonic composition. -/
  | diamond
  /-- The permuting `×`, licensing application and crossing composition. -/
  | cross
  /-- The modality `⋆`, licensing application only. -/
  | star
  deriving DecidableEq, Repr, Fintype

namespace Modality

instance : LE Modality where
  le a b := a = dot ∨ a = b ∨ b = star

instance : DecidableLE Modality := fun a b ↦
  inferInstanceAs (Decidable (a = dot ∨ a = b ∨ b = star))

instance : PartialOrder Modality where
  le_refl _ := Or.inr (Or.inl rfl)
  le_trans := by decide
  le_antisymm := by decide

instance : BoundedOrder Modality where
  top := star
  le_top _ := Or.inr (Or.inr rfl)
  bot := dot
  bot_le _ := Or.inl rfl

@[simp] theorem dot_le (m : Modality) : dot ≤ m := Or.inl rfl

/-- A modality is associative: its slash is input to harmonic composition, which rebrackets. -/
def Associative (m : Modality) : Prop := m ≤ diamond

/-- A modality is permutative: its slash is input to crossed composition, which reorders. -/
def Permutative (m : Modality) : Prop := m ≤ cross

instance (m : Modality) : Decidable m.Associative := inferInstanceAs (Decidable (m ≤ diamond))

instance (m : Modality) : Decidable m.Permutative := inferInstanceAs (Decidable (m ≤ cross))

/-- One modality is below another exactly when it has each of the two properties the other
has. -/
theorem le_iff_licences {m m' : Modality} :
    m ≤ m' ↔ (m'.Associative → m.Associative) ∧ (m'.Permutative → m.Permutative) := by
  cases m <;> cases m' <;> decide

/-- The two properties determine the modality: the four modalities are the four choices of
associative or not and permutative or not. -/
theorem eq_iff_licences {m m' : Modality} :
    m = m' ↔ (m.Associative ↔ m'.Associative) ∧ (m.Permutative ↔ m'.Permutative) := by
  cases m <;> cases m' <;> decide

end Modality

/-! ### Categories -/

/-- CCG categories over a type `α` of atomic categories, built from atoms by slashes that each
look to a side and carry a `Modality`. -/
inductive Cat (α : Type*) where
  /-- An atomic category. -/
  | atom : α → Cat α
  /-- `X/ₘY`, when `side` is `right`, and `X\ₘY`, when it is `left`, look to that side for a `Y`
  to give an `X`, at modality `m`. -/
  | slash (side : Edge) (x : Cat α) (m : Modality) (y : Cat α) : Cat α
  deriving Repr, DecidableEq

scoped notation:60 X "/" Y => Cat.slash Edge.right X Modality.dot Y
scoped notation:60 X "\\" Y => Cat.slash Edge.left X Modality.dot Y
scoped notation:60 X "/⋄" Y => Cat.slash Edge.right X Modality.diamond Y
scoped notation:60 X "\\⋄" Y => Cat.slash Edge.left X Modality.diamond Y
scoped notation:60 X "/×" Y => Cat.slash Edge.right X Modality.cross Y
scoped notation:60 X "\\×" Y => Cat.slash Edge.left X Modality.cross Y
scoped notation:60 X "/⋆" Y => Cat.slash Edge.right X Modality.star Y
scoped notation:60 X "\\⋆" Y => Cat.slash Edge.left X Modality.star Y

namespace Cat

variable {α : Type*}

/-! ### Targets and arguments -/

/-- An argument of a category, a slash–category pair. -/
structure Arg (α : Type*) where
  /-- The side the slash looks to, `right` for `/` and `left` for `\`. -/
  side : Edge
  /-- The modality of the slash. -/
  modality : Modality
  /-- The argument category. -/
  cat : Cat α
  deriving Repr, DecidableEq

/-- `x.push a` is `x` with `a` as its new outermost argument. -/
def push (x : Cat α) (a : Arg α) : Cat α := .slash a.side x a.modality a.cat

@[simp] theorem push_mk (x y : Cat α) (s : Edge) (m : Modality) :
    x.push ⟨s, m, y⟩ = .slash s x m y := rfl

/-- `x.pushArgs β` is the category `xβ`, which adds the arguments `β` to `x` innermost first, so
that `x.pushArgs [a₁, a₂]` has `a₂` as its outermost argument. -/
def pushArgs (x : Cat α) (β : List (Arg α)) : Cat α := β.foldl push x

@[simp] theorem pushArgs_nil (x : Cat α) : x.pushArgs [] = x := rfl

@[simp] theorem pushArgs_cons (x : Cat α) (a : Arg α) (β : List (Arg α)) :
    x.pushArgs (a :: β) = (x.push a).pushArgs β := rfl

@[simp] theorem pushArgs_append (x : Cat α) (β γ : List (Arg α)) :
    x.pushArgs (β ++ γ) = (x.pushArgs β).pushArgs γ := List.foldl_append

/-- The target of a category, its leftmost atom after stripping all arguments, which plays the
role of a function's return type. -/
def target : Cat α → α
  | .atom a => a
  | .slash _ x _ _ => target x

@[simp] theorem target_atom (a : α) : target (atom a) = a := rfl

@[simp] theorem target_slash (s : Edge) (x y : Cat α) (m : Modality) :
    target (slash s x m y) = target x := rfl

@[simp] theorem target_push (x : Cat α) (a : Arg α) : (x.push a).target = x.target := rfl

@[simp] theorem target_pushArgs (x : Cat α) (β : List (Arg α)) :
    (x.pushArgs β).target = x.target := by
  induction β generalizing x <;> simp [*]

/-- The arguments of a category, innermost first. -/
def args : Cat α → List (Arg α)
  | .atom _ => []
  | .slash s x m y => x.args ++ [⟨s, m, y⟩]

@[simp] theorem args_atom (a : α) : args (atom a) = [] := rfl

@[simp] theorem args_slash (s : Edge) (x y : Cat α) (m : Modality) :
    args (slash s x m y) = x.args ++ [⟨s, m, y⟩] := rfl

@[simp] theorem args_push (x : Cat α) (a : Arg α) : (x.push a).args = x.args ++ [a] := rfl

@[simp] theorem args_pushArgs (x : Cat α) (β : List (Arg α)) :
    (x.pushArgs β).args = x.args ++ β := by
  induction β generalizing x <;> simp [*]

@[simp] theorem atom_target_pushArgs_args (c : Cat α) : (atom c.target).pushArgs c.args = c := by
  induction c with
  | atom => rfl
  | slash s x m y ih => simp [ih]

/-- Every category is uniquely its target followed by its arguments. -/
def equivTargetArgs : Cat α ≃ α × List (Arg α) where
  toFun c := (c.target, c.args)
  invFun p := (atom p.1).pushArgs p.2
  left_inv := atom_target_pushArgs_args
  right_inv p := by simp

theorem atom_pushArgs_eq_iff {a : α} {β : List (Arg α)} {c : Cat α} :
    (atom a).pushArgs β = c ↔ a = c.target ∧ β = c.args :=
  (equivTargetArgs.symm_apply_eq (x := (a, β))).trans Prod.ext_iff

/-! ### Type-raising

Type-raising is morpholexical in [steedman-2019], the work of case morphemes rather than a
syntactic rule, so these build the categories that raised lexical entries carry. -/

/-- `forwardTypeRaise x t` is `t / (t \ x)`, the forward-raised (`>T`) category of `x` at
target `t`. -/
def forwardTypeRaise (x : Cat α) (t : Cat α) : Cat α :=
  t / (t \ x)

/-- `backwardTypeRaise x t` is `t \ (t / x)`, the backward-raised (`<T`) category of `x` at
target `t`. -/
def backwardTypeRaise (x : Cat α) (t : Cat α) : Cat α :=
  t \ (t / x)

end Cat

end CCG
