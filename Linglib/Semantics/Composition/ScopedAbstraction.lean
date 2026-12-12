module

public import Linglib.Core.ModelTheory.ManySorted.Binding
public import Linglib.Semantics.Composition.Interpret

/-!
# Predicate abstraction as a symbol that binds

Heim and Kratzer's abstraction over an index is a rule on values that depend on an assignment,
and the index is a name: the binder of `n` gives a value to every trace with index `n` below it.
Abstraction is here a symbol that binds a variable of its body, in a language whose terms are
terms in a context. A constituent combined with the abstract of a body then has the value of the
body with the constituent for its variable, whatever else the body binds. A derivation with
abstraction over indices is a term of this language, each trace the variable of the nearest
binder of its index, and it keeps its value: the assignment gives each bound index the value of
its variable.

## Main definitions

* `Interpreter.ScopedAbstraction`, `ManySorted.Language.withScopedAbstraction`: a language of
  rules with abstraction that binds a variable.
* `ManySorted.toScoped`: a derivation with abstraction over indices as
  a term with abstraction that binds.

## Main results

* `ManySorted.Language.withScopedAbstraction.realize_raise`: raising is β-expansion.
* `ManySorted.Language.withAbstraction.realize_toScoped`: a derivation keeps its value.

## Implementation notes

A word of a derivation may read the assignment, as a pronoun does, and a binder of its index then
binds it. The comparison is for derivations whose words do not read it, so that every bound
reader of the assignment is a trace.

## References

* [heim-kratzer-1998]
-/

@[expose] public section

open ManySorted

namespace Interpreter

open ManySorted

variable {B : Type} {Γ : ℕ → Ty B} {L : ManySorted.Language.{0, 0} (Ty B)} {D : B → Type}
  {W : Ty B → Type}

/-- The symbols of a language of rules with abstraction that binds: the rules, and abstraction over
a variable of each type. -/
inductive ScopedAbstraction (L : ManySorted.Language.{0, 0} (Ty B)) :
    Binding.Signature (Ty B) → Ty B → Type
  /-- A rule of the language. -/
  | rule {σ : ManySorted.Signature (Ty B)} {t : Ty B} (f : L.Functions σ t) :
      ScopedAbstraction L (.ofFirstOrder σ) t
  /-- Abstraction over a variable of type `a` in a body of type `b`. -/
  | lam (a b : Ty B) : ScopedAbstraction L (.bind a (.of b)) (a ⇒ b)

end Interpreter

namespace ManySorted.Language

open Interpreter

variable {B : Type} {Γ : ℕ → Ty B} {L : ManySorted.Language.{0, 0} (Ty B)} {D : B → Type}
  {W : Ty B → Type}

/-- A language of rules with abstraction that binds a variable. -/
abbrev withScopedAbstraction (L : ManySorted.Language.{0, 0} (Ty B)) :
    Binding.Language (Ty B) :=
  ⟨ScopedAbstraction L⟩

/-- The structure of a language with abstraction that binds: the rules of the language, and the
abstract of a body the function it is of the value of its variable. -/
def withScopedAbstraction.structure (M : L.Structure (Ty.Dom D)) :
    (L.withScopedAbstraction).Structure (Ty.Dom D) where
  funMap
    | .rule f, x => M.funMap f (Binding.Signature.Interpret.toFirstOrder x)
    | .lam _ _, F => F

/-- Raising is β-expansion, with no condition on the binders of the body: where a rule applies an
abstract to a value of the bound type by substitution, a constituent combined with the abstract of
a body has the value of the body with the constituent for its variable. -/
theorem withScopedAbstraction.realize_raise
    (M : L.Structure (Ty.Dom D)) {α : Ty B → Type} (ρ : ∀ a, α a → a.Dom D) {Δ : List (Ty B)}
    {a b : Ty B}
    (ba : L.Binary a (a ⇒ b) b)
    (hβ : ∀ (v : a.Dom D) (F : a.Dom D → b.Dom D), M.funMap ba (v, F) = F v)
    (t : L.withScopedAbstraction.Term α Δ (.of a))
    (d : L.withScopedAbstraction.Term α (a :: Δ) (.of b)) (e : Binding.Env (Ty.Dom D) Δ) :
    (Binding.Language.Term.func (L := L.withScopedAbstraction) (.rule ba)
        (.prod t (.func (.lam a b) (.bind d)))).realize (withScopedAbstraction.structure M) ρ e =
      (d.subst (.single t)).realize (withScopedAbstraction.structure M) ρ e :=
  (hβ _ _).trans (Binding.Language.Term.realize_subst_single _ ρ d t e).symm

end ManySorted.Language

namespace Interpreter

variable {B : Type} {Γ : ℕ → Ty B} {D : B → Type}

/-- The variable an index is, in the context of the indices bound so far. -/
def scopedVar (Γ : ℕ → Ty B) : (ns : List ℕ) → (n : ℕ) → Option (Binding.Var (ns.map Γ) (Γ n))
  | [], _ => none
  | m :: ns, n => if h : m = n then some (h ▸ .zero) else (scopedVar Γ ns n).map .succ

/-- The assignment that gives each bound index the value of its variable. -/
def boundAssignment (g : ∀ n, (Γ n).Dom D) (ns : List ℕ)
    (e : Binding.Env (Ty.Dom D) (ns.map Γ)) : ∀ n, (Γ n).Dom D :=
  fun n ↦ match scopedVar Γ ns n with
    | some x => e _ x
    | none => g n

theorem boundAssignment_cons (g : ∀ n, (Γ n).Dom D) (ns : List ℕ)
    (e : Binding.Env (Ty.Dom D) (ns.map Γ)) (n : ℕ) (v : (Γ n).Dom D) :
    boundAssignment g (n :: ns) (e.cons v) = Function.update (boundAssignment g ns e) n v := by
  funext k
  by_cases h : n = k
  · subst h
    simp [boundAssignment, scopedVar, Binding.Env.cons]
  · simp only [boundAssignment, scopedVar, h, ↓reduceDIte, Function.update_of_ne (Ne.symm h)]
    cases scopedVar Γ ns k <;> rfl

end Interpreter

namespace ManySorted.Language.withAbstraction

open Interpreter

variable {B : Type} {Γ : ℕ → Ty B} {L : ManySorted.Language.{0, 0} (Ty B)} {D : B → Type}
  {W : Ty B → Type}

/-- A derivation with abstraction over indices as a term with abstraction that binds, in the
context of the indices `ns` bound so far: a trace is the variable of the nearest binder of its
index, or a leaf if no binder has it. -/
def toScoped : {σ : ManySorted.Signature (Ty B)} →
    (L.withAbstraction Γ).Term (Leaf W Γ) σ → (ns : List ℕ) →
    (L.withScopedAbstraction).Term (Leaf W Γ) (ns.map Γ) (.ofFirstOrder σ)
  | _, .var (.word x), _ => .leaf (.word x)
  | _, .var (.trace n), ns =>
    match scopedVar Γ ns n with
    | some x => .var x
    | none => .leaf (.trace n)
  | _, .func (.inl f) r, ns => .func (.rule f) (toScoped r ns)
  | _, .func (.inr f) r, ns =>
    Language.mk₂Cases
      (motive := fun σ u _ ↦
        (∀ ns : List ℕ, (L.withScopedAbstraction).Term (Leaf W Γ) (ns.map Γ) (.ofFirstOrder σ)) →
          (L.withScopedAbstraction).Term (Leaf W Γ) (ns.map Γ) (.of u))
      (fun | .index n b => fun r ↦ .func (.lam (Γ n) b) (.bind (r (n :: ns)))) nofun f
      fun ns ↦ toScoped r ns
  | _, .prod a b, ns =>
    .prod (toScoped a ns) (toScoped b ns)
  | _, .nil, _ => .nil

/-- **Indices are names of bound variables.** A derivation whose words do not read the assignment
has, as a term with abstraction that binds, the value it has relative to the assignment that gives
each bound index the value of its variable. -/
theorem realize_toScoped [M : L.Structure (Ty.Dom D)]
    (ρ : ∀ {a : Ty B}, W a → (∀ n, (Γ n).Dom D) → a.Dom D)
    (hρ : ∀ {a : Ty B} (w : W a) (g g' : ∀ n, (Γ n).Dom D), ρ w g = ρ w g')
    (g : ∀ n, (Γ n).Dom D) {σ : ManySorted.Signature (Ty B)}
    (d : (L.withAbstraction Γ).Term (Leaf W Γ) σ) (ns : List ℕ)
    (e : Binding.Env (Ty.Dom D) (ns.map Γ)) :
    Binding.Signature.Interpret.toFirstOrder
        ((toScoped d ns).realize
          (withScopedAbstraction.structure M) (fun _ l ↦ Leaf.val ρ l g) e) =
      Signature.Interpret.app
        (d.realize (Language.withAbstraction.structure (Assignments.total D Γ)) (Leaf.val ρ))
        (boundAssignment g ns e) := by
  induction d generalizing ns with
  | var x =>
    cases x with
    | word x => exact hρ x _ _
    | trace n =>
      have hb : boundAssignment g ns e n =
          match scopedVar Γ ns n with
          | some x => e _ x
          | none => g n := rfl
      show Binding.Signature.Interpret.toFirstOrder (σ := .of (Γ n)) _ = boundAssignment g ns e n
      rw [hb]
      simp only [toScoped]
      cases scopedVar Γ ns n <;> rfl
  | nil => rfl
  | prod a b iha ihb => exact Prod.ext (iha ns e) (ihb ns e)
  | @func σ' u f r ih =>
    cases f with
    | inl f => exact congrArg (M.funMap f) (ih ns e)
    | inr f =>
      cases σ' with
      | nil => exact nomatch f
      | prod σ₁ σ₂ => cases σ₁ <;> cases σ₂ <;> exact nomatch f
      | of a =>
        cases f with
        | index m b =>
          funext v
          have := ih (m :: ns) (e.cons v)
          rw [boundAssignment_cons] at this
          exact this

end ManySorted.Language.withAbstraction
