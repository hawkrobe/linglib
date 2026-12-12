module

public import Linglib.Core.ModelTheory.ManySorted.Signature
public import Mathlib.Data.Nat.Notation

/-!
# Many-sorted languages with binding

A symbol of a many-sorted language may bind variables in its arguments, as abstraction binds one
in its body. An argument of such a symbol has, besides its sort, the sorts of the variables it
binds, so the shape of the symbol's arguments is a shape over pairs of a list of sorts and a
sort, and a structure takes an argument that binds variables as a function of their values. A
term is a term in a context, the list of the sorts of its variables, and a variable is a position
in the context, so a binder binds the newest variable of its argument and substitution captures
nothing.

## Main definitions

* `ManySorted.Binding.Signature`: the shape of the arguments of a symbol that may bind.
* `ManySorted.Binding.Abs`: the domain of an argument that binds variables.
* `ManySorted.Binding.Language`, `ManySorted.Binding.Language.Structure`: a language whose
  symbols may bind, and a structure for it.
* `ManySorted.Binding.Var`, `ManySorted.Binding.Env`: the variables of a context and the
  assignments to them.
* `ManySorted.Binding.Language.Term`: the terms in a context.
* `ManySorted.Binding.Language.Term.realize`: the value of a term at an assignment.
* `ManySorted.Binding.Language.Term.subst`: substitution of terms for variables.
* `ManySorted.Binding.Language.Term.Occurs`: a variable occurs free in a term.
* `ManySorted.Binding.Abs.app`: an argument over a parameter at one value of the parameter.

## Main results

* `ManySorted.Binding.Language.Term.realize_subst`: a substituted term has the value of the term
  at the values of the substitutes.
* `ManySorted.Binding.Language.Term.realize_congr`: the value of a term depends on an assignment
  only at the variables that occur in it.

## Implementation notes

A term has leaves as well as variables: a leaf has a value of its own and is not substituted for.
-/

@[expose] public section

universe u v w w'

namespace ManySorted.Binding

/-! ### Languages and structures -/

variable {S : Type u}

/-- The shape of the arguments of a symbol that may bind: a shape whose arguments each have the
sorts of the variables they bind and a sort. -/
abbrev Signature (S : Type u) : Type u := ManySorted.Signature (List S × S)

/-- The domain of an argument of sort `s` that binds variables of the sorts `Δ`, over the domains
`D`: the functions of the values of the variables, the first sort that of the outermost. -/
abbrev Abs (D : S → Type w) : List S → S → Type w
  | [], s => D s
  | a :: Δ, s => D a → Abs D Δ s

/-- The arguments of a shape over the domains `D`, each a function of the values of the variables
it binds. -/
abbrev Args (D : S → Type w) (σ : Signature S) : Type w :=
  σ.Interpret fun p ↦ Abs D p.1 p.2

/-- A many-sorted language whose symbols may bind: the function symbols by the shape of their
arguments, each with the sorts of the variables it binds and its sort, and the sort of the
result. -/
structure Language (S : Type u) where
  /-- The function symbols with arguments of shape `σ` and result of sort `t`. -/
  Functions : Signature S → S → Type v

/-- A structure for a language over the domains `D`: a function for each symbol, which takes an
argument that binds variables as a function of their values. -/
class Language.Structure (L : Language.{u, v} S) (D : S → Type w) where
  /-- The function a symbol denotes. -/
  funMap {σ : Signature S} {t : S} : L.Functions σ t → Args D σ → D t

/-- The variables of a sort in a context: the positions of the sort in it, the newest first. -/
inductive Var : List S → S → Type u
  /-- The newest variable. -/
  | zero {Γ : List S} {s : S} : Var (s :: Γ) s
  /-- A variable of the context before the newest was added. -/
  | succ {Γ : List S} {s a : S} (x : Var Γ s) : Var (a :: Γ) s

/-- The position of a variable in its context. -/
def Var.index : {Γ : List S} → {s : S} → Var Γ s → ℕ
  | _, _, .zero => 0
  | _, _, .succ x => x.index + 1

/-- A renaming: a variable of `Δ` for each variable of `Γ`, of the same sort. -/
abbrev Renaming (Γ Δ : List S) : Type u := ∀ s, Var Γ s → Var Δ s

/-- The renaming under a binder: the bound variable stays and the others are renamed. -/
def Renaming.lift {Γ Δ : List S} (ρ : Renaming Γ Δ) (a : S) : Renaming (a :: Γ) (a :: Δ)
  | _, .zero => .zero
  | _, .succ x => .succ (ρ _ x)

/-- An assignment: a value for each variable of a context. -/
abbrev Env (D : S → Type w) (Γ : List S) : Type (max u w) := ∀ s, Var Γ s → D s

variable {D : S → Type w} {Γ Δ : List S} {L : Language.{u, v} S} {α : S → Type w'}

/-- The assignment that gives the newest variable the value `x` and the others their values under
`g`. -/
def Env.cons {a : S} (x : D a) (g : Env D Γ) : Env D (a :: Γ)
  | _, .zero => x
  | _, .succ y => g _ y

theorem Env.cons_lift {a : S} (x : D a) (g : Env D Δ) (ρ : Renaming Γ Δ) :
    (fun s y ↦ g.cons x s (ρ.lift a s y)) = Env.cons x fun s y ↦ g s (ρ s y) := by
  funext s y; cases y <;> rfl

/-- The terms of a language over leaves `α` in a context, by the shape of what they denote. -/
inductive Language.Term (L : Language.{u, v} S) (α : S → Type w') :
    List S → Signature S → Type (max u v w')
  /-- A leaf. -/
  | leaf {Γ : List S} {s : S} (x : α s) : Term L α Γ (.of ([], s))
  /-- A variable of the context. -/
  | var {Γ : List S} {s : S} (x : Var Γ s) : Term L α Γ (.of ([], s))
  /-- A function symbol applied to a term of the shape of its arguments. -/
  | func {Γ : List S} {σ : Signature S} {t : S} (f : L.Functions σ t)
      (r : Term L α Γ σ) : Term L α Γ (.of ([], t))
  /-- A pair of terms. -/
  | prod {Γ : List S} {σ τ : Signature S} (a : Term L α Γ σ) (b : Term L α Γ τ) :
      Term L α Γ (.prod σ τ)
  /-- The empty tuple. -/
  | nil {Γ : List S} : Term L α Γ .nil
  /-- An argument with its newest variable bound. -/
  | abs {Γ Δ : List S} {a s : S} (b : Term L α (a :: Γ) (.of (Δ, s))) :
      Term L α Γ (.of (a :: Δ, s))

namespace Language.Term

/-- The value of a term in a structure, given the values of its leaves and an assignment to its
variables. -/
def realize (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) :
    {Γ : List S} → {σ : Signature S} → L.Term α Γ σ → Env D Γ → Args D σ
  | _, _, .leaf x, _ => ρ x
  | _, _, .var x, g => g _ x
  | _, _, .func f r, g => M.funMap f (r.realize M ρ g)
  | _, _, .prod a b, g => (a.realize M ρ g, b.realize M ρ g)
  | _, _, .nil, _ => PUnit.unit
  | _, _, .abs b, g => fun x ↦ b.realize M ρ (g.cons x)

@[simp] theorem realize_leaf (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) {s : S} (x : α s)
    (g : Env D Γ) : (leaf x : L.Term α Γ _).realize M ρ g = ρ x := rfl

@[simp] theorem realize_var (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) {s : S} (x : Var Γ s)
    (g : Env D Γ) : (var x : L.Term α Γ _).realize M ρ g = g s x := rfl

@[simp] theorem realize_func (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) {σ : Signature S}
    {t : S} (f : L.Functions σ t) (r : L.Term α Γ σ) (g : Env D Γ) :
    (func f r).realize M ρ g = M.funMap f (r.realize M ρ g) := rfl

@[simp] theorem realize_abs (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) {a s : S}
    (b : L.Term α (a :: Γ) (.of (Δ, s))) (g : Env D Γ) (x : D a) :
    (abs b).realize M ρ g x = b.realize M ρ (g.cons x) := rfl

/-- The term with its variables renamed. -/
def rename : {Γ Δ : List S} → {σ : Signature S} → L.Term α Γ σ → Renaming Γ Δ → L.Term α Δ σ
  | _, _, _, .leaf x, _ => .leaf x
  | _, _, _, .var x, ρ => .var (ρ _ x)
  | _, _, _, .func f r, ρ => .func f (r.rename ρ)
  | _, _, _, .prod a b, ρ => .prod (a.rename ρ) (b.rename ρ)
  | _, _, _, .nil, _ => .nil
  | _, _, _, .abs b, ρ => .abs (b.rename (ρ.lift _))

end Language.Term

/-- A substitution: a term over `Δ` for each variable of `Γ`. -/
abbrev Language.Substitution (L : Language.{u, v} S) (α : S → Type w') (Γ Δ : List S) :
    Type (max u v w') :=
  ∀ s, Var Γ s → L.Term α Δ (.of ([], s))

/-- The substitution under a binder: the bound variable stays. -/
def Language.Substitution.lift (θ : L.Substitution α Γ Δ) (a : S) :
    L.Substitution α (a :: Γ) (a :: Δ)
  | _, .zero => .var .zero
  | _, .succ x => (θ _ x).rename fun _ ↦ .succ

/-- The substitution of a term for the newest variable. -/
def Language.Substitution.single {a : S} (t : L.Term α Γ (.of ([], a))) :
    L.Substitution α (a :: Γ) Γ
  | _, .zero => t
  | _, .succ x => .var x

namespace Language.Term

/-- The term with each variable replaced by its term under a substitution. -/
def subst : {Γ Δ : List S} → {σ : Signature S} → L.Term α Γ σ →
    L.Substitution α Γ Δ → L.Term α Δ σ
  | _, _, _, .leaf x, _ => .leaf x
  | _, _, _, .var x, θ => θ _ x
  | _, _, _, .func f r, θ => .func f (r.subst θ)
  | _, _, _, .prod a b, θ => .prod (a.subst θ) (b.subst θ)
  | _, _, _, .nil, _ => .nil
  | _, _, _, .abs b, θ => .abs (b.subst (θ.lift _))

variable (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s)

theorem realize_rename {σ : Signature S} (t : L.Term α Γ σ) (r : Renaming Γ Δ) (g : Env D Δ) :
    (t.rename r).realize M ρ g = t.realize M ρ fun s x ↦ g s (r s x) := by
  induction t generalizing Δ with
  | leaf x => rfl
  | var x => rfl
  | func f r ih => simp only [rename, realize, ih]
  | prod a b iha ihb => simp only [rename, realize, iha, ihb]
  | nil => rfl
  | abs b ih => funext x; simp only [rename, realize, ih, Env.cons_lift]

/-- The substitution lemma: a substituted term has the value of the term at the values of the
substitutes. -/
theorem realize_subst {σ : Signature S} (t : L.Term α Γ σ) (θ : L.Substitution α Γ Δ)
    (g : Env D Δ) :
    (t.subst θ).realize M ρ g = t.realize M ρ fun s x ↦ (θ s x).realize M ρ g := by
  induction t generalizing Δ with
  | leaf x => rfl
  | var x => rfl
  | func f r ih => simp only [subst, realize, ih]
  | prod a b iha ihb => simp only [subst, realize, iha, ihb]
  | nil => rfl
  | abs b ih =>
    funext x
    simp only [subst, realize, ih]
    congr 1
    funext s y
    cases y with
    | zero => rfl
    | succ y => exact realize_rename M ρ _ _ _

/-- A term with a term substituted for its newest variable has the value of the term at the
assignment that gives the variable the value of the substitute. -/
theorem realize_subst_single {a : S} {σ : Signature S} (b : L.Term α (a :: Γ) σ)
    (t : L.Term α Γ (.of ([], a))) (g : Env D Γ) :
    (b.subst (.single t)).realize M ρ g = b.realize M ρ (g.cons (t.realize M ρ g)) := by
  rw [realize_subst]
  congr 1
  funext s y
  cases y <;> rfl

/-- A variable occurs free in a term. -/
def Occurs : {Γ : List S} → {σ : Signature S} → {s : S} → Var Γ s → L.Term α Γ σ → Prop
  | _, _, _, _, .leaf _ => False
  | _, _, _, x, .var y => x.index = y.index
  | _, _, _, x, .func _ r => Occurs x r
  | _, _, _, x, .prod a b => Occurs x a ∨ Occurs x b
  | _, _, _, _, .nil => False
  | _, _, _, x, .abs b => Occurs (.succ x) b

/-- The value of a term depends on an assignment only at the variables that occur in it. -/
theorem realize_congr {σ : Signature S}
    (t : L.Term α Γ σ) {g g' : Env D Γ} (h : ∀ s (x : Var Γ s), t.Occurs x → g s x = g' s x) :
    t.realize M ρ g = t.realize M ρ g' := by
  induction t with
  | leaf x => rfl
  | var y => exact h _ y rfl
  | func f r ih => exact congrArg (M.funMap f) (ih h)
  | prod a b iha ihb =>
    exact Prod.ext (iha fun s x hx ↦ h s x (.inl hx)) (ihb fun s x hx ↦ h s x (.inr hx))
  | nil => rfl
  | abs b ih =>
    funext v
    refine ih fun s x hx ↦ ?_
    cases x with
    | zero => rfl
    | succ x => exact h s x hx

end Language.Term

/-! ### Arguments over a parameter -/

/-- An argument over a parameter at one value of the parameter, each variable it binds given the
value that is constant in the parameter. -/
def Abs.app {A : Type w'} : (Δ : List S) → {s : S} → Abs (fun s ↦ A → D s) Δ s → A → Abs D Δ s
  | [], _, f, i => f i
  | _ :: Δ, _, F, i => fun x ↦ Abs.app Δ (F fun _ ↦ x) i

/-- The arguments of a shape over a parameter at one value of the parameter. -/
def Args.app {A : Type w'} : {σ : Signature S} → Args (fun s ↦ A → D s) σ → A →
    Args D σ
  | .nil, _, _ => PUnit.unit
  | .of p, f, i => Abs.app p.1 f i
  | .prod _ _, p, i => (Args.app p.1 i, Args.app p.2 i)

end ManySorted.Binding
