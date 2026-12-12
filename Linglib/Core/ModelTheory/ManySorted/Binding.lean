module

public import Linglib.Core.ModelTheory.ManySorted.Signature
public import Mathlib.Data.Nat.Notation

/-!
# Many-sorted languages with binding

A symbol of a many-sorted language may bind variables in its arguments, as abstraction binds one
in its body. The shape of such a symbol's arguments says which variables each argument binds, and
a structure takes an argument that binds a variable of sort `a` as a function of the values of
sort `a`. A term is a term in a context, the list of the sorts of its variables, and a variable is
a position in the context, so a binder binds the newest variable of its argument and substitution
captures nothing.

## Main definitions

* `ManySorted.Binding.Signature`: the shape of a symbol's arguments, with binding.
* `ManySorted.Binding.Language`, `ManySorted.Binding.Language.Structure`: a language whose
  symbols may bind, and a structure for it.
* `ManySorted.Binding.Var`, `ManySorted.Binding.Env`: the variables of a context and the
  assignments to them.
* `ManySorted.Binding.Language.Term`: the terms in a context.
* `ManySorted.Binding.Language.Term.realize`: the value of a term at an assignment.
* `ManySorted.Binding.Language.Term.subst`: substitution of terms for variables.
* `ManySorted.Binding.Language.Term.Occurs`: a variable occurs free in a term.

## Main results

* `ManySorted.Binding.Language.Term.realize_subst`: a substituted term has the value of the term
  at the values of the substitutes.
* `ManySorted.Binding.Language.Term.realize_congr`: the value of a term depends on an assignment
  only at the variables that occur in it.

## Implementation notes

A shape with binding is a type of its own beside `ManySorted.Signature`, whose shapes are those
with no binding, by `ManySorted.Binding.Signature.ofFirstOrder`. A term has leaves as well as
variables: a leaf has a value of its own and is not substituted for.
-/

@[expose] public section

universe u v w w'

namespace ManySorted.Binding

/-! ### Shapes, languages and structures -/

/-- The shape of a symbol's arguments, where an argument may bind variables. -/
inductive Signature (S : Type u) where
  /-- No arguments. -/
  | nil : Signature S
  /-- One argument of a sort. -/
  | of (s : S) : Signature S
  /-- The arguments of one shape paired with those of another. -/
  | prod (σ τ : Signature S) : Signature S
  /-- Arguments in which a variable of sort `a` is bound. -/
  | bind (a : S) (σ : Signature S) : Signature S

variable {S : Type u}

/-- The arguments of a shape over the domains `D`: an argument that binds a variable is a
function of its value. -/
abbrev Signature.Interpret (D : S → Type w) : Signature S → Type w
  | .nil => PUnit
  | .of s => D s
  | .prod σ τ => Interpret D σ × Interpret D τ
  | .bind a σ => D a → Interpret D σ

/-- A many-sorted language whose symbols may bind: the function symbols with arguments of a given
shape and a result of a given sort. -/
structure Language (S : Type u) where
  /-- The function symbols with arguments of shape `σ` and result of sort `t`. -/
  Functions : Signature S → S → Type v

/-- A structure for a language over the domains `D`: a function for each symbol, which takes an
argument that binds a variable as a function of the variable's value. -/
structure Language.Structure (L : Language.{u, v} S) (D : S → Type w) where
  /-- The function a symbol denotes. -/
  funMap {σ : Signature S} {t : S} : L.Functions σ t → σ.Interpret D → D t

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
  | leaf {Γ : List S} {s : S} (x : α s) : Term L α Γ (.of s)
  /-- A variable of the context. -/
  | var {Γ : List S} {s : S} (x : Var Γ s) : Term L α Γ (.of s)
  /-- A function symbol applied to a term of the shape of its arguments. -/
  | func {Γ : List S} {σ : Signature S} {t : S} (f : L.Functions σ t) (r : Term L α Γ σ) :
      Term L α Γ (.of t)
  /-- A pair of terms. -/
  | prod {Γ : List S} {σ τ : Signature S} (a : Term L α Γ σ) (b : Term L α Γ τ) :
      Term L α Γ (.prod σ τ)
  /-- The empty tuple. -/
  | nil {Γ : List S} : Term L α Γ .nil
  /-- A term with its newest variable bound. -/
  | bind {Γ : List S} {a : S} {σ : Signature S} (b : Term L α (a :: Γ) σ) :
      Term L α Γ (.bind a σ)

namespace Language.Term

/-- The value of a term in a structure, given the values of its leaves and an assignment to its
variables. -/
def realize (M : L.Structure D) (ρ : ∀ s, α s → D s) :
    {Γ : List S} → {σ : Signature S} → L.Term α Γ σ → Env D Γ → σ.Interpret D
  | _, _, .leaf x, _ => ρ _ x
  | _, _, .var x, g => g _ x
  | _, _, .func f r, g => M.funMap f (r.realize M ρ g)
  | _, _, .prod a b, g => (a.realize M ρ g, b.realize M ρ g)
  | _, _, .nil, _ => PUnit.unit
  | _, _, .bind b, g => fun x ↦ b.realize M ρ (g.cons x)

/-- The term with its variables renamed. -/
def rename : {Γ Δ : List S} → {σ : Signature S} → L.Term α Γ σ → Renaming Γ Δ → L.Term α Δ σ
  | _, _, _, .leaf x, _ => .leaf x
  | _, _, _, .var x, ρ => .var (ρ _ x)
  | _, _, _, .func f r, ρ => .func f (r.rename ρ)
  | _, _, _, .prod a b, ρ => .prod (a.rename ρ) (b.rename ρ)
  | _, _, _, .nil, _ => .nil
  | _, _, _, .bind b, ρ => .bind (b.rename (ρ.lift _))

end Language.Term

/-- A substitution: a term over `Δ` for each variable of `Γ`. -/
abbrev Language.Substitution (L : Language.{u, v} S) (α : S → Type w') (Γ Δ : List S) :
    Type (max u v w') :=
  ∀ s, Var Γ s → L.Term α Δ (.of s)

/-- The substitution under a binder: the bound variable stays. -/
def Language.Substitution.lift (θ : L.Substitution α Γ Δ) (a : S) :
    L.Substitution α (a :: Γ) (a :: Δ)
  | _, .zero => .var .zero
  | _, .succ x => (θ _ x).rename fun _ ↦ .succ

/-- The substitution of a term for the newest variable. -/
def Language.Substitution.single {a : S} (t : L.Term α Γ (.of a)) : L.Substitution α (a :: Γ) Γ
  | _, .zero => t
  | _, .succ x => .var x

namespace Language.Term

/-- The term with each variable replaced by its term under a substitution. -/
def subst : {Γ Δ : List S} → {σ : Signature S} → L.Term α Γ σ → L.Substitution α Γ Δ →
    L.Term α Δ σ
  | _, _, _, .leaf x, _ => .leaf x
  | _, _, _, .var x, θ => θ _ x
  | _, _, _, .func f r, θ => .func f (r.subst θ)
  | _, _, _, .prod a b, θ => .prod (a.subst θ) (b.subst θ)
  | _, _, _, .nil, _ => .nil
  | _, _, _, .bind b, θ => .bind (b.subst (θ.lift _))

variable (M : L.Structure D) (ρ : ∀ s, α s → D s)

theorem realize_rename {σ : Signature S} (t : L.Term α Γ σ) (r : Renaming Γ Δ) (g : Env D Δ) :
    (t.rename r).realize M ρ g = t.realize M ρ fun s x ↦ g s (r s x) := by
  induction t generalizing Δ with
  | leaf x => rfl
  | var x => rfl
  | func f r ih => simp only [rename, realize, ih]
  | prod a b iha ihb => simp only [rename, realize, iha, ihb]
  | nil => rfl
  | bind b ih => funext x; simp only [rename, realize, ih, Env.cons_lift]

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
  | bind b ih =>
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
    (t : L.Term α Γ (.of a)) (g : Env D Γ) :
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
  | _, _, _, x, .bind b => Occurs (.succ x) b

/-- The value of a term depends on an assignment only at the variables that occur in it. -/
theorem realize_congr (M : L.Structure D) (ρ : ∀ s, α s → D s) {σ : Signature S}
    (t : L.Term α Γ σ) {g g' : Env D Γ} (h : ∀ s (x : Var Γ s), t.Occurs x → g s x = g' s x) :
    t.realize M ρ g = t.realize M ρ g' := by
  induction t with
  | leaf x => rfl
  | var y => exact h _ y rfl
  | func f r ih => exact congrArg (M.funMap f) (ih h)
  | prod a b iha ihb =>
    exact Prod.ext (iha fun s x hx ↦ h s x (.inl hx)) (ihb fun s x hx ↦ h s x (.inr hx))
  | nil => rfl
  | bind b ih =>
    funext v
    refine ih fun s x hx ↦ ?_
    cases x with
    | zero => rfl
    | succ x => exact h s x hx

end Language.Term

/-! ### Shapes without binding -/

/-- A shape none of whose arguments binds. -/
def Signature.ofFirstOrder : ManySorted.Signature S → Signature S
  | .nil => .nil
  | .of s => .of s
  | .prod σ τ => .prod (ofFirstOrder σ) (ofFirstOrder τ)

/-- The arguments of a shape none of whose arguments binds, as arguments of the shape it is. -/
def Signature.Interpret.toFirstOrder : {σ : ManySorted.Signature S} →
    (Signature.ofFirstOrder σ).Interpret D → σ.Interpret D
  | .nil, _ => PUnit.unit
  | .of _, x => x
  | .prod _ _, p => (toFirstOrder p.1, toFirstOrder p.2)

end ManySorted.Binding
