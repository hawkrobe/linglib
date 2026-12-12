module

public import Linglib.Semantics.Composition.Sorts
public import Linglib.Semantics.Reference.Rigidity

/-!
# Gallin (1975): Intensional and Higher-Order Modal Logic

Montague's intensional logic IL has variables and constants of every type, application,
abstraction and identity, and two operators on indices: `^A`, the intension of `A`, a function
from indices, and `ˇA`, the value at the current index of an intension. A term has a value at an
index under an assignment, a constant denoting at each index what its meaning gives it there.
Gallin translates IL into the two-sorted type theory Ty₂, where indices are the values of
variables of type $s$: a constant becomes a constant of type $⟨s,α⟩$ applied to a distinguished
index variable, `^A` the abstraction of the translate of `A` over that variable, and `ˇA` the
application of the translate of `A` to it. The translation preserves the semantics: the value of a
term at an index is the value of its translate with the index variable sent to that index. Every
interpretation of the constants of the translates is the meaning of the constants of IL, so a set
of formulas is satisfiable in IL exactly when its translates are in Ty₂, and likewise for
consequence and validity.

λ-conversion holds in Ty₂, and in IL where the variable is free in no scope of `^` or the argument
is modally closed. It is the case of one variable of the substitution lemma of IL: a term with
terms substituted for its variables has the value of the term at the values of the substitutes,
where the substitute for each variable free in a scope of `^` has the same value at every index.
The modally closed terms have, and they are the terms whose translates do not read the index
variable.

## Implementation notes

A term is a term in a context, the list of the types of its variables, and a variable is a position
in the context. An abstraction binds the newest variable of its body, so substitution captures no
variable, and the condition of the book's λ-conversion that the argument be free for the variable
has nothing to exclude. The translation takes the variable that is to be the index variable, which
under `^` is the variable the abstraction binds.

The types of IL and of Ty₂ are the library's, of which the book's are those over individuals
and indices, the intension type $⟨s,α⟩$ being `intens α`; a term of IL may here have any type of
Ty₂, where the book's have `s` only as the argument of an intension. The models are the standard
ones. The translates are terms over the constants of type $⟨s,α⟩$ that name the intensions of the
constants of IL, and their satisfiability is over every interpretation of those.

## References

* [gallin-1975]
-/

@[expose] public section

namespace Gallin1975

open Interpreter

universe u

/-- The types of Ty₂ (p. 58): individuals, truth values, indices and functions. -/
abbrev Ty := Interpreter.Ty Base

/-- The domain of a type in the standard frame based on individuals `E` and indices `W`
(p. 59). -/
abbrev Ty.Domain (E W : Type) (α : Ty) : Type := α.Dom (Domains.Dom { entity := E, world := W })

/-! ### Variables, renamings, environments -/

/-- The variables of type `α` in a context: the positions of `α` in it, the newest first. -/
inductive Var : List Ty → Ty → Type
  | zero {Γ : List Ty} {α : Ty} : Var (α :: Γ) α
  | succ {Γ : List Ty} {α β : Ty} (x : Var Γ α) : Var (β :: Γ) α

/-- The position of a variable in its context. -/
def Var.index : {Γ : List Ty} → {α : Ty} → Var Γ α → ℕ
  | _, _, .zero => 0
  | _, _, .succ x => x.index + 1

/-- A renaming: a variable of `Δ` for each variable of `Γ`, of the same type. -/
abbrev Renaming (Γ Δ : List Ty) : Type := ∀ α, Var Γ α → Var Δ α

/-- The renaming under a binder: the bound variable stays and the others are renamed. -/
def Renaming.lift {Γ Δ : List Ty} (ρ : Renaming Γ Δ) (β : Ty) : Renaming (β :: Γ) (β :: Δ)
  | _, .zero => .zero
  | _, .succ x => .succ (ρ _ x)

/-- An assignment: a value in the standard frame for each variable of a context. -/
abbrev Env (E W : Type) (Γ : List Ty) : Type := ∀ α, Var Γ α → Ty.Domain E W α

variable {E W : Type} {Γ Δ : List Ty} {K : Ty → Type u}

/-- The assignment that gives the newest variable the value `x` and the others their values under
`g`. -/
def Env.cons {β : Ty} (x : Ty.Domain E W β) (g : Env E W Γ) : Env E W (β :: Γ)
  | _, .zero => x
  | _, .succ y => g _ y

theorem Env.cons_lift {β : Ty} (x : Ty.Domain E W β) (g : Env E W Δ) (ρ : Renaming Γ Δ) :
    (fun α y ↦ g.cons x α (ρ.lift β α y)) = Env.cons x fun α y ↦ g α (ρ α y) := by
  funext α y; cases y <;> rfl

/-! ### Ty₂ -/

/-- The terms of Ty₂ over the constants `K` in a context: constants and variables, abstraction,
which binds the newest variable of its body, application and identity (p. 59). -/
inductive Ty2.Term (K : Ty → Type u) : List Ty → Ty → Type u
  | const {Γ : List Ty} {α : Ty} (c : K α) : Ty2.Term K Γ α
  | var {Γ : List Ty} {α : Ty} (x : Var Γ α) : Ty2.Term K Γ α
  | lam {Γ : List Ty} {α β : Ty} (b : Ty2.Term K (α :: Γ) β) : Ty2.Term K Γ (α ⇒ β)
  | app {Γ : List Ty} {α β : Ty} (f : Ty2.Term K Γ (α ⇒ β)) (a : Ty2.Term K Γ α) : Ty2.Term K Γ β
  | ident {Γ : List Ty} {α : Ty} (a b : Ty2.Term K Γ α) : Ty2.Term K Γ .t

namespace Ty2.Term

/-- The value of a term in a standard model, under an interpretation of the constants and an
assignment (pp. 59-60). -/
noncomputable def eval (I : ∀ {α : Ty}, K α → Ty.Domain E W α) :
    {Γ : List Ty} → {α : Ty} → Ty2.Term K Γ α → Env E W Γ → Ty.Domain E W α
  | _, _, .const c, _ => I c
  | _, _, .var x, g => g _ x
  | _, _, .lam b, g => fun x ↦ b.eval I (g.cons x)
  | _, _, .app f a, g => f.eval I g (a.eval I g)
  | _, _, .ident a b, g => a.eval I g = b.eval I g

/-- The term with its variables renamed. -/
def rename : {Γ Δ : List Ty} → {α : Ty} → Ty2.Term K Γ α → Renaming Γ Δ → Ty2.Term K Δ α
  | _, _, _, .const c, _ => .const c
  | _, _, _, .var x, ρ => .var (ρ _ x)
  | _, _, _, .lam b, ρ => .lam (b.rename (ρ.lift _))
  | _, _, _, .app f a, ρ => .app (f.rename ρ) (a.rename ρ)
  | _, _, _, .ident a b, ρ => .ident (a.rename ρ) (b.rename ρ)

end Ty2.Term

/-- A substitution: a term over `Δ` for each variable of `Γ`. -/
abbrev Ty2.Substitution (K : Ty → Type u) (Γ Δ : List Ty) : Type u :=
  ∀ α, Var Γ α → Ty2.Term K Δ α

/-- The substitution under a binder: the bound variable stays. -/
def Ty2.Substitution.lift (σ : Ty2.Substitution K Γ Δ) (β : Ty) :
    Ty2.Substitution K (β :: Γ) (β :: Δ)
  | _, .zero => .var .zero
  | _, .succ x => (σ _ x).rename fun _ ↦ .succ

/-- The substitution of `a` for the newest variable. -/
def Ty2.Substitution.single {β : Ty} (a : Ty2.Term K Γ β) : Ty2.Substitution K (β :: Γ) Γ
  | _, .zero => a
  | _, .succ x => .var x

namespace Ty2.Term

/-- The term with each variable replaced by its term under `σ`. -/
def subst : {Γ Δ : List Ty} → {α : Ty} → Ty2.Term K Γ α → Ty2.Substitution K Γ Δ → Ty2.Term K Δ α
  | _, _, _, .const c, _ => .const c
  | _, _, _, .var x, σ => σ _ x
  | _, _, _, .lam b, σ => .lam (b.subst (σ.lift _))
  | _, _, _, .app f a, σ => .app (f.subst σ) (a.subst σ)
  | _, _, _, .ident a b, σ => .ident (a.subst σ) (b.subst σ)

variable (I : ∀ {α : Ty}, K α → Ty.Domain E W α)

theorem eval_rename {α : Ty} (t : Ty2.Term K Γ α) (ρ : Renaming Γ Δ) (g : Env E W Δ) :
    (t.rename ρ).eval I g = t.eval I fun α x ↦ g α (ρ α x) := by
  induction t generalizing Δ with
  | const c => rfl
  | var x => rfl
  | lam b ih => funext x; simp only [rename, eval, ih, Env.cons_lift]
  | app f a ihf iha => simp only [rename, eval, ihf, iha]
  | ident a b iha ihb => simp only [rename, eval, iha, ihb]

theorem eval_subst {α : Ty} (t : Ty2.Term K Γ α) (σ : Ty2.Substitution K Γ Δ) (g : Env E W Δ) :
    (t.subst σ).eval I g = t.eval I fun α x ↦ (σ α x).eval I g := by
  induction t generalizing Δ with
  | const c => rfl
  | var x => rfl
  | lam b ih =>
    funext x
    simp only [subst, eval, ih]
    congr 1
    funext α y
    cases y with
    | zero => rfl
    | succ y => exact eval_rename I _ _ _
  | app f a ihf iha => simp only [subst, eval, ihf, iha]
  | ident a b iha ihb => simp only [subst, eval, iha, ihb]

-- λ-conversion, AS4 of Ty₂ (p. 60)
theorem eval_beta {α β : Ty} (b : Ty2.Term K (α :: Γ) β) (a : Ty2.Term K Γ α) (g : Env E W Γ) :
    (Ty2.Term.app (.lam b) a).eval I g = (b.subst (.single a)).eval I g := by
  rw [eval_subst]
  refine congrArg (b.eval I) ?_
  funext α y
  cases y <;> rfl

/-- A variable occurs free in a term. -/
def Occurs : {Γ : List Ty} → {α β : Ty} → Var Γ β → Ty2.Term K Γ α → Prop
  | _, _, _, _, .const _ => False
  | _, _, _, x, .var y => x.index = y.index
  | _, _, _, x, .lam b => Occurs (.succ x) b
  | _, _, _, x, .app f a => Occurs x f ∨ Occurs x a
  | _, _, _, x, .ident a b => Occurs x a ∨ Occurs x b

end Ty2.Term

/-! ### IL -/

/-- The terms of IL over the constants `K` in a context: variables, constants, application,
abstraction, identity, the intension `^A` of a term and the value `ˇA` at the current index of an
intension (p. 11). -/
inductive IL.Term (K : Ty → Type u) : List Ty → Ty → Type u
  | var {Γ : List Ty} {α : Ty} (x : Var Γ α) : IL.Term K Γ α
  | const {Γ : List Ty} {α : Ty} (c : K α) : IL.Term K Γ α
  | app {Γ : List Ty} {α β : Ty} (f : IL.Term K Γ (α ⇒ β)) (a : IL.Term K Γ α) : IL.Term K Γ β
  | lam {Γ : List Ty} {α β : Ty} (b : IL.Term K (α :: Γ) β) : IL.Term K Γ (α ⇒ β)
  | ident {Γ : List Ty} {α : Ty} (a b : IL.Term K Γ α) : IL.Term K Γ .t
  | up {Γ : List Ty} {α : Ty} (a : IL.Term K Γ α) : IL.Term K Γ (.intens α)
  | down {Γ : List Ty} {α : Ty} (a : IL.Term K Γ (.intens α)) : IL.Term K Γ α

namespace IL.Term

/-- The value of a term at the index `i` under the assignment `g`, given the meaning `m` of the
constants, a function from indices (p. 13): a constant denotes its meaning at `i`, identity is
equality, `^A` denotes the function from each index to the value of `A` there, and `ˇA` the value
of `A` at `i` applied to `i`. -/
noncomputable def value (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α) :
    {Γ : List Ty} → {α : Ty} → IL.Term K Γ α → Env E W Γ → W → Ty.Domain E W α
  | _, _, .var x, g, _ => g _ x
  | _, _, .const c, _, i => m c i
  | _, _, .app f a, g, i => f.value m g i (a.value m g i)
  | _, _, .lam b, g, i => fun x ↦ b.value m (g.cons x) i
  | _, _, .ident a b, g, i => a.value m g i = b.value m g i
  | _, _, .up a, g, _ => fun j ↦ a.value m g j
  | _, _, .down a, g, i => a.value m g i i

/-- The term with its variables renamed. -/
def rename : {Γ Δ : List Ty} → {α : Ty} → IL.Term K Γ α → Renaming Γ Δ → IL.Term K Δ α
  | _, _, _, .var x, ρ => .var (ρ _ x)
  | _, _, _, .const c, _ => .const c
  | _, _, _, .app f a, ρ => .app (f.rename ρ) (a.rename ρ)
  | _, _, _, .lam b, ρ => .lam (b.rename (ρ.lift _))
  | _, _, _, .ident a b, ρ => .ident (a.rename ρ) (b.rename ρ)
  | _, _, _, .up a, ρ => .up (a.rename ρ)
  | _, _, _, .down a, ρ => .down (a.rename ρ)

end IL.Term

/-- A substitution: a term over `Δ` for each variable of `Γ`. -/
abbrev IL.Substitution (K : Ty → Type u) (Γ Δ : List Ty) : Type u :=
  ∀ α, Var Γ α → IL.Term K Δ α

/-- The substitution under a binder: the bound variable stays. -/
def IL.Substitution.lift (σ : IL.Substitution K Γ Δ) (β : Ty) : IL.Substitution K (β :: Γ) (β :: Δ)
  | _, .zero => .var .zero
  | _, .succ x => (σ _ x).rename fun _ ↦ .succ

/-- The substitution of `a` for the newest variable. -/
def IL.Substitution.single {β : Ty} (a : IL.Term K Γ β) : IL.Substitution K (β :: Γ) Γ
  | _, .zero => a
  | _, .succ x => .var x

namespace IL.Term

/-- The term with each variable replaced by its term under `σ`. -/
def subst : {Γ Δ : List Ty} → {α : Ty} → IL.Term K Γ α → IL.Substitution K Γ Δ → IL.Term K Δ α
  | _, _, _, .var x, σ => σ _ x
  | _, _, _, .const c, _ => .const c
  | _, _, _, .app f a, σ => .app (f.subst σ) (a.subst σ)
  | _, _, _, .lam b, σ => .lam (b.subst (σ.lift _))
  | _, _, _, .ident a b, σ => .ident (a.subst σ) (b.subst σ)
  | _, _, _, .up a, σ => .up (a.subst σ)
  | _, _, _, .down a, σ => .down (a.subst σ)

/-- A variable occurs free in a term. -/
def Occurs : {Γ : List Ty} → {α β : Ty} → Var Γ β → IL.Term K Γ α → Prop
  | _, _, _, x, .var y => x.index = y.index
  | _, _, _, _, .const _ => False
  | _, _, _, x, .app f a => Occurs x f ∨ Occurs x a
  | _, _, _, x, .lam b => Occurs (.succ x) b
  | _, _, _, x, .ident a b => Occurs x a ∨ Occurs x b
  | _, _, _, x, .up a => Occurs x a
  | _, _, _, x, .down a => Occurs x a

/-- A variable occurs free within the scope of `^` in a term. -/
def InUp : {Γ : List Ty} → {α β : Ty} → Var Γ β → IL.Term K Γ α → Prop
  | _, _, _, _, .var _ | _, _, _, _, .const _ => False
  | _, _, _, x, .app f a => InUp x f ∨ InUp x a
  | _, _, _, x, .lam b => InUp (.succ x) b
  | _, _, _, x, .ident a b => InUp x a ∨ InUp x b
  | _, _, _, x, .up a => Occurs x a
  | _, _, _, x, .down a => InUp x a

/-- The modally closed terms, the smallest class holding the variables and every `^A`, and closed
under application, identity and abstraction (p. 14). -/
def ModallyClosed : {Γ : List Ty} → {α : Ty} → IL.Term K Γ α → Prop
  | _, _, .var _ | _, _, .up _ => True
  | _, _, .const _ | _, _, .down _ => False
  | _, _, .app f a => f.ModallyClosed ∧ a.ModallyClosed
  | _, _, .lam b => b.ModallyClosed
  | _, _, .ident a b => a.ModallyClosed ∧ b.ModallyClosed

variable (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α)

theorem InUp.occurs {α β : Ty} {x : Var Γ β} {A : IL.Term K Γ α} (h : A.InUp x) :
    A.Occurs x := by
  induction A with
  | var y => exact h.elim
  | const c => exact h.elim
  | app f a ihf iha => exact h.imp ihf iha
  | lam b ih => exact ih h
  | ident a b iha ihb => exact h.imp iha ihb
  | up a _ => exact h
  | down a ih => exact ih h

theorem value_congr {α : Ty} (A : IL.Term K Γ α) {g g' : Env E W Γ}
    (h : ∀ β (x : Var Γ β), A.Occurs x → g β x = g' β x) (i : W) :
    A.value m g i = A.value m g' i := by
  induction A generalizing i with
  | var y => exact h _ y rfl
  | const c => rfl
  | app f a ihf iha =>
    simp only [value, ihf (fun β x hx ↦ h β x (.inl hx)), iha (fun β x hx ↦ h β x (.inr hx))]
  | lam b ih =>
    funext v
    refine ih (fun β x hx ↦ ?_) i
    cases x with
    | zero => rfl
    | succ x => exact h β x hx
  | ident a b iha ihb =>
    simp only [value, iha (fun β x hx ↦ h β x (.inl hx)), ihb (fun β x hx ↦ h β x (.inr hx))]
  | up a ih => funext j; exact ih h j
  | down a ih => simp only [value, ih h]

theorem value_rename {α : Ty} (A : IL.Term K Γ α) (ρ : Renaming Γ Δ) (g : Env E W Δ) (i : W) :
    (A.rename ρ).value m g i = A.value m (fun α x ↦ g α (ρ α x)) i := by
  induction A generalizing Δ i with
  | var x => rfl
  | const c => rfl
  | app f a ihf iha => simp only [rename, value, ihf, iha]
  | lam b ih => funext x; simp only [rename, value, ih, Env.cons_lift]
  | ident a b iha ihb => simp only [rename, value, iha, ihb]
  | up a ih => funext j; exact ih ρ g j
  | down a ih => simp only [rename, value, ih]

/-- The intension of a term under an assignment: the function from each index to the value of the
term there (p. 13). -/
noncomputable def intension {α : Ty} (A : IL.Term K Γ α) (g : Env E W Γ) : W → Ty.Domain E W α :=
  fun i ↦ A.value m g i

-- p. 14: the value of a modally closed term is independent of the index
theorem ModallyClosed.isRigid_intension {α : Ty} {A : IL.Term K Γ α} (h : A.ModallyClosed)
    (g : Env E W Γ) : IsRigid (A.intension m g) := by
  intro i j
  simp only [intension]
  induction A with
  | var x => rfl
  | const c => exact h.elim
  | app f a ihf iha => simp only [value, ihf h.1, iha h.2]
  | lam b ih => funext x; exact ih h _
  | ident a b iha ihb => simp only [value, iha h.1, ihb h.2]
  | up a _ => rfl
  | down a _ => exact h.elim

/-- The substitution lemma of IL: a substituted term has the value of the original at the values
of the replacements, where the replacement for each variable free in a scope of `^` is rigid. -/
theorem value_subst {α : Ty} (A : IL.Term K Γ α) (σ : IL.Substitution K Γ Δ)
    (h : ∀ β (x : Var Γ β), A.InUp x → ∀ g : Env E W Δ, IsRigid ((σ β x).intension m g))
    (g : Env E W Δ) (i : W) :
    (A.subst σ).value m g i = A.value m (fun β x ↦ (σ β x).value m g i) i := by
  induction A generalizing Δ i with
  | var x => rfl
  | const c => rfl
  | app f a ihf iha =>
    simp only [subst, value, ihf σ (fun β x hx ↦ h β x (.inl hx)),
      iha σ (fun β x hx ↦ h β x (.inr hx))]
  | lam b ih =>
    funext v
    refine (ih (σ.lift _) (fun β x hx g' ↦ ?_) (g.cons v) i).trans ?_
    · cases x with
      | zero => exact fun _ _ ↦ rfl
      | succ x =>
        intro j k
        simp only [intension, IL.Substitution.lift, value_rename]
        exact h β x hx _ j k
    · refine congrArg (fun e ↦ b.value m e i) ?_
      funext β x
      cases x with
      | zero => rfl
      | succ x => exact value_rename m _ _ _ _
  | ident a b iha ihb =>
    simp only [subst, value, iha σ (fun β x hx ↦ h β x (.inl hx)),
      ihb σ (fun β x hx ↦ h β x (.inr hx))]
  | up a ih =>
    funext j
    refine (ih σ (fun β x hx ↦ h β x hx.occurs) g j).trans ?_
    exact value_congr m a (fun β x hx ↦ h β x hx g j i) j
  | down a ih => simp only [subst, value, ih σ h]

/-- AS4 of IL (p. 19): λ-conversion, where no free occurrence of the variable lies within the scope
of `^` or the argument is modally closed. -/
theorem value_app_lam {α β : Ty} (A : IL.Term K (β :: Γ) α) (B : IL.Term K Γ β)
    (h : ¬ A.InUp .zero ∨ B.ModallyClosed) (g : Env E W Γ) (i : W) :
    (IL.Term.app (.lam A) B).value m g i = (A.subst (.single B)).value m g i := by
  rw [value_subst m A _ (fun β x hx g' ↦ ?_)]
  · refine congrArg (fun e ↦ A.value m e i) ?_
    funext β x
    cases x <;> rfl
  · cases x with
    | zero => exact (h.resolve_left (not_not_intro hx)).isRigid_intension m g'
    | succ x => exact fun _ _ ↦ rfl

end IL.Term

-- p. 14: `ˇ^A` always has the value of `A`
theorem IL.Term.value_down_up (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α) {α : Ty}
    (A : IL.Term K Γ α) (g : Env E W Γ) (i : W) :
    (IL.Term.down (.up A)).value m g i = A.value m g i :=
  rfl

/-- The constant of the model for `^ˇA`: an individual concept. -/
inductive Concept : Ty → Type
  | c : Concept (.intens .e)

-- p. 14: `^ˇA` need not have the value of `A`, here for a concept whose meaning at each index is
-- the concept constant at that index
theorem IL.Term.value_up_down_ne :
    (IL.Term.up (.down (.const Concept.c)) : IL.Term Concept [] _).value (E := Bool) (W := Bool)
        (fun | .c => fun i _ ↦ i) (fun _ x ↦ nomatch x) true ≠
      (IL.Term.const Concept.c : IL.Term Concept [] _).value (fun | .c => fun i _ ↦ i)
        (fun _ x ↦ nomatch x) true := by
  intro h
  simpa [IL.Term.value] using congrFun h false

-- unrestricted, the law fails: `(λx. ^x)(ˇc)` differs from `^ˇc` where `ˇc` is not rigid
theorem IL.Term.value_app_lam_ne :
    (IL.Term.app (.lam (.up (.var .zero))) (.down (.const Concept.c)) :
        IL.Term Concept [] _).value (E := Bool) (W := Bool) (fun | .c => fun i _ ↦ i)
        (fun _ x ↦ nomatch x) true ≠
      ((IL.Term.up (.var .zero) : IL.Term Concept [.e] _).subst
        (.single (.down (.const Concept.c)))).value (fun | .c => fun i _ ↦ i)
        (fun _ x ↦ nomatch x) true := by
  intro h
  simpa [IL.Term.value, IL.Term.subst, IL.Substitution.single, Env.cons] using
    congrFun h false

/-! ### The translation -/

/-- The constants of Ty₂ the translation introduces: for each constant of IL of type `α`, a
constant of type `⟨s,α⟩` naming its intension (p. 61). -/
inductive Constant (K : Ty → Type u) : Ty → Type u
  | intension {α : Ty} (c : K α) : Constant K (.intens α)

/-- The interpretation of the constants of Ty₂: a constant's intension is the meaning `m` gives the
constant of IL. -/
def Constant.interp (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α) :
    ∀ {α : Ty}, Constant K α → Ty.Domain E W α
  | _, .intension c => m c

/-- The translate of a term of IL into Ty₂ (p. 61), its variables renamed by `ρ`, with `i` the
index variable: a constant is its intension applied to `i`, application, abstraction and identity
keep their shape, `^A` is the abstraction of the translate of `A` with the bound variable for its
index variable, and `ˇA` the application of the translate of `A` to `i`. -/
def IL.Term.toTy2 : {Γ Δ : List Ty} → {α : Ty} → IL.Term K Γ α → Renaming Γ Δ → Var Δ .s →
    Ty2.Term (Constant K) Δ α
  | _, _, _, .var x, ρ, _ => .var (ρ _ x)
  | _, _, _, .const c, _, i => .app (.const (.intension c)) (.var i)
  | _, _, _, .app f a, ρ, i => .app (f.toTy2 ρ i) (a.toTy2 ρ i)
  | _, _, _, .lam b, ρ, i => .lam (b.toTy2 (ρ.lift _) (.succ i))
  | _, _, _, .ident a b, ρ, i => .ident (a.toTy2 ρ i) (b.toTy2 ρ i)
  | _, _, _, .up a, ρ, _ => .lam (a.toTy2 (fun _ x ↦ .succ (ρ _ x)) .zero)
  | _, _, _, .down a, ρ, i => .app (a.toTy2 ρ i) (.var i)

/-- Gallin's Lemma 8.2.1, that the translation preserves the semantics: under any assignment, the
translate denotes the value of the term at the index the assignment gives the index variable. -/
theorem eval_toTy2 (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α) {α : Ty} (A : IL.Term K Γ α)
    (ρ : Renaming Γ Δ) (i : Var Δ .s) (g : Env E W Δ) :
    (A.toTy2 ρ i).eval (Constant.interp m) g = A.value m (fun α x ↦ g α (ρ α x)) (g _ i) := by
  induction A generalizing Δ with
  | var x => rfl
  | const c => rfl
  | app f a ihf iha => simp only [IL.Term.toTy2, Ty2.Term.eval, ihf, iha]; rfl
  | lam b ih =>
    funext x
    simp only [IL.Term.toTy2, Ty2.Term.eval, ih, Env.cons_lift]
    rfl
  | ident a b iha ihb => simp only [IL.Term.toTy2, Ty2.Term.eval, iha, ihb]; rfl
  | up a ih => funext j; simp only [IL.Term.toTy2, Ty2.Term.eval, ih]; rfl
  | down a ih => simp only [IL.Term.toTy2, Ty2.Term.eval, ih]; rfl

-- the variables of a translate are the index variable and the renamed variables of the term
theorem occurs_toTy2 {α β : Ty} (A : IL.Term K Γ α) (ρ : Renaming Γ Δ) (i : Var Δ .s) (y : Var Δ β)
    (h : (A.toTy2 ρ i).Occurs y) :
    y.index = i.index ∨ ∃ γ, ∃ x : Var Γ γ, y.index = (ρ γ x).index := by
  induction A generalizing Δ β with
  | var x => exact .inr ⟨_, x, h⟩
  | const c => exact .inl (h.resolve_left id)
  | app f a ihf iha => exact h.elim (ihf ρ i y) (iha ρ i y)
  | lam b ih =>
    obtain h | ⟨γ, x, h⟩ := ih _ _ _ h
    · exact .inl (Nat.succ.inj h)
    · cases x with
      | zero => cases h
      | succ x => exact .inr ⟨γ, x, Nat.succ.inj h⟩
  | ident a b iha ihb => exact h.elim (iha ρ i y) (ihb ρ i y)
  | up a ih =>
    obtain h | ⟨γ, x, h⟩ := ih _ _ _ h
    · cases h
    · exact .inr ⟨γ, x, Nat.succ.inj h⟩
  | down a ih => exact h.elim (ih ρ i y) .inl

/-- The translate of a term: the index variable is the newest, and the variables of the term keep
their order. -/
abbrev IL.Term.translate {α : Ty} (A : IL.Term K Γ α) : Ty2.Term (Constant K) (.s :: Γ) α :=
  A.toTy2 (fun _ ↦ .succ) .zero

-- p. 61, clauses (ii), (iii) and (vi): `A(^B)` goes to `A*(λxₛ B*)`
example (f : K (.intens .t ⇒ .t)) (p : K .t) :
    (IL.Term.app (.const f) (.up (.const p)) : IL.Term K Γ .t).translate =
      .app (.app (.const (.intension f)) (.var .zero))
        (.lam (.app (.const (.intension p)) (.var .zero))) :=
  rfl

theorem eval_translate (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α) {α : Ty} (A : IL.Term K Γ α)
    (g : Env E W Γ) (i : W) :
    A.translate.eval (Constant.interp m) (g.cons i) = A.value m g i :=
  eval_toTy2 m A _ _ _

/-! ### Satisfiability, consequence and validity -/

/-- A set of formulas of Ty₂ is satisfiable when some standard model and assignment make each of
them true (p. 60). -/
def Ty2.Satisfiable (S : Set (Ty2.Term K Γ .t)) : Prop :=
  ∃ (E W : Type) (_ : Nonempty E) (_ : Nonempty W) (I : ∀ {α : Ty}, K α → Ty.Domain E W α)
    (g : Env E W Γ), ∀ B ∈ S, B.eval I g

/-- A formula of Ty₂ is a semantical consequence of a set of formulas when it is true in every
standard model under every assignment that makes each of them true (p. 60). -/
def Ty2.Entails (S : Set (Ty2.Term K Γ .t)) (A : Ty2.Term K Γ .t) : Prop :=
  ∀ (E W : Type) [Nonempty E] [Nonempty W] (I : ∀ {α : Ty}, K α → Ty.Domain E W α)
    (g : Env E W Γ), (∀ B ∈ S, B.eval I g) → A.eval I g

/-- A formula of Ty₂ is valid when it is a semantical consequence of the empty set. -/
def Ty2.Valid (A : Ty2.Term K Γ .t) : Prop := Ty2.Entails ∅ A

/-- A set of formulas of IL is satisfiable when some model, index and assignment make each of them
true (p. 15). -/
def IL.Satisfiable (S : Set (IL.Term K Γ .t)) : Prop :=
  ∃ (E W : Type) (_ : Nonempty E) (_ : Nonempty W) (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α)
    (g : Env E W Γ) (i : W), ∀ B ∈ S, B.value m g i

/-- A formula of IL is a semantical consequence of a set of formulas when it is true in every
model at every index under every assignment that make each of them true (p. 15). -/
def IL.Entails (S : Set (IL.Term K Γ .t)) (A : IL.Term K Γ .t) : Prop :=
  ∀ (E W : Type) [Nonempty E] [Nonempty W] (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α)
    (g : Env E W Γ) (i : W), (∀ B ∈ S, B.value m g i) → A.value m g i

/-- A formula of IL is valid when it is a semantical consequence of the empty set (p. 15). -/
def IL.Valid (A : IL.Term K Γ .t) : Prop := IL.Entails ∅ A

/-- The interpretations of the constants of the translates are the meanings of the constants of
IL. -/
def Constant.interpEquiv : (∀ {α : Ty}, K α → W → Ty.Domain E W α) ≃
    (∀ {α : Ty}, Constant K α → Ty.Domain E W α) where
  toFun m := Constant.interp m
  invFun I := fun c ↦ I (.intension c)
  left_inv _ := rfl
  right_inv I := by funext α c; cases c; rfl

/-- The translates of a set of formulas. -/
abbrev translates (S : Set (IL.Term K Γ .t)) : Set (Ty2.Term (Constant K) (.s :: Γ) .t) :=
  (fun B ↦ B.translate) '' S

/-- Gallin's Theorem 8.2 (iii): a set of formulas is satisfiable in IL exactly when its translates
are satisfiable in Ty₂. -/
theorem satisfiable_iff (S : Set (IL.Term K Γ .t)) :
    IL.Satisfiable S ↔ Ty2.Satisfiable (translates S) := by
  constructor
  · rintro ⟨E, W, hE, hW, m, g, i, h⟩
    exact ⟨E, W, hE, hW, Constant.interp m, g.cons i,
      Set.forall_mem_image.2 fun B hB ↦ (eval_translate m B g i).mpr (h B hB)⟩
  · rintro ⟨E, W, hE, hW, I, g, h⟩
    obtain ⟨m, rfl⟩ := Constant.interpEquiv.surjective @I
    exact ⟨E, W, hE, hW, m, _, g _ .zero, fun B hB ↦
      (eval_toTy2 m B _ _ g).mp (h _ ⟨B, hB, rfl⟩)⟩

-- Theorem 8.2 (ii)
theorem entails_iff (S : Set (IL.Term K Γ .t)) (A : IL.Term K Γ .t) :
    IL.Entails S A ↔ Ty2.Entails (translates S) A.translate := by
  refine ⟨fun h E W _ _ I g hS ↦ ?_, fun h E W _ _ m g i hS ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Constant.interpEquiv.surjective @I
    exact (eval_toTy2 m A _ _ g).mpr
      (h E W m _ _ fun B hB ↦ (eval_toTy2 m B _ _ g).mp (hS _ ⟨B, hB, rfl⟩))
  · exact (eval_translate m A g i).mp (h E W (Constant.interp m) (g.cons i)
      (Set.forall_mem_image.2 fun B hB ↦ (eval_translate m B g i).mpr (hS B hB)))

-- Theorem 8.2 (i)
theorem valid_iff (A : IL.Term K Γ .t) : IL.Valid A ↔ Ty2.Valid A.translate := by
  rw [IL.Valid, entails_iff, translates, Set.image_empty, Ty2.Valid]

/-! ### Modal closure -/

/-- A term is modally closed exactly when its translate does not read the index variable. -/
theorem modallyClosed_iff {α : Ty} (A : IL.Term K Γ α) (ρ : Renaming Γ Δ) (i : Var Δ .s)
    (hρ : ∀ β (x : Var Γ β), (ρ β x).index ≠ i.index) :
    A.ModallyClosed ↔ ¬ (A.toTy2 ρ i).Occurs i := by
  induction A generalizing Δ with
  | var x => exact iff_of_true trivial fun h ↦ hρ _ x h.symm
  | const c => exact iff_of_false id fun h ↦ h (.inr rfl)
  | app f a ihf iha =>
    simp only [IL.Term.ModallyClosed, IL.Term.toTy2, Ty2.Term.Occurs, ihf ρ i hρ, iha ρ i hρ,
      not_or]
  | lam b ih =>
    refine ih _ _ fun β x h ↦ ?_
    cases x with
    | zero => cases h
    | succ x => exact hρ β x (Nat.succ.inj h)
  | ident a b iha ihb =>
    simp only [IL.Term.ModallyClosed, IL.Term.toTy2, Ty2.Term.Occurs, iha ρ i hρ, ihb ρ i hρ,
      not_or]
  | up a ih =>
    refine iff_of_true trivial fun h ↦ ?_
    obtain h | ⟨γ, x, h⟩ := occurs_toTy2 a _ _ _ h
    · cases h
    · exact hρ γ x (Nat.succ.inj h).symm
  | down a ih => exact iff_of_false id fun h ↦ h (.inr rfl)

end Gallin1975
