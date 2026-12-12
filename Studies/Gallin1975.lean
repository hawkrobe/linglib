module

public import Linglib.Core.ModelTheory.ManySorted.Binding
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

Ty₂ and IL are many-sorted languages whose abstraction binds a variable, over the types as sorts,
and their terms are the terms of such a language over the constants: a term is a term in a
context, and substitution captures no variable, so the condition of the book's λ-conversion that
the argument be free for the variable has nothing to exclude. The model of IL is a structure on
intensions, the functions from indices, in which an abstract is given only rigid values of its
variable; the value of a term at an index is its intension there, its variables rigid. The
translation takes the variable that is to be the index variable, which under `^` is the variable
the abstraction binds.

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

open Interpreter ManySorted.Binding

universe u

/-- The types of Ty₂ (p. 58): individuals, truth values, indices and functions. -/
abbrev Ty := Interpreter.Ty Base

/-- The domain of a type in the standard frame based on individuals `E` and indices `W`
(p. 59). -/
abbrev Ty.Domain (E W : Type) (α : Ty) : Type := α.Dom (Domains.Dom { entity := E, world := W })

variable {K : Ty → Type u} {E W : Type} {Γ Δ : List Ty}

/-! ### Ty₂ -/

/-- The symbols of Ty₂ (p. 59): abstraction, which binds a variable of its body, application and
identity. -/
inductive Ty2.Sym : Signature Ty → Ty → Type
  /-- Abstraction over a variable of type `α` in a body of type `β`. -/
  | lam (α β : Ty) : Sym (.bind α (.of β)) (α ⇒ β)
  /-- Application of a function to an argument. -/
  | app (α β : Ty) : Sym (.prod (.of (α ⇒ β)) (.of α)) β
  /-- Identity of two terms of one type. -/
  | ident (α : Ty) : Sym (.prod (.of α) (.of α)) .t

/-- The language of Ty₂. Its terms are over constants, which are leaves, in a context. -/
abbrev Ty2 : Language Ty := ⟨Ty2.Sym⟩

/-- An abstraction. -/
abbrev Ty2.lam {α β : Ty} (b : Ty2.Term K (α :: Γ) (.of β)) : Ty2.Term K Γ (.of (α ⇒ β)) :=
  .func (.lam α β) (.bind b)

/-- An application. -/
abbrev Ty2.app {α β : Ty} (f : Ty2.Term K Γ (.of (α ⇒ β))) (a : Ty2.Term K Γ (.of α)) :
    Ty2.Term K Γ (.of β) :=
  .func (.app α β) (.prod f a)

/-- An identity. -/
abbrev Ty2.ident {α : Ty} (a b : Ty2.Term K Γ (.of α)) : Ty2.Term K Γ (.of .t) :=
  .func (.ident α) (.prod a b)

/-- The standard model of Ty₂ based on individuals `E` and indices `W` (pp. 59-60): an abstract is
the function its body is of the value of its variable, and identity is equality. -/
def Ty2.std (E W : Type) : Ty2.Structure (Ty.Domain E W) where
  funMap
    | .lam _ _, F => F
    | .app _ _, p => p.1 p.2
    | .ident _, p => p.1 = p.2

/-- The value of a term in a standard model, under an interpretation of the constants and an
assignment (pp. 59-60). -/
abbrev Ty2.eval (I : ∀ {α : Ty}, K α → Ty.Domain E W α) {σ : Signature Ty} (t : Ty2.Term K Γ σ)
    (g : Env (Ty.Domain E W) Γ) : σ.Interpret (Ty.Domain E W) :=
  t.realize (Ty2.std E W) (fun _ c ↦ I c) g

-- λ-conversion, AS4 of Ty₂ (p. 60)
theorem Ty2.eval_beta (I : ∀ {α : Ty}, K α → Ty.Domain E W α) {α β : Ty}
    (b : Ty2.Term K (α :: Γ) (.of β)) (a : Ty2.Term K Γ (.of α)) (g : Env (Ty.Domain E W) Γ) :
    Ty2.eval I (Ty2.app (Ty2.lam b) a) g =
      Ty2.eval I (b.subst (.single a)) g :=
  (Language.Term.realize_subst_single _ _ b a g).symm

/-! ### IL -/

/-- The symbols of IL (p. 11): abstraction, application, identity, the intension `^A` of a term
and the value `ˇA` at the current index of an intension. -/
inductive IL.Sym : Signature Ty → Ty → Type
  /-- Abstraction over a variable of type `α` in a body of type `β`. -/
  | lam (α β : Ty) : Sym (.bind α (.of β)) (α ⇒ β)
  /-- Application of a function to an argument. -/
  | app (α β : Ty) : Sym (.prod (.of (α ⇒ β)) (.of α)) β
  /-- Identity of two terms of one type. -/
  | ident (α : Ty) : Sym (.prod (.of α) (.of α)) .t
  /-- The intension `^A` of a term. -/
  | up (α : Ty) : Sym (.of α) (.intens α)
  /-- The value `ˇA` at the current index of an intension. -/
  | down (α : Ty) : Sym (.of (.intens α)) α

/-- The language of IL. Its terms are over constants, which are leaves, in a context. -/
abbrev IL : Language Ty := ⟨IL.Sym⟩

/-- An abstraction. -/
abbrev IL.lam {α β : Ty} (b : IL.Term K (α :: Γ) (.of β)) : IL.Term K Γ (.of (α ⇒ β)) :=
  .func (.lam α β) (.bind b)

/-- An application. -/
abbrev IL.app {α β : Ty} (f : IL.Term K Γ (.of (α ⇒ β))) (a : IL.Term K Γ (.of α)) :
    IL.Term K Γ (.of β) :=
  .func (.app α β) (.prod f a)

/-- The intension `^A`. -/
abbrev IL.up {α : Ty} (a : IL.Term K Γ (.of α)) : IL.Term K Γ (.of (.intens α)) :=
  .func (.up α) a

/-- The value `ˇA` at the current index. -/
abbrev IL.down {α : Ty} (a : IL.Term K Γ (.of (.intens α))) : IL.Term K Γ (.of α) :=
  .func (.down α) a

/-- The intensions of a type: the functions from indices. -/
abbrev Ty.Intension (E W : Type) (α : Ty) : Type := W → Ty.Domain E W α

/-- The arguments of a shape at an index, where a bound variable is given a rigid value. -/
def atIndex : {σ : Signature Ty} → σ.Interpret (Ty.Intension E W) → W → σ.Interpret (Ty.Domain E W)
  | .nil, _, _ => PUnit.unit
  | .of _, f, i => f i
  | .prod _ _, p, i => (atIndex p.1 i, atIndex p.2 i)
  | .bind _ _, F, i => fun x ↦ atIndex (F fun _ ↦ x) i

/-- The model of IL on intensions (p. 13): an abstract is at each index the function its body is of
a rigid value of its variable, application and identity are at one index, `^A` has at every
index the intension of `A`, and `ˇA` has at an index the value there of what `A` has there. -/
def IL.std (E W : Type) : IL.Structure (Ty.Intension E W) where
  funMap
    | .lam _ _, F => fun i ↦ atIndex (σ := .bind _ (.of _)) F i
    | .app _ _, p => fun i ↦ p.1 i (p.2 i)
    | .ident _, p => fun i ↦ p.1 i = p.2 i
    | .up _, a => fun _ ↦ a
    | .down _, a => fun i ↦ a i i

/-- The assignment of intensions that gives each variable its value at every index. -/
def rigid (g : Env (Ty.Domain E W) Γ) : Env (Ty.Intension E W) Γ := fun _ x _ ↦ g _ x

theorem rigid_cons {α : Ty} (x : Ty.Domain E W α) (g : Env (Ty.Domain E W) Γ) :
    rigid (g.cons x) = Env.cons (fun _ ↦ x) (rigid g) := by
  funext β y; cases y <;> rfl

/-- The intension of a term, given the meaning `m` of the constants, a function from indices,
under an assignment of intensions to its variables. -/
abbrev IL.realize (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α) {σ : Signature Ty}
    (A : IL.Term K Γ σ) (e : Env (Ty.Intension E W) Γ) : σ.Interpret (Ty.Intension E W) :=
  A.realize (IL.std E W) (fun _ c ↦ m c) e

/-- The value of a term at the index `i` under the assignment `g`, given the meaning `m` of the
constants (p. 13): the intension of the term at `i`, its variables rigid. -/
def IL.value (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α) {σ : Signature Ty}
    (A : IL.Term K Γ σ) (g : Env (Ty.Domain E W) Γ) (i : W) : σ.Interpret (Ty.Domain E W) :=
  atIndex (IL.realize m A (rigid g)) i

/-- A symbol applied to modally closed arguments is modally closed. -/
def IL.Sym.ModallyClosed : {σ : Signature Ty} → {t : Ty} → IL.Sym σ t → Prop → Prop
  | _, _, .lam _ _, p => p
  | _, _, .app _ _, p => p
  | _, _, .ident _, p => p
  | _, _, .up _, _ => True
  | _, _, .down _, _ => False

/-- The modally closed terms, the smallest class holding the variables and every `^A`, and closed
under application, identity and abstraction (p. 14). -/
def IL.ModallyClosed : {Γ : List Ty} → {σ : Signature Ty} → IL.Term K Γ σ → Prop
  | _, _, .leaf _ => False
  | _, _, .var _ => True
  | _, _, .func f r => f.ModallyClosed (ModallyClosed r)
  | _, _, .prod a b => ModallyClosed a ∧ ModallyClosed b
  | _, _, .nil => True
  | _, _, .bind b => ModallyClosed b

/-- Whether a variable is in a scope of `^` in a symbol applied to arguments, given whether it
occurs in them and whether it is in such a scope in them. -/
def IL.Sym.InUp : {σ : Signature Ty} → {t : Ty} → IL.Sym σ t → Prop → Prop → Prop
  | _, _, .lam _ _, _, p => p
  | _, _, .app _ _, _, p => p
  | _, _, .ident _, _, p => p
  | _, _, .up _, o, _ => o
  | _, _, .down _, _, p => p

/-- A variable occurs free within the scope of `^` in a term. -/
def IL.InUp : {Γ : List Ty} → {σ : Signature Ty} → {β : Ty} → Var Γ β → IL.Term K Γ σ → Prop
  | _, _, _, _, .leaf _ => False
  | _, _, _, _, .var _ => False
  | _, _, _, x, .func f r => f.InUp (r.Occurs x) (InUp x r)
  | _, _, _, x, .prod a b => InUp x a ∨ InUp x b
  | _, _, _, _, .nil => False
  | _, _, _, x, .bind b => InUp (.succ x) b

section

variable (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α)

theorem IL.InUp.occurs {σ : Signature Ty} {β : Ty} {x : Var Γ β} {A : IL.Term K Γ σ}
    (h : IL.InUp x A) : A.Occurs x := by
  induction A with
  | leaf c => exact h.elim
  | var y => exact h.elim
  | func f r ih =>
    cases f with
    | lam α β => exact ih h
    | app α β => exact ih h
    | ident α => exact ih h
    | up α => exact h
    | down α => exact ih h
  | prod a b iha ihb => exact h.imp iha ihb
  | nil => exact h.elim
  | bind b ih => exact ih h

-- the value of a term at an index depends on an assignment of intensions only through its values
-- at the index, where the intension of each variable free in a scope of `^` is rigid
theorem IL.atIndex_realize {σ : Signature Ty} (A : IL.Term K Γ σ) (e : Env (Ty.Intension E W) Γ)
    (h : ∀ β (x : Var Γ β), IL.InUp x A → IsRigid (e β x)) (i : W) :
    atIndex (IL.realize m A e) i = atIndex (IL.realize m A fun β x _ ↦ e β x i) i := by
  induction A with
  | leaf c => rfl
  | var y => rfl
  | nil => rfl
  | prod a b iha ihb =>
    exact Prod.ext (iha e (fun β x hx ↦ h β x (.inl hx))) (ihb e (fun β x hx ↦ h β x (.inr hx)))
  | bind b ih =>
    funext v
    refine (ih (Env.cons (fun _ ↦ v) e) (fun β x hx ↦ ?_)).trans ?_
    · cases x with
      | zero => exact fun _ _ ↦ rfl
      | succ x => exact h β x hx
    · refine congrArg (fun e' ↦ atIndex (IL.realize m b e') i) ?_
      funext β x
      cases x <;> rfl
  | func f r ih =>
    cases f with
    | lam α β => exact ih e h
    | app α β =>
      have := ih e h
      exact congrArg (fun p : Ty.Domain E W (α ⇒ _) × Ty.Domain E W α ↦ p.1 p.2) this
    | ident α =>
      have := ih e h
      exact congrArg (fun p : Ty.Domain E W α × Ty.Domain E W α ↦ (p.1 = p.2 : Prop)) this
    | up α =>
      show IL.realize m r e = IL.realize m r fun β x _ ↦ e β x i
      refine Language.Term.realize_congr _ _ r fun β x hx ↦ ?_
      funext j
      exact h β x hx j i
    | down α =>
      have := ih e h
      exact congrFun this i

-- p. 14: the value of a modally closed term is independent of the index
theorem IL.ModallyClosed.value_eq {σ : Signature Ty} {A : IL.Term K Γ σ}
    (h : IL.ModallyClosed A) (g : Env (Ty.Domain E W) Γ) (i j : W) :
    IL.value m A g i = IL.value m A g j := by
  induction A with
  | leaf c => exact h.elim
  | var y => rfl
  | nil => rfl
  | prod a b iha ihb => exact Prod.ext (iha h.1 g) (ihb h.2 g)
  | bind b ih =>
    funext v
    have := ih h (g.cons v)
    rw [IL.value, IL.value, rigid_cons] at this
    exact this
  | func f r ih =>
    cases f with
    | lam α β => exact ih h g
    | app α β =>
      exact congrArg (fun p : Ty.Domain E W (α ⇒ _) × Ty.Domain E W α ↦ p.1 p.2) (ih h g)
    | ident α =>
      exact congrArg (fun p : Ty.Domain E W α × Ty.Domain E W α ↦ (p.1 = p.2 : Prop)) (ih h g)
    | up α => rfl
    | down α => exact h.elim

theorem IL.ModallyClosed.isRigid_value {α : Ty} {A : IL.Term K Γ (.of α)}
    (h : IL.ModallyClosed A) (g : Env (Ty.Domain E W) Γ) : IsRigid (IL.value m A g) :=
  h.value_eq m g

/-- The substitution lemma of IL: a substituted term has the value of the term at the values of
the substitutes, where the substitute for each variable free in a scope of `^` is rigid. -/
theorem IL.value_subst {σ : Signature Ty} (A : IL.Term K Γ σ) (θ : IL.Substitution K Γ Δ)
    (h : ∀ β (x : Var Γ β), IL.InUp x A →
      ∀ g : Env (Ty.Domain E W) Δ, IsRigid (IL.value m (θ β x) g))
    (g : Env (Ty.Domain E W) Δ) (i : W) :
    IL.value m (A.subst θ) g i = IL.value m A (fun β x ↦ IL.value m (θ β x) g i) i := by
  rw [IL.value, IL.realize, Language.Term.realize_subst]
  exact IL.atIndex_realize m A _ (fun β x hx ↦ h β x hx g) i

/-- AS4 of IL (p. 19): λ-conversion, where no free occurrence of the variable lies within the scope
of `^` or the argument is modally closed. -/
theorem IL.value_app_lam {α β : Ty} (A : IL.Term K (β :: Γ) (.of α)) (B : IL.Term K Γ (.of β))
    (h : ¬ IL.InUp .zero A ∨ IL.ModallyClosed B) (g : Env (Ty.Domain E W) Γ) (i : W) :
    IL.value m (IL.app (IL.lam A) B) g i =
      IL.value m (A.subst (.single B)) g i := by
  rw [IL.value_subst m A _ (fun γ x hx g' ↦ ?_) g i]
  · show atIndex (IL.realize m A (Env.cons (fun _ ↦ IL.value m B g i) (rigid g))) i =
      atIndex (IL.realize m A (rigid _)) i
    rw [← rigid_cons]
    refine congrArg (fun e ↦ atIndex (IL.realize m A (rigid e)) i) ?_
    funext γ x
    cases x <;> rfl
  · cases x with
    | zero => exact fun j k ↦ (h.resolve_left (not_not_intro hx)).value_eq m g' j k
    | succ x => exact fun _ _ ↦ rfl

-- p. 14: `ˇ^A` always has the value of `A`
theorem IL.value_down_up {α : Ty} (A : IL.Term K Γ (.of α)) (g : Env (Ty.Domain E W) Γ) (i : W) :
    IL.value m (IL.down (IL.up A)) g i = IL.value m A g i :=
  rfl

end

/-- The constant of the model for `^ˇA`: an individual concept. -/
inductive Concept : Ty → Type
  /-- The concept. -/
  | c : Concept (.intens .e)

-- p. 14: `^ˇA` need not have the value of `A`, here for a concept whose meaning at each index is
-- the concept constant at that index
theorem IL.value_up_down_ne :
    IL.value (E := Bool) (W := Bool) (K := Concept) (Γ := []) (fun | .c => fun i _ ↦ i)
        (IL.up (IL.down (.leaf Concept.c))) (fun _ x ↦ nomatch x) true ≠
      IL.value (K := Concept) (Γ := []) (fun | .c => fun i _ ↦ i) (.leaf Concept.c)
        (fun _ x ↦ nomatch x) true :=
  fun h ↦ Bool.false_ne_true (congrFun h false)

-- unrestricted, the law fails: `(λx. ^x)(ˇc)` differs from `^ˇc` where `ˇc` is not rigid
theorem IL.value_app_lam_ne :
    IL.value (E := Bool) (W := Bool) (K := Concept) (Γ := []) (fun | .c => fun i _ ↦ i)
        (IL.app (IL.lam (IL.up (.var .zero))) (IL.down (.leaf Concept.c)))
        (fun _ x ↦ nomatch x) true ≠
      IL.value (K := Concept) (Γ := []) (fun | .c => fun i _ ↦ i)
        ((IL.up (K := Concept) (Γ := [.e]) (.var .zero)).subst
          (.single (IL.down (.leaf Concept.c))))
        (fun _ x ↦ nomatch x) true :=
  fun h ↦ Bool.false_ne_true (congrFun h false).symm

/-! ### The translation -/

/-- The constants of Ty₂ the translation introduces: for each constant of IL of type `α`, a
constant of type `⟨s,α⟩` naming its intension (p. 61). -/
inductive Constant (K : Ty → Type u) : Ty → Type u
  /-- The constant naming the intension of `c`. -/
  | intension {α : Ty} (c : K α) : Constant K (.intens α)

/-- The interpretation of the constants of Ty₂: a constant's intension is the meaning `m` gives the
constant of IL. -/
def Constant.interp (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α) :
    ∀ {α : Ty}, Constant K α → Ty.Domain E W α
  | _, .intension c => m c

section

variable (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α)

/-- The translate of a symbol applied to arguments whose translates are given. -/
def transSym {Γ : List Ty} : {σ : Signature Ty} → {t : Ty} → IL.Sym σ t →
    (∀ Δ : List Ty, Renaming Γ Δ → Var Δ .s → Ty2.Term (Constant K) Δ σ) →
    ∀ Δ : List Ty, Renaming Γ Δ → Var Δ .s → Ty2.Term (Constant K) Δ (.of t)
  | _, _, .lam α β, r, _, ρ, i => .func (.lam α β) (r _ ρ i)
  | _, _, .app α β, r, _, ρ, i => .func (.app α β) (r _ ρ i)
  | _, _, .ident α, r, _, ρ, i => .func (.ident α) (r _ ρ i)
  | _, _, .up α, r, _, ρ, _ => .func (.lam .s α) (.bind (r _ (fun _ x ↦ .succ (ρ _ x)) .zero))
  | _, _, .down α, r, _, ρ, i => .func (.app .s α) (.prod (r _ ρ i) (.var i))

/-- The translate of a term of IL into Ty₂ (p. 61), its variables renamed by `ρ`, with `i` the
index variable: a constant is its intension applied to `i`, application, abstraction and identity
keep their shape, `^A` is the abstraction of the translate of `A` with the bound variable for its
index variable, and `ˇA` the application of the translate of `A` to `i`. -/
def toTy2 : {Γ : List Ty} → {σ : Signature Ty} → IL.Term K Γ σ →
    ∀ Δ : List Ty, Renaming Γ Δ → Var Δ .s → Ty2.Term (Constant K) Δ σ
  | _, _, .leaf c, _, _, i => .func (.app .s _) (.prod (.leaf (.intension c)) (.var i))
  | _, _, .var x, _, ρ, _ => .var (ρ _ x)
  | _, _, .nil, _, _, _ => .nil
  | _, _, .prod a b, _, ρ, i => .prod (toTy2 a _ ρ i) (toTy2 b _ ρ i)
  | _, _, .bind b, _, ρ, i => .bind (toTy2 b _ (ρ.lift _) (.succ i))
  | _, _, .func f r, _, ρ, i => transSym f (toTy2 r) _ ρ i

/-- Gallin's Lemma 8.2.1, that the translation preserves the semantics: under any assignment, the
translate denotes the value of the term at the index the assignment gives the index variable. -/
theorem eval_toTy2 {σ : Signature Ty} (A : IL.Term K Γ σ) (ρ : Renaming Γ Δ) (i : Var Δ .s)
    (g : Env (Ty.Domain E W) Δ) :
    Ty2.eval (Constant.interp m) (toTy2 A _ ρ i) g =
      IL.value m A (fun α x ↦ g α (ρ α x)) (g _ i) := by
  induction A generalizing Δ with
  | leaf c => rfl
  | var x => rfl
  | nil => rfl
  | prod a b iha ihb => exact Prod.ext (iha ρ i g) (ihb ρ i g)
  | bind b ih =>
    funext x
    refine (ih (ρ.lift _) (.succ i) (g.cons x)).trans ?_
    rw [IL.value, Env.cons_lift, rigid_cons]
    rfl
  | func f r ih =>
    cases f with
    | lam α β => exact ih ρ i g
    | app α β =>
      simp only [toTy2, transSym, Ty2.eval, Language.Term.realize]
      rw [show Language.Term.realize (Ty2.std E W) _ (toTy2 r Δ ρ i) g = _ from ih ρ i g]; rfl
    | ident α =>
      simp only [toTy2, transSym, Ty2.eval, Language.Term.realize]
      rw [show Language.Term.realize (Ty2.std E W) _ (toTy2 r Δ ρ i) g = _ from ih ρ i g]; rfl
    | up α =>
      funext j
      exact ih (fun _ x ↦ .succ (ρ _ x)) .zero (g.cons j)
    | down α =>
      simp only [toTy2, transSym, Ty2.eval, Language.Term.realize]
      rw [show Language.Term.realize (Ty2.std E W) _ (toTy2 r Δ ρ i) g = _ from ih ρ i g]; rfl

/-- The translate of a term: the index variable is the newest, and the variables of the term keep
their order. -/
abbrev translate {σ : Signature Ty} (A : IL.Term K Γ σ) : Ty2.Term (Constant K) (.s :: Γ) σ :=
  toTy2 A _ (fun _ ↦ .succ) .zero

-- p. 61, clauses (ii), (iii) and (vi): `A(^B)` goes to `A*(λxₛ B*)`
example (f : K (.intens .t ⇒ .t)) (p : K .t) :
    translate (Γ := Γ) (IL.app (.leaf f) (IL.up (.leaf p))) =
      Ty2.app (Ty2.app (.leaf (.intension f)) (.var .zero))
        (Ty2.lam (Ty2.app (.leaf (.intension p)) (.var .zero))) :=
  rfl

theorem eval_translate {σ : Signature Ty} (A : IL.Term K Γ σ) (g : Env (Ty.Domain E W) Γ)
    (i : W) : Ty2.eval (Constant.interp m) (translate A) (g.cons i) = IL.value m A g i :=
  eval_toTy2 m A _ _ _

end

/-! ### Satisfiability, consequence and validity -/

/-- A set of formulas of Ty₂ is satisfiable when some standard model and assignment make each of
them true (p. 60). -/
def Ty2.Satisfiable (S : Set (Ty2.Term K Γ (.of .t))) : Prop :=
  ∃ (E W : Type) (_ : Nonempty E) (_ : Nonempty W) (I : ∀ {α : Ty}, K α → Ty.Domain E W α)
    (g : Env (Ty.Domain E W) Γ), ∀ B ∈ S, Ty2.eval I B g

/-- A formula of Ty₂ is a semantical consequence of a set of formulas when it is true in every
standard model under every assignment that makes each of them true (p. 60). -/
def Ty2.Entails (S : Set (Ty2.Term K Γ (.of .t))) (A : Ty2.Term K Γ (.of .t)) : Prop :=
  ∀ (E W : Type) [Nonempty E] [Nonempty W] (I : ∀ {α : Ty}, K α → Ty.Domain E W α)
    (g : Env (Ty.Domain E W) Γ), (∀ B ∈ S, Ty2.eval I B g) → Ty2.eval I A g

/-- A formula of Ty₂ is valid when it is a semantical consequence of the empty set. -/
def Ty2.Valid (A : Ty2.Term K Γ (.of .t)) : Prop := Ty2.Entails ∅ A

/-- A set of formulas of IL is satisfiable when some model, index and assignment make each of them
true (p. 15). -/
def IL.Satisfiable (S : Set (IL.Term K Γ (.of .t))) : Prop :=
  ∃ (E W : Type) (_ : Nonempty E) (_ : Nonempty W) (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α)
    (g : Env (Ty.Domain E W) Γ) (i : W), ∀ B ∈ S, IL.value m B g i

/-- A formula of IL is a semantical consequence of a set of formulas when it is true in every
model at every index under every assignment that make each of them true (p. 15). -/
def IL.Entails (S : Set (IL.Term K Γ (.of .t))) (A : IL.Term K Γ (.of .t)) : Prop :=
  ∀ (E W : Type) [Nonempty E] [Nonempty W] (m : ∀ {α : Ty}, K α → W → Ty.Domain E W α)
    (g : Env (Ty.Domain E W) Γ) (i : W), (∀ B ∈ S, IL.value m B g i) → IL.value m A g i

/-- A formula of IL is valid when it is a semantical consequence of the empty set (p. 15). -/
def IL.Valid (A : IL.Term K Γ (.of .t)) : Prop := IL.Entails ∅ A

/-- The interpretations of the constants of the translates are the meanings of the constants of
IL. -/
def Constant.interpEquiv : (∀ {α : Ty}, K α → W → Ty.Domain E W α) ≃
    (∀ {α : Ty}, Constant K α → Ty.Domain E W α) where
  toFun m := Constant.interp m
  invFun I := fun c ↦ I (.intension c)
  left_inv _ := rfl
  right_inv I := by funext α c; cases c; rfl

/-- The translates of a set of formulas. -/
abbrev translates (S : Set (IL.Term K Γ (.of .t))) :
    Set (Ty2.Term (Constant K) (.s :: Γ) (.of .t)) :=
  (fun B ↦ translate B) '' S

/-- Gallin's Theorem 8.2 (iii): a set of formulas is satisfiable in IL exactly when its translates
are satisfiable in Ty₂. -/
theorem satisfiable_iff (S : Set (IL.Term K Γ (.of .t))) :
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
theorem entails_iff (S : Set (IL.Term K Γ (.of .t))) (A : IL.Term K Γ (.of .t)) :
    IL.Entails S A ↔ Ty2.Entails (translates S) (translate A) := by
  refine ⟨fun h E W _ _ I g hS ↦ ?_, fun h E W _ _ m g i hS ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Constant.interpEquiv.surjective @I
    exact (eval_toTy2 m A _ _ g).mpr
      (h E W m _ _ fun B hB ↦ (eval_toTy2 m B _ _ g).mp (hS _ ⟨B, hB, rfl⟩))
  · exact (eval_translate m A g i).mp (h E W (Constant.interp m) (g.cons i)
      (Set.forall_mem_image.2 fun B hB ↦ (eval_translate m B g i).mpr (hS B hB)))

-- Theorem 8.2 (i)
theorem valid_iff (A : IL.Term K Γ (.of .t)) : IL.Valid A ↔ Ty2.Valid (translate A) := by
  rw [IL.Valid, entails_iff, translates, Set.image_empty, Ty2.Valid]

/-! ### Modal closure -/

-- the variables of a translate are the index variable and the renamed variables of the term
theorem occurs_toTy2 {σ : Signature Ty} {β : Ty} (A : IL.Term K Γ σ) (ρ : Renaming Γ Δ)
    (i : Var Δ .s) (y : Var Δ β) (h : (toTy2 A _ ρ i).Occurs y) :
    y.index = i.index ∨ ∃ γ, ∃ x : Var Γ γ, y.index = (ρ γ x).index := by
  induction A generalizing Δ β with
  | leaf c => exact .inl (h.resolve_left id)
  | var x => exact .inr ⟨_, x, h⟩
  | nil => exact h.elim
  | prod a b iha ihb => exact h.elim (iha ρ i y) (ihb ρ i y)
  | bind b ih =>
    obtain h | ⟨γ, x, h⟩ := ih _ _ _ h
    · exact .inl (Nat.succ.inj h)
    · cases x with
      | zero => cases h
      | succ x => exact .inr ⟨γ, x, Nat.succ.inj h⟩
  | func f r ih =>
    cases f with
    | lam α β => exact ih ρ i y h
    | app α β => exact ih ρ i y h
    | ident α => exact ih ρ i y h
    | up α =>
      obtain h | ⟨γ, x, h⟩ := ih _ _ _ h
      · cases h
      · exact .inr ⟨γ, x, Nat.succ.inj h⟩
    | down α => exact h.elim (ih ρ i y) .inl

/-- A term is modally closed exactly when its translate does not read the index variable. -/
theorem modallyClosed_iff {σ : Signature Ty} (A : IL.Term K Γ σ) (ρ : Renaming Γ Δ)
    (i : Var Δ .s) (hρ : ∀ β (x : Var Γ β), (ρ β x).index ≠ i.index) :
    IL.ModallyClosed A ↔ ¬ (toTy2 A _ ρ i).Occurs i := by
  induction A generalizing Δ with
  | leaf c => exact iff_of_false id fun h ↦ h (.inr rfl)
  | var x => exact iff_of_true trivial fun h ↦ hρ _ x h.symm
  | nil => exact iff_of_true trivial id
  | prod a b iha ihb => exact (and_congr (iha ρ i hρ) (ihb ρ i hρ)).trans not_or.symm
  | bind b ih =>
    refine ih _ _ fun β x h ↦ ?_
    cases x with
    | zero => cases h
    | succ x => exact hρ β x (Nat.succ.inj h)
  | func f r ih =>
    cases f with
    | lam α β => exact ih ρ i hρ
    | app α β => exact ih ρ i hρ
    | ident α => exact ih ρ i hρ
    | up α =>
      refine iff_of_true trivial fun h ↦ ?_
      obtain h | ⟨γ, x, h⟩ := occurs_toTy2 r _ _ _ h
      · cases h
      · exact hρ γ x (Nat.succ.inj h).symm
    | down α => exact iff_of_false id fun h ↦ h (.inr rfl)

end Gallin1975
