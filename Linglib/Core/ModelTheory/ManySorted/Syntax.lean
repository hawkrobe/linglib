module

public import Linglib.Core.ModelTheory.ManySorted.LanguageMap
public import Mathlib.Logic.Equiv.Defs

/-!
# Terms of a many-sorted language

The terms of a many-sorted language over sorted variables are built from variables and function
symbols, with pairing to assemble the arguments of a symbol. A term has a shape, and a term of one
sort is a term of the shape of that sort. A term of a shape is a tuple of terms, one of the sort
of each argument place: `proj` takes the component at a place and `tuple` assembles a term from
its components.

Terms are substituted for the variables of a term by `subst`. A term over the argument places of
each function symbol of a language, in a second language, turns every term of the first language
into a term of the second by `substFunc`, as in `Mathlib/ModelTheory/Syntax.lean`.

## Main definitions

* `ManySorted.Language.Term`: the terms over sorted variables, by shape.
* `ManySorted.Language.Term.proj`, `ManySorted.Language.Term.tuple`: the component of a term at
  an argument place, and the term with given components.
* `ManySorted.Language.Term.projEquiv`: a term of a shape is a term of one sort for each place.
* `ManySorted.Language.Term.subst`: substitution of terms for variables.
* `ManySorted.Language.Functions.term`: a function symbol as a term over its argument places.
* `ManySorted.Language.Term.substFunc`: substitution of terms for function symbols.
* `ManySorted.Language.LHom.onTerm`: the term of the second language that a term of the first
  is, along a map of languages.

## Main results

* `ManySorted.Language.Term.subst_var`, `ManySorted.Language.Term.subst_subst`: substitution of
  the variables for themselves changes nothing, and two substitutions are one.
* `ManySorted.Language.Term.substFunc_term`: substitution of each function symbol for itself
  changes nothing.

## Implementation notes

A term is indexed by a shape, with constructors for the pair and the empty tuple, where the terms
of `Mathlib/ModelTheory/Syntax.lean` take their arguments as a function on `Fin n`. The function
here would be one on `ManySorted.Signature.Place`, and a term that applies a symbol to two terms
would hold them behind a function, to be matched on only after the function is evaluated. With
the constructors, a binary symbol applied to two terms is a pattern, and `projEquiv` states that
nothing else is added.
-/

@[expose] public section

universe u v w w' w''

namespace ManySorted

variable {S : Type u} {L L' : Language.{u, v} S} {α : S → Type w} {β : S → Type w'}
  {γ : S → Type w''}

/-- The terms of a language over variables `α`, by the shape of what they denote. -/
inductive Language.Term (L : Language.{u, v} S) (α : S → Type w) :
    Signature S → Type (max u v w)
  /-- A variable. -/
  | var {s : S} (x : α s) : Term L α (.of s)
  /-- A function symbol applied to a term of the shape of its arguments. -/
  | func {σ : Signature S} {t : S} (f : L.Functions σ t) (r : Term L α σ) : Term L α (.of t)
  /-- A pair of terms. -/
  | prod {σ τ : Signature S} (a : Term L α σ) (b : Term L α τ) : Term L α (.prod σ τ)
  /-- The empty tuple. -/
  | nil : Term L α .nil

namespace Language.Term

/-! ### Components -/

/-- The component of a term at an argument place of its shape. -/
def proj : {σ : Signature S} → {s : S} → σ.Place s → L.Term α σ → L.Term α (.of s)
  | _, _, .here, t => t
  | _, _, .left p, prod a _ => proj p a
  | _, _, .right p, prod _ b => proj p b

/-- The term of a shape whose component at each argument place is given. -/
def tuple : {σ : Signature S} → (∀ s, σ.Place s → L.Term α (.of s)) → L.Term α σ
  | .nil, _ => nil
  | .of _, f => f _ .here
  | .prod _ _, f => prod (tuple fun _ p ↦ f _ (.left p)) (tuple fun _ p ↦ f _ (.right p))

@[simp] theorem proj_here {s : S} (t : L.Term α (.of s)) : proj .here t = t := rfl

@[simp] theorem proj_left {σ τ : Signature S} {s : S} (p : σ.Place s) (a : L.Term α σ)
    (b : L.Term α τ) : proj (.left p) (prod a b) = proj p a := rfl

@[simp] theorem proj_right {σ τ : Signature S} {s : S} (p : τ.Place s) (a : L.Term α σ)
    (b : L.Term α τ) : proj (.right p) (prod a b) = proj p b := rfl

@[simp] theorem proj_tuple : ∀ {σ : Signature S} {s : S} (p : σ.Place s)
    (f : ∀ s, σ.Place s → L.Term α (.of s)), proj p (tuple f) = f s p
  | _, _, .here, _ => rfl
  | _, _, .left p, _ => proj_tuple p _
  | _, _, .right p, _ => proj_tuple p _

@[simp] theorem tuple_proj : ∀ {σ : Signature S} (t : L.Term α σ), (tuple fun _ p ↦ proj p t) = t
  | .nil, nil => rfl
  | .of _, _ => rfl
  | .prod _ _, prod a b => congrArg₂ prod (tuple_proj a) (tuple_proj b)

/-- A term of a shape is a term of one sort for each argument place of the shape. -/
@[simps] def projEquiv {σ : Signature S} : L.Term α σ ≃ ∀ s, σ.Place s → L.Term α (.of s) where
  toFun t _ p := proj p t
  invFun := tuple
  left_inv := tuple_proj
  right_inv f := funext fun _ ↦ funext fun p ↦ proj_tuple p f

/-! ### Substitution -/

/-- Substitutes the variables in a given term with terms. -/
def subst : {σ : Signature S} → L.Term α σ → (∀ {s : S}, α s → L.Term β (.of s)) → L.Term β σ
  | _, var x, θ => θ x
  | _, func f r, θ => func f (r.subst θ)
  | _, prod a b, θ => prod (a.subst θ) (b.subst θ)
  | _, nil, _ => nil

@[simp] theorem subst_var {σ : Signature S} (t : L.Term α σ) : t.subst var = t := by
  induction t with
  | var x => rfl
  | func f r ih => simp only [subst, ih]
  | prod a b iha ihb => simp only [subst, iha, ihb]
  | nil => rfl

theorem subst_subst {σ : Signature S} (t : L.Term α σ) (θ : ∀ {s : S}, α s → L.Term β (.of s))
    (η : ∀ {s : S}, β s → L.Term γ (.of s)) :
    (t.subst θ).subst η = t.subst fun x ↦ (θ x).subst η := by
  induction t with
  | var x => rfl
  | func f r ih => simp only [subst, ih]
  | prod a b iha ihb => simp only [subst, iha, ihb]
  | nil => rfl

theorem subst_tuple (θ : ∀ {s : S}, α s → L.Term β (.of s)) :
    ∀ {σ : Signature S} (f : ∀ s, σ.Place s → L.Term α (.of s)),
      (tuple f).subst θ = tuple fun s p ↦ (f s p).subst θ
  | .nil, _ => rfl
  | .of _, _ => rfl
  | .prod _ _, _ => congrArg₂ prod (subst_tuple θ _) (subst_tuple θ _)

end Language.Term

/-- The representation of a function symbol as a term, on its argument places as variables. -/
def Language.Functions.term {σ : Signature S} {t : S} (f : L.Functions σ t) :
    L.Term σ.Place (.of t) :=
  .func f (.tuple fun _ ↦ .var)

namespace Language.Term

/-- Substitutes the functions in a given term with expressions. -/
def substFunc : {σ : Signature S} → L.Term α σ →
    (∀ {σ : Signature S} {t : S}, L.Functions σ t → L'.Term σ.Place (.of t)) → L'.Term α σ
  | _, var x, _ => var x
  | _, func f r, c => (c f).subst fun p ↦ proj p (r.substFunc c)
  | _, prod a b, c => prod (a.substFunc c) (b.substFunc c)
  | _, nil, _ => nil

@[simp] theorem substFunc_term {σ : Signature S} (t : L.Term α σ) :
    t.substFunc Functions.term = t := by
  induction t with
  | var x => rfl
  | func f r ih =>
    simp only [substFunc, Functions.term, subst, subst_tuple, ih, tuple_proj]
  | prod a b iha ihb => simp only [substFunc, iha, ihb]
  | nil => rfl

end Language.Term

namespace Language.LHom

variable {L'' : Language.{u, v} S}

/-- Maps a term's symbols along a language map. -/
def onTerm (φ : L →ᴸ L') : {σ : Signature S} → L.Term α σ → L'.Term α σ
  | _, .var x => .var x
  | _, .func f r => .func (φ.onFunction f) (φ.onTerm r)
  | _, .prod a b => .prod (φ.onTerm a) (φ.onTerm b)
  | _, .nil => .nil

@[simp] theorem id_onTerm {σ : Signature S} (t : L.Term α σ) : (LHom.id L).onTerm t = t := by
  induction t with
  | var x => rfl
  | func f r ih => simp only [onTerm, ih, id_onFunction, id_eq]
  | prod a b iha ihb => simp only [onTerm, iha, ihb]
  | nil => rfl

@[simp] theorem comp_onTerm (ψ : L' →ᴸ L'') (φ : L →ᴸ L') {σ : Signature S} (t : L.Term α σ) :
    (ψ ∘ᴸ φ).onTerm t = ψ.onTerm (φ.onTerm t) := by
  induction t with
  | var x => rfl
  | func f r ih => simp only [onTerm, ih, comp_onFunction]
  | prod a b iha ihb => simp only [onTerm, iha, ihb]
  | nil => rfl

end Language.LHom

end ManySorted
