module

public import Linglib.Core.ModelTheory.ManySorted.Syntax

/-!
# Realization of many-sorted terms

A term has a value in a structure, given the values of its variables, and the value of a
substituted term is the value of the term at the values of what was substituted.

## Main definitions

* `ManySorted.Language.Term.realize`: the value of a term in a structure.

## Main results

* `ManySorted.Language.Term.realize_subst`: the value of a substituted term.
* `ManySorted.Language.Term.realize_substFunc`: where each function of one structure is the
  value of a term in another, substitution of those terms for the symbols keeps the value of
  every term.
* `ManySorted.Language.LHom.realize_onTerm`: along an expansion a term keeps its value.
-/

@[expose] public section

universe u v w w' x

namespace ManySorted

variable {S : Type u} {L : Language.{u, v} S} {α : S → Type w} {β : S → Type w'}
  {D : S → Type x}

namespace Language.Term

/-- The value of a term in a structure, given the values of its variables. -/
def realize (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) :
    {σ : Signature S} → L.Term α σ → σ.Interpret D
  | _, var x => ρ x
  | _, func f r => M.funMap f (r.realize M ρ)
  | _, prod a b => (a.realize M ρ, b.realize M ρ)
  | _, nil => PUnit.unit

@[simp] theorem realize_var (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) {s : S} (x : α s) :
    (var x : L.Term α (.of s)).realize M ρ = ρ x := rfl

@[simp] theorem realize_func (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) {σ : Signature S}
    {t : S} (f : L.Functions σ t) (r : L.Term α σ) :
    (func f r).realize M ρ = M.funMap f (r.realize M ρ) := rfl

@[simp] theorem realize_prod (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) {σ τ : Signature S}
    (a : L.Term α σ) (b : L.Term α τ) :
    (prod a b).realize M ρ = (a.realize M ρ, b.realize M ρ) := rfl

@[simp] theorem realize_subst (M : L.Structure D) (ρ : ∀ {s : S}, β s → D s) {σ : Signature S}
    (t : L.Term α σ) (θ : ∀ {s : S}, α s → L.Term β (.of s)) :
    (t.subst θ).realize M ρ = t.realize M fun x ↦ (θ x).realize M ρ := by
  induction t with
  | var x => rfl
  | func f r ih => simp only [subst, realize, ih]
  | prod a b iha ihb => simp only [subst, realize, iha, ihb]
  | nil => rfl

@[simp] theorem realize_proj (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) {σ : Signature S}
    {s : S} (t : L.Term α σ) (p : σ.Place s) :
    (proj p t).realize M ρ = p.val (t.realize M ρ) := by
  induction p with
  | here => rfl
  | left p ih => cases t with | prod a b => exact ih a
  | right p ih => cases t with | prod a b => exact ih b

@[simp] theorem val_realize_tuple (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s)
    {σ : Signature S} {s : S} (f : ∀ s, σ.Place s → L.Term α (.of s)) (p : σ.Place s) :
    p.val ((tuple f).realize M ρ) = (f s p).realize M ρ := by
  rw [← realize_proj, proj_tuple]

@[simp] theorem realize_function_term (M : L.Structure D) {σ : Signature S} {t : S}
    (f : L.Functions σ t) (args : σ.Interpret D) :
    f.term.realize M (fun p ↦ p.val args) = M.funMap f args :=
  congrArg (M.funMap f) (Signature.Interpret.ext fun p ↦ val_realize_tuple M _ _ p)

theorem realize_substFunc {L' : Language.{u, v} S} {M : L.Structure D} {M' : L'.Structure D}
    {c : ∀ {σ : Signature S} {t : S}, L.Functions σ t → L'.Term σ.Place (.of t)}
    (hc : ∀ {σ : Signature S} {t : S} (f : L.Functions σ t) (args : σ.Interpret D),
      (c f).realize M' (fun p ↦ p.val args) = M.funMap f args)
    (ρ : ∀ {s : S}, α s → D s) {σ : Signature S} (t : L.Term α σ) :
    (t.substFunc c).realize M' ρ = t.realize M ρ := by
  induction t with
  | var x => rfl
  | func f r ih => simp only [substFunc, realize_subst, realize_proj, ih, hc, realize]
  | prod a b iha ihb => simp only [substFunc, realize, iha, ihb]
  | nil => rfl

/-- Terms for the arguments of a shape, as one term of that shape. -/
def ofArgs : (σ : Signature S) → σ.Interpret (fun s ↦ L.Term α (.of s)) → L.Term α σ
  | .nil, _ => nil
  | .of _, t => t
  | .prod σ τ, x => prod (ofArgs σ x.1) (ofArgs τ x.2)

end Language.Term

/-- The term algebra: a symbol denotes its application to terms. -/
@[reducible] def Language.Term.structure (L : Language.{u, v} S) (α : S → Type w) :
    L.Structure fun s ↦ L.Term α (.of s) where
  funMap f x := .func f (.ofArgs _ x)

namespace Language.LHom

variable {L' : Language.{u, v} S} {φ : L →ᴸ L'}

theorem realize_onTerm {M : L.Structure D} {M' : L'.Structure D}
    (h : φ.IsExpansionOn M M') (ρ : ∀ {s : S}, α s → D s) {σ : Signature S} (t : L.Term α σ) :
    (φ.onTerm t).realize M' ρ = t.realize M ρ := by
  induction t with
  | var x => rfl
  | func f r ih => simp only [onTerm, Term.realize, ih, h.map_onFunction]
  | prod a b iha ihb => simp only [onTerm, Term.realize, iha, ihb]
  | nil => rfl

end Language.LHom

end ManySorted
