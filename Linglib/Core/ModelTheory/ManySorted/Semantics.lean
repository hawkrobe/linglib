module

public import Linglib.Core.ModelTheory.ManySorted.Syntax
public import Mathlib.Logic.Relator

/-!
# Realization of many-sorted terms

A term has a value in a structure, given the values of its variables, and the value of a
substituted term is the value of the term at the values of what was substituted. A relation
between the domains of two structures that every function respects [holds between the two values
of every term](##ManySorted.Language.Structure.IsLogicalRel.realize).

## Main definitions

* `ManySorted.Language.Term.realize`: the value of a term in a structure.
* `ManySorted.Language.Structure.IsLogicalRel`: a relation between the domains of two
  structures that every function respects.

## Main results

* `ManySorted.Language.Term.realize_subst`: the value of a substituted term.
* `ManySorted.Language.Term.realize_substFunc`: where each function of one structure is the
  value of a term in another, substitution of those terms for the symbols keeps the value of
  every term.
* `ManySorted.Language.Structure.IsLogicalRel.realize`: the basic lemma of logical relations.
-/

@[expose] public section

universe u v w w' x x'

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

end Language.Term

variable {D' : S → Type x'} {M : L.Structure D} {M' : L.Structure D'}
  {R : ∀ s, D s → D' s → Prop}

/-- A logical relation between two structures for one language: a relation between their domains
that every function respects, taking related arguments to related values. -/
structure Language.Structure.IsLogicalRel (M : L.Structure D) (M' : L.Structure D')
    (R : ∀ s, D s → D' s → Prop) : Prop where
  /-- Each function takes related arguments to related values. -/
  funMap {σ : Signature S} {s : S} (f : L.Functions σ s) :
    Relator.LiftFun (σ.LiftRel R) (R s) (M.funMap f) (M'.funMap f)

/-- The basic lemma of logical relations: a logical relation holds between the two values of a
term whose variables have related values. -/
theorem Language.Structure.IsLogicalRel.realize (h : M.IsLogicalRel M' R)
    {ρ : ∀ {s : S}, α s → D s} {ρ' : ∀ {s : S}, α s → D' s}
    (hρ : ∀ {s : S} (a : α s), R s (ρ a) (ρ' a)) {σ : Signature S} (t : L.Term α σ) :
    σ.LiftRel R (t.realize M ρ) (t.realize M' ρ') := by
  induction t with
  | var a => exact hρ a
  | func f r ih => exact h.funMap f ih
  | prod a b iha ihb => exact ⟨iha, ihb⟩
  | nil => trivial

namespace Language.Structure.IsLogicalRel

variable {L' : Language.{u, v} S} {N : L'.Structure D} {N' : L'.Structure D'}

/-- Logical relations for two languages make one for their sum. -/
theorem sum (h : M.IsLogicalRel M' R) (h' : N.IsLogicalRel N' R) :
    (M.sum N).IsLogicalRel (M'.sum N') R where
  funMap
    | .inl f => h.funMap f
    | .inr f => h'.funMap f

/-- A relation that the unary and the binary functions respect is a logical relation between two
structures for a language of unary and binary symbols. -/
theorem mk₂ {U : S → S → Type v} {B : S → S → S → Type v}
    {unary : ∀ {a b : S}, U a b → D a → D b} {binary : ∀ {a b c : S}, B a b c → D a → D b → D c}
    {unary' : ∀ {a b : S}, U a b → D' a → D' b}
    {binary' : ∀ {a b c : S}, B a b c → D' a → D' b → D' c}
    (hu : ∀ {a b : S} (f : U a b) x x', R a x x' → R b (unary f x) (unary' f x'))
    (hb : ∀ {a b c : S} (f : B a b c) x x' y y', R a x x' → R b y y' →
      R c (binary f x y) (binary' f x' y')) :
    (Language.Structure.mk₂ (U := U) (B := B) unary binary).IsLogicalRel
      (Language.Structure.mk₂ unary' binary') R where
  funMap f := Language.mk₂Cases
    (motive := fun σ s f ↦ Relator.LiftFun (σ.LiftRel R) (R s)
      ((Language.Structure.mk₂ (U := U) (B := B) unary binary).funMap f)
      ((Language.Structure.mk₂ (U := U) (B := B) unary' binary').funMap f))
    (fun {a _} f x x' (h : R a x x') ↦ hu f x x' h)
    (fun {a b _} f x x' (h : R a x.1 x'.1 ∧ R b x.2 x'.2) ↦ hb f _ _ _ _ h.1 h.2) f

variable {A : Type w} {A' : Type w'}

private theorem liftRel_app (Q : A → A' → Prop) {g : A} {g' : A'} (hg : Q g g')
    {σ : Signature S} {p : σ.Interpret fun s ↦ A → D s} {p' : σ.Interpret fun s ↦ A' → D' s}
    (h : σ.LiftRel (fun s v v' ↦ ∀ g g', Q g g' → R s (v g) (v' g')) p p') :
    σ.LiftRel R (Signature.Interpret.app p g) (Signature.Interpret.app p' g') :=
  Signature.liftRel_iff.2 fun q ↦ by
    simpa only [Signature.Place.val_app] using Signature.liftRel_iff.1 h q g g' hg

/-- A logical relation between two structures is one between the structures on values that
depend on a parameter, at related values of the parameters. -/
theorem pi (h : M.IsLogicalRel M' R) (Q : A → A' → Prop) :
    (M.pi A).IsLogicalRel (M'.pi A') fun s v v' ↦ ∀ g g', Q g g' → R s (v g) (v' g') where
  funMap f := fun _ _ hp _ _ hg ↦ h.funMap f (liftRel_app Q hg hp)

end Language.Structure.IsLogicalRel

end ManySorted