module

public import Linglib.Core.ModelTheory.ManySorted.Semantics
public import Mathlib.Logic.Relator

/-!
# Logical relations between many-sorted structures

A logical relation between two structures for one language is a relation between their domains,
sort by sort, that every function respects: related arguments have related values. A logical
relation holds between the two values of every term whose variables have related values.

## Main definitions

* `ManySorted.Language.Structure.IsLogicalRel`: a relation between the domains of two
  structures that every function respects.

## Main results

* `ManySorted.Language.Structure.IsLogicalRel.realize`: the basic lemma of logical relations.
* `ManySorted.Language.Structure.IsLogicalRel.sum`, `ManySorted.Language.Structure.IsLogicalRel.pi`:
  logical relations for the sum of two languages and for values that depend on a parameter.
-/

@[expose] public section

universe u v w w' x x'

namespace ManySorted

variable {S : Type u} {L : Language.{u, v} S} {α : S → Type w} {D : S → Type x}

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

/-- A logical relation between two structures that the new binary functions respect is one
between the two structures for the language with its binary symbols replaced. -/
theorem withBinary {B : S → S → S → Type v} {binary : ∀ {a b c : S}, B a b c → D a → D b → D c}
    {binary' : ∀ {a b c : S}, B a b c → D' a → D' b → D' c} (h : M.IsLogicalRel M' R)
    (hb : ∀ {a b c : S} (f : B a b c) x x' y y', R a x x' → R b y y' →
      R c (binary f x y) (binary' f x' y')) :
    (M.withBinary binary).IsLogicalRel (M'.withBinary binary') R where
  funMap {σ _} f :=
    match σ, f with
    | .prod (.of _) (.of _), f => fun _ _ h' ↦ hb f _ _ _ _ h'.1 h'.2
    | .nil, f => h.funMap f
    | .of _, f => h.funMap f
    | .prod .nil _, f => h.funMap f
    | .prod (.prod _ _) _, f => h.funMap f
    | .prod (.of _) .nil, f => h.funMap f
    | .prod (.of _) (.prod _ _), f => h.funMap f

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
