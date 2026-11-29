/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Context
public import Linglib.Core.ModelTheory.ManySorted.Operations

/-!
# Contextual equivalence

A *context* for a value of sort `s` is a term with one hole of sort `s` and values of the
structure at its other leaves. Given something observed of the values of each sort, two values of
a sort are *contextually equivalent* when no context tells them apart: filling the hole with one
and with the other gives values that are observed alike.

Contextual equivalence refines the observation, every function of the structure takes
contextually equivalent arguments to contextually equivalent values, and it is the coarsest
reflexive relation with these two properties. The quotient by it is therefore the least
information about a value from which what is observed of every expression containing it can be
computed rule by rule. For a monoid acting on itself on both sides, with membership in a set
observed, this is the syntactic congruence of the set.

## Main definitions

* `ManySorted.HoleVar.val`: the value of a leaf of a context whose hole is filled.
* `ManySorted.Language.Structure.Contextual`: contextual equivalence for an observation.

## Main results

* `ManySorted.Language.Structure.Contextual.obs_eq`: it refines the observation.
* `ManySorted.Language.Structure.contextual_isLogicalRel`: every function respects it.
* `ManySorted.Language.Structure.le_contextual`: it is the coarsest such relation.
* `ManySorted.Language.Structure.contextual_iff_of_derived_eq`: it depends only on the derived
  operations of the structure.

## References

* [pin-mfa]
-/

@[expose] public section

universe u v w x y

namespace ManySorted

variable {S : Type u} {L : Language.{u, v} S} {D : S → Type x} {γ : S → Type y}

/-- The value of a leaf of a context whose hole is filled with `a`. -/
def HoleVar.val {s : S} (a : D s) : {s' : S} → HoleVar D s s' → D s'
  | _, .param d => d
  | _, .hole => a

namespace Language.Structure

open Language Term

variable (M : L.Structure D) (obs : ∀ s, D s → γ s)

/-- Two values of a sort are contextually equivalent for an observation when filling the hole of
any context with one and with the other gives values that are observed alike. -/
def Contextual (s : S) (a b : D s) : Prop :=
  ∀ ⦃t : S⦄ (C : L.Term (HoleVar D s) (.of t)),
    obs t (C.realize M (HoleVar.val a)) = obs t (C.realize M (HoleVar.val b))

variable {M obs} {s t : S} {a b c : D s}

theorem Contextual.refl (a : D s) : M.Contextual obs s a a := fun _ _ ↦ rfl

theorem Contextual.symm (h : M.Contextual obs s a b) : M.Contextual obs s b a :=
  fun _ C ↦ (h C).symm

theorem Contextual.trans (h : M.Contextual obs s a b) (h' : M.Contextual obs s b c) :
    M.Contextual obs s a c :=
  fun _ C ↦ (h C).trans (h' C)

/-- Contextually equivalent values are observed alike. -/
theorem Contextual.obs_eq (h : M.Contextual obs s a b) : obs s a = obs s b :=
  h (.var .hole)

/-- A context takes contextually equivalent values to contextually equivalent values. -/
theorem Contextual.realize (h : M.Contextual obs s a b) (C : L.Term (HoleVar D s) (.of t)) :
    M.Contextual obs t (C.realize M (HoleVar.val a)) (C.realize M (HoleVar.val b)) := by
  intro u C'
  let θ : ∀ {s' : S}, HoleVar D t s' → L.Term (HoleVar D s) (.of s') := fun
    | .param d => .var (.param d)
    | .hole => C
  have key : ∀ c : D s, C'.realize M (HoleVar.val (D := D) (s := t) (C.realize M (HoleVar.val c))) =
      (C'.bind θ).realize M (HoleVar.val c) := fun c ↦ by
    rw [realize_bind]
    exact realize_congr M (fun v ↦ match v with | .param _ => rfl | .hole => rfl) C'
  rw [key a, key b]
  exact h _

/-- Contextually equivalent values are observed alike in every context that is a path of
frames. -/
theorem Contextual.obs_context (h : M.Contextual obs s a b) (C : L.Context D s t) :
    obs t (Context.realize M (fun {_} x ↦ x) C a) =
      obs t (Context.realize M (fun {_} x ↦ x) C b) := by
  have key (c : D s) : Context.realize M (fun {_} x ↦ x) C c =
      (Context.toTerm C).realize M (HoleVar.val c) := by
    rw [← Context.realize_toTerm M (fun {_} x ↦ x) c C]
    exact realize_congr M (fun v ↦ by cases v <;> rfl) _
  rw [key a, key b]
  exact h _

/-- Two values are contextually equivalent exactly when no derived operation of one argument,
with values of the structure for its other variables, tells them apart. -/
theorem contextual_iff_derived : M.Contextual obs s a b ↔
    ∀ ⦃t : S⦄, ∀ G ∈ M.derived (α := D) (fun {_} d ↦ d) (.of s) t, obs t (G a) = obs t (G b) := by
  constructor
  · rintro h t _ ⟨T, rfl⟩
    let θ : ∀ {s' : S}, D s' ⊕ (Signature.of s).Place s' → L.Term (HoleVar D s) (.of s') := fun
      | .inl d => .var (.param d)
      | .inr .here => .var .hole
    have key (c : D s) : Term.toOperation M (fun {_} d ↦ d) T c =
        (T.bind θ).realize M (HoleVar.val c) := by
      rw [realize_bind]
      exact realize_congr M (fun v ↦ match v with | .inl _ => rfl | .inr .here => rfl) T
    rw [key a, key b]
    exact h _
  · intro h t C
    let θ : ∀ {s' : S}, HoleVar D s s' → L.Term (fun s' ↦ D s' ⊕ (Signature.of s).Place s')
        (.of s') := fun
      | .param d => .var (.inl d)
      | .hole => .var (.inr .here)
    have key (c : D s) : C.realize M (HoleVar.val c) =
        Term.toOperation M (fun {_} d ↦ d) (C.bind θ) c := by
      show _ = (C.bind θ).realize M _
      rw [realize_bind]
      exact realize_congr M (fun v ↦ match v with | .param _ => rfl | .hole => rfl) C
    rw [key a, key b]
    exact h _ ⟨C.bind θ, rfl⟩

/-- Contextual equivalence depends only on the derived operations: two structures on the same
domains with the same derived operations have the same contextual equivalence. -/
theorem contextual_iff_of_derived_eq {L' : Language.{u, v} S} {M' : L'.Structure D}
    (h : M.derived (α := D) (fun {_} d ↦ d) = M'.derived (α := D) (fun {_} d ↦ d)) :
    M.Contextual obs s a b ↔ M'.Contextual obs s a b := by
  rw [contextual_iff_derived, contextual_iff_derived, h]

/-- A function of one argument is given by a context. -/
private def Definable (M : L.Structure D) (s t : S) (G : D s → D t) : Prop :=
  ∃ C : L.Term (HoleVar D s) (.of t), ∀ a, G a = C.realize M (HoleVar.val a)

/-- A function of the arguments of a shape is given by a context in each argument place, the
other arguments held fixed. -/
private def SepDefinable (M : L.Structure D) : (σ : Signature S) → {t : S} →
    (σ.Interpret D → D t) → Prop
  | .nil, _, _ => True
  | .of s, t, F => Definable M s t F
  | .prod σ τ, _, F =>
    (∀ x₂, SepDefinable M σ fun x₁ ↦ F (x₁, x₂)) ∧ ∀ x₁, SepDefinable M τ fun x₂ ↦ F (x₁, x₂)

private theorem contextual_of_sepDefinable : ∀ (σ : Signature S) {t : S}
    (F : σ.Interpret D → D t), SepDefinable M σ F → ∀ x y : σ.Interpret D,
      σ.LiftRel (M.Contextual obs) x y → M.Contextual obs t (F x) (F y)
  | .nil, _, _, _, _, _, _ => Contextual.refl _
  | .of _, _, _, ⟨C, hC⟩, x, y, h => by
    rw [hC x, hC y]
    exact h.realize C
  | .prod σ τ, _, F, hF, x, y, h =>
    (contextual_of_sepDefinable σ _ (hF.1 x.2) x.1 y.1 h.1).trans
      (contextual_of_sepDefinable τ _ (hF.2 y.1) x.2 y.2 h.2)

/-- A function of the arguments of a shape is given by a term over the argument places and
values of the structure. -/
private def PolyDefinable (M : L.Structure D) (σ : Signature S) {t : S}
    (G : σ.Interpret D → D t) : Prop :=
  ∃ T : L.Term (fun s ↦ D s ⊕ σ.Place s) (.of t),
    ∀ x, G x = T.realize M fun v ↦ Sum.elim id (fun p ↦ p.val x) v

private theorem sepDefinable_of_polyDefinable : ∀ (σ : Signature S) {t : S}
    (G : σ.Interpret D → D t), PolyDefinable M σ G → SepDefinable M σ G
  | .nil, _, _, _ => trivial
  | .of s, _, G, ⟨T, hT⟩ => by
    let θ : ∀ {s' : S}, D s' ⊕ (Signature.of s).Place s' → L.Term (HoleVar D s) (.of s') := fun
      | .inl d => .var (.param d)
      | .inr .here => .var .hole
    refine ⟨T.bind θ, fun a ↦ ?_⟩
    rw [hT, realize_bind]
    exact realize_congr M (fun v ↦ match v with | .inl _ => rfl | .inr .here => rfl) T
  | .prod σ τ, _, G, ⟨T, hT⟩ => by
    refine ⟨fun x₂ ↦ sepDefinable_of_polyDefinable σ _ ?_,
      fun x₁ ↦ sepDefinable_of_polyDefinable τ _ ?_⟩
    · let θ : ∀ {s' : S}, D s' ⊕ (σ.prod τ).Place s' →
          L.Term (fun s ↦ D s ⊕ σ.Place s) (.of s') := fun
        | .inl d => .var (.inl d)
        | .inr (.left p) => .var (.inr p)
        | .inr (.right q) => .var (.inl (q.val x₂))
      refine ⟨T.bind θ, fun x₁ ↦ ?_⟩
      show G (x₁, x₂) = _
      rw [hT, realize_bind]
      exact realize_congr M (fun v ↦ match v with
        | .inl _ => rfl
        | .inr (.left _) => rfl
        | .inr (.right _) => rfl) T
    · let θ : ∀ {s' : S}, D s' ⊕ (σ.prod τ).Place s' →
          L.Term (fun s ↦ D s ⊕ τ.Place s) (.of s') := fun
        | .inl d => .var (.inl d)
        | .inr (.left p) => .var (.inl (p.val x₁))
        | .inr (.right q) => .var (.inr q)
      refine ⟨T.bind θ, fun x₂ ↦ ?_⟩
      show G (x₁, x₂) = _
      rw [hT, realize_bind]
      exact realize_congr M (fun v ↦ match v with
        | .inl _ => rfl
        | .inr (.left _) => rfl
        | .inr (.right _) => rfl) T

private theorem polyDefinable_funMap {σ : Signature S} (f : L.Functions σ t) :
    PolyDefinable M σ (M.funMap f) :=
  ⟨.func f ((places σ).bind fun p ↦ .var (.inr p)), fun x ↦ by
    simp only [Term.realize, realize_bind]
    exact congrArg (M.funMap f) (realize_places M σ x).symm⟩

/-- Every function of the structure takes contextually equivalent arguments to contextually
equivalent values: contextual equivalence is compositional. -/
theorem contextual_isLogicalRel : M.IsLogicalRel M (M.Contextual obs) where
  funMap f x y h :=
    contextual_of_sepDefinable _ _ (sepDefinable_of_polyDefinable _ _ (polyDefinable_funMap f))
      x y h

/-- Contextual equivalence is the coarsest reflexive relation that every function respects and
that refines the observation. -/
theorem le_contextual {R : ∀ s, D s → D s → Prop} (hR : M.IsLogicalRel M R)
    (hrefl : ∀ s (x : D s), R s x x) (hobs : ∀ s (x y : D s), R s x y → obs s x = obs s y)
    (h : R s a b) : M.Contextual obs s a b :=
  fun t C ↦ hobs t _ _ (hR.realize (ρ := HoleVar.val a) (ρ' := HoleVar.val b)
    (fun v ↦ by cases v; exacts [hrefl _ _, h]) C)

end Language.Structure

end ManySorted
