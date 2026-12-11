/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Concept

/-!
# Consequence

The semantics of a logic is a relation of satisfaction between models and formulas. A formula
$\varphi$ is a consequence of a set $\Gamma$ of formulas, written $\Gamma \vDash \varphi$, when
every model satisfying each member of $\Gamma$ satisfies $\varphi$. The consequences of $\Gamma$
are the formulas true in every model of $\Gamma$, so taking consequences is the closure operator
on sets of formulas that the satisfaction relation induces, and its closed sets are the theories
of classes of models.

One notion of satisfaction validates every inference of another exactly when the theory of each
of its models is the theory of a class of models of the other. A relation between sets of
formulas and formulas is the consequence relation of some notion of satisfaction exactly when
each set yields its members and whatever follows from consequences of a set follows from the set.
The models can then be taken to be the sets of formulas themselves, a set satisfying what it
yields.

## Main definitions

* `Consequence.Entails`: consequence for a notion of satisfaction, written `Γ ⊨[p] φ`.

## Main results

* `Consequence.entails_iff_mem_intentClosure`: the consequences of a set are its closure.
* `Consequence.entails_le_entails_iff`: `Entails p ≤ Entails p'` exactly when the formulas each
  model satisfies under `p'` form an intent of `p`.
* `Consequence.Entails.comap`, `Consequence.Entails.restrict`: consequence transfers along a map
  of models and to a class of models.
* `Consequence.entails_entails`: a consequence relation is its own notion of satisfaction.
* `Consequence.exists_eq_entails_iff`: the relations that are consequence relations.

## Implementation notes

* A notion of satisfaction is a relation `Model → Formula → Prop`. A logic states its consequence
  relation as `Γ ⊨[p] φ` for its own satisfaction relation `p`, with everything its definition
  quantifies over bundled into the model type.
* The models of a set of formulas and the theory of a class of models are the polars
  `lowerPolar p Γ` and `upperPolar p K` of `Mathlib.Order.Concept`, without names of their own,
  and a theory closed under consequence is an `Order.IsIntent`.
* Premises are sets, as theories are in `Mathlib.ModelTheory`, so the order and multiplicity of
  premises play no role and consequence is monotone in them. The order-sensitive consequence
  relations of update semantics take lists of updates and are in
  `Semantics/Dynamic/Consequence.lean`.
* Relations and notions of satisfaction are ordered pointwise: `Entails p ≤ Entails p'` says that
  every inference valid for `p` is valid for `p'`.
* The structural rules are stated as overlap and the rule that whatever follows from consequences
  of a set follows from the set. Together they give dilution and the cut for sets.

## References

* [tarski-1956]
* [shoesmith-smiley-1978]
-/

@[expose] public section

namespace Consequence

open Order

universe u

variable {Model Model' : Type*} {Formula : Type u} {p : Model → Formula → Prop}
  {p' : Model' → Formula → Prop} {r : Set Formula → Formula → Prop} {Γ Γ' Θ : Set Formula}
  {φ : Formula}

/-- `Γ ⊨[p] φ`: the formula `φ` is a consequence of `Γ` when every model satisfying all of `Γ`
satisfies `φ`, the definition of *On the concept of logical consequence* in [tarski-1956]. -/
def Entails (p : Model → Formula → Prop) (Γ : Set Formula) (φ : Formula) : Prop :=
  ∀ M, (∀ γ ∈ Γ, p M γ) → p M φ

@[inherit_doc] scoped notation:50 Γ " ⊨[" p "] " φ:51 => Entails p Γ φ

/-- The consequences of `Γ` are its closure under the closure operator of the satisfaction
relation. -/
theorem entails_iff_mem_intentClosure : Γ ⊨[p] φ ↔ φ ∈ intentClosure p Γ :=
  .rfl

/-- Every inference valid for `p` is valid for `p'` exactly when the formulas that each model
satisfies under `p'` are the theory of a class of models of `p`. -/
theorem entails_le_entails_iff : Entails p ≤ Entails p' ↔ ∀ M, IsIntent p {φ | p' M φ} := by
  refine ⟨fun h M ↦ isIntent_iff.2 ?_, fun h Γ φ hφ M hM ↦
    (h M).upperPolar_lowerPolar_subset (fun γ hγ ↦ hM γ hγ) (entails_iff_mem_intentClosure.1 hφ)⟩
  exact (subset_upperPolar_lowerPolar p _).antisymm' fun φ hφ ↦
    h _ φ (entails_iff_mem_intentClosure.2 hφ) M fun _ ↦ id

namespace Entails

theorem of_mem (h : φ ∈ Γ) : Γ ⊨[p] φ := fun _ hΓ ↦ hΓ φ h

theorem weaken (hΓ : Γ ⊆ Γ') (h : Γ ⊨[p] φ) : Γ' ⊨[p] φ := fun M hM ↦
  h M fun γ hγ ↦ hM γ (hΓ hγ)

/-- Whatever follows from consequences of `Γ` follows from `Γ`. -/
theorem trans (h₁ : ∀ θ ∈ Θ, Γ ⊨[p] θ) (h₂ : Θ ⊨[p] φ) : Γ ⊨[p] φ := fun M hM ↦
  h₂ M fun θ hθ ↦ h₁ θ hθ M hM

/-- Consequence transfers along a map of models that preserves and reflects satisfaction. -/
theorem comap (f : Model' → Model) (hf : ∀ M ψ, p' M ψ ↔ p (f M) ψ) (h : Γ ⊨[p] φ) :
    Γ ⊨[p'] φ :=
  entails_le_entails_iff.2 (fun M ↦ ⟨{f M}, Set.ext fun ψ ↦
    (mem_upperPolar_singleton p).trans (hf M ψ).symm⟩) Γ φ h

/-- Consequence over all models holds over any class of them. -/
theorem restrict (K : Model → Prop) (h : Γ ⊨[p] φ) : Γ ⊨[fun M : {M // K M} ↦ p M] φ :=
  h.comap Subtype.val fun _ _ ↦ .rfl

end Entails

/-! ### Consequence relations -/

theorem entails_le_self (h : ∀ Γ, ∀ φ ∈ Γ, r Γ φ) : Entails r ≤ r := fun Γ _ hφ ↦ hφ Γ (h Γ)

theorem le_entails (h : ∀ Γ Θ φ, (∀ θ ∈ Θ, r Γ θ) → r Θ φ → r Γ φ) : r ≤ Entails r :=
  fun _ _ hφ Γ hΓ ↦ h Γ _ _ hΓ hφ

/-- A consequence relation is the consequence relation of itself as a notion of satisfaction,
with sets of formulas as the models. -/
@[simp] theorem entails_entails : Entails (Entails p) = Entails p :=
  (entails_le_self fun _ _ ↦ .of_mem).antisymm (le_entails fun _ _ _ ↦ .trans)

/-- A relation is the consequence relation of a notion of satisfaction exactly when each set
yields its members and whatever follows from consequences of a set follows from the set
([shoesmith-smiley-1978], Theorem 1.1). -/
theorem exists_eq_entails_iff :
    (∃ (Model : Type u) (p : Model → Formula → Prop), r = Entails p) ↔
      (∀ Γ, ∀ φ ∈ Γ, r Γ φ) ∧ ∀ Γ Θ φ, (∀ θ ∈ Θ, r Γ θ) → r Θ φ → r Γ φ := by
  refine ⟨?_, fun h ↦ ⟨_, r, (le_entails h.2).antisymm (entails_le_self h.1)⟩⟩
  rintro ⟨_, p, rfl⟩
  exact ⟨fun _ _ ↦ .of_mem, fun _ _ _ ↦ .trans⟩

end Consequence
