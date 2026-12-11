/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Finite.Basic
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
of its models is the theory of a class of models of the other, so a consequence relation
determines the models only up to the sets of formulas that are theories of classes of them.

A relation between sets of formulas and formulas is the consequence relation of some notion of
satisfaction exactly when each set yields its members and whatever follows from consequences of a
set follows from the set. The models can then be taken to be the sets of formulas themselves, a
set satisfying what it yields. These two rules are the two conditions on a closure operator, and
the consequence relations correspond to the closure operators on sets of formulas. For a compact
relation, one that holds only if it holds for a finite subset of the premises, the second rule
can be replaced by dilution and cut on one formula.

## Main definitions

* `Consequence.Entails`: consequence for a notion of satisfaction, written `Γ ⊨[p] φ`.

## Main results

* `Consequence.entails_iff_mem_intentClosure`: the consequences of a set are its closure.
* `Consequence.entails_le_entails_iff`: `Entails p ≤ Entails p'` exactly when the formulas each
  model satisfies under `p'` form an intent of `p`.
* `Consequence.entails_eq_entails_iff`: two notions of satisfaction have the same consequence
  relation exactly when they have the same intents.
* `Consequence.Entails.comap`, `Consequence.Entails.restrict`: consequence transfers along a map
  of models and to a class of models.
* `Consequence.entails_entails`: a consequence relation is its own notion of satisfaction.
* `Consequence.exists_eq_entails_iff`: the relations that are consequence relations.
* `Consequence.closureOperatorEquiv`: consequence relations as closure operators.
* `Consequence.exists_eq_entails_iff_of_compact`: the compact relations that are consequence
  relations.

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
  of a set follows from the set. Together they give dilution and the cut for sets, and they are
  the two arguments of `ClosureOperator.mk₂`.
* Compactness is a hypothesis of the one theorem that uses it and has no name of its own.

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

namespace Entails

theorem of_mem (h : φ ∈ Γ) : Γ ⊨[p] φ := fun _ hΓ ↦ hΓ φ h

theorem weaken (hΓ : Γ ⊆ Γ') (h : Γ ⊨[p] φ) : Γ' ⊨[p] φ := fun M hM ↦
  h M fun γ hγ ↦ hM γ (hΓ hγ)

/-- Whatever follows from consequences of `Γ` follows from `Γ`. -/
theorem trans (h₁ : ∀ θ ∈ Θ, Γ ⊨[p] θ) (h₂ : Θ ⊨[p] φ) : Γ ⊨[p] φ := fun M hM ↦
  h₂ M fun θ hθ ↦ h₁ θ hθ M hM

end Entails

/-! ### Comparing notions of satisfaction -/

theorem isIntent_setOf (M : Model) : IsIntent p {φ | p M φ} :=
  ⟨{M}, Set.ext fun _ ↦ mem_upperPolar_singleton p⟩

/-- A set of formulas is the theory of a class of models exactly when it contains its
consequences. -/
theorem isIntent_iff_forall_entails {T : Set Formula} : IsIntent p T ↔ ∀ φ, T ⊨[p] φ → φ ∈ T :=
  isIntent_iff.trans ⟨fun h _ hφ ↦ h.subset (entails_iff_mem_intentClosure.1 hφ), fun h ↦
    (subset_upperPolar_lowerPolar p T).antisymm' fun φ hφ ↦
      h φ (entails_iff_mem_intentClosure.2 hφ)⟩

/-- Every inference valid for `p` is valid for `p'` exactly when the formulas that each model
satisfies under `p'` are the theory of a class of models of `p`. -/
theorem entails_le_entails_iff : Entails p ≤ Entails p' ↔ ∀ M, IsIntent p {φ | p' M φ} :=
  ⟨fun h M ↦ isIntent_iff_forall_entails.2 fun φ hφ ↦ h _ φ hφ M fun _ ↦ id, fun h _ φ hφ M hM ↦
    isIntent_iff_forall_entails.1 (h M) φ (hφ.weaken hM)⟩

/-- Two notions of satisfaction have the same consequence relation exactly when the same sets of
formulas are theories of classes of their models. -/
theorem entails_eq_entails_iff : Entails p = Entails p' ↔ IsIntent p = IsIntent p' :=
  ⟨fun h ↦ funext fun T ↦ by simp only [isIntent_iff_forall_entails, h], fun h ↦
    (entails_le_entails_iff.2 fun M ↦ h ▸ isIntent_setOf M).antisymm
      (entails_le_entails_iff.2 fun M ↦ h ▸ isIntent_setOf M)⟩

namespace Entails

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

/-- The consequence relations are the closure operators on sets of formulas: a relation that
satisfies the two rules sends a set to the set of its consequences. -/
def closureOperatorEquiv :
    {r : Set Formula → Formula → Prop //
      (∀ Γ, ∀ φ ∈ Γ, r Γ φ) ∧ ∀ Γ Θ φ, (∀ θ ∈ Θ, r Γ θ) → r Θ φ → r Γ φ} ≃
      ClosureOperator (Set Formula) where
  toFun := fun ⟨r, ho, ht⟩ ↦ .mk₂ (fun Γ ↦ {φ | r Γ φ}) ho fun Γ Θ h φ hφ ↦ ht Θ Γ φ h hφ
  invFun c := ⟨fun Γ φ ↦ φ ∈ c Γ, fun Γ _ h ↦ c.le_closure Γ h, fun _ _ _ h hφ ↦
    c.le_closure_iff.1 h hφ⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv _ := ClosureOperator.ext _ _ fun _ ↦ rfl

@[simp] theorem mem_closureOperatorEquiv_apply {r : {r : Set Formula → Formula → Prop //
    (∀ Γ, ∀ φ ∈ Γ, r Γ φ) ∧ ∀ Γ Θ φ, (∀ θ ∈ Θ, r Γ θ) → r Θ φ → r Γ φ}} :
    φ ∈ closureOperatorEquiv r Γ ↔ r.val Γ φ :=
  .rfl

@[simp] theorem closureOperatorEquiv_symm_apply (c : ClosureOperator (Set Formula)) :
    (closureOperatorEquiv.symm c).val Γ φ ↔ φ ∈ c Γ :=
  .rfl

theorem closureOperatorEquiv_entails :
    closureOperatorEquiv ⟨Entails p, fun _ _ ↦ .of_mem, fun _ _ _ ↦ .trans⟩ = intentClosure p :=
  ClosureOperator.ext _ _ fun _ ↦ rfl

/-- A compact relation is a consequence relation exactly when it is closed under overlap,
dilution and cut for formulas ([shoesmith-smiley-1978], Theorem 1.5). -/
theorem exists_eq_entails_iff_of_compact
    (hc : ∀ Γ φ, r Γ φ → ∃ Γ' ⊆ Γ, Γ'.Finite ∧ r Γ' φ) :
    (∃ (Model : Type u) (p : Model → Formula → Prop), r = Entails p) ↔
      (∀ Γ, ∀ φ ∈ Γ, r Γ φ) ∧ (∀ Γ Γ' φ, Γ ⊆ Γ' → r Γ φ → r Γ' φ) ∧
        ∀ Γ θ φ, r Γ θ → r (insert θ Γ) φ → r Γ φ := by
  rw [exists_eq_entails_iff]
  refine ⟨fun ⟨ho, ht⟩ ↦ ⟨ho, fun Γ Γ' φ h hφ ↦ ht Γ' Γ φ (fun γ hγ ↦ ho Γ' γ (h hγ)) hφ,
    fun Γ θ φ hθ hφ ↦ ht Γ (insert θ Γ) φ (Set.forall_mem_insert.2 ⟨hθ, ho Γ⟩) hφ⟩,
    fun ⟨ho, hd, hcut⟩ ↦ ⟨ho, fun Γ Θ φ h₁ h₂ ↦ ?_⟩⟩
  obtain ⟨Θ', hsub, hfin, h⟩ := hc Θ φ h₂
  suffices ∀ S : Set Formula, S.Finite → S ⊆ Θ → r (Γ ∪ S) φ → r Γ φ from
    this Θ' hfin hsub (hd _ _ _ Set.subset_union_right h)
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => exact fun _ h ↦ by simpa using h
  | @insert a S _ _ ih =>
    intro hsub h
    rw [Set.insert_subset_iff] at hsub
    refine ih hsub.2 (hcut _ a _ (hd _ _ _ Set.subset_union_left (h₁ a hsub.1)) ?_)
    rwa [← Set.union_insert]

end Consequence
