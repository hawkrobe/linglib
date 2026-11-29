/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Operations
public import Linglib.Semantics.Composition.ContextualEquivalence
public import Linglib.Syntax.CCG.TypeDriven

/-!
# The operations of a grammar over the categories

Over the categories, with the domain of a category that of its semantic type, a system of rules
*has application* when at every slash it has a rule that applies a function to its argument. A
binary operation on the domains of three categories is then a derived operation, once the values
of the domains may be used as constants: the operation, curried, is a value of a category that
looks for the two arguments in turn, and applying it twice gives the operation.

So all systems of binary rules with application have the same derived operations with constants:
the grammar of every rule system that permits application, and type-driven application. They
therefore have the same contextual equivalence. Rule systems differ in the derivations they give
a string and in what they derive without constants, and not in which meanings a context can tell
apart.

## Main definitions

* `CCG.HasApplication`: a structure over the categories has a rule of application at every
  slash.

## Main results

* `CCG.binary_mem_derived`: with application, every binary operation is derived with constants.
* `CCG.derived_eq_of_hasApplication`: two systems of binary rules with application have the same
  derived operations with constants.
* `CCG.contextual_grammar_iff`: the grammars of two rule systems that permit application have
  the same contextual equivalence.

## References

* [steedman-2000]
-/

@[expose] public section

open ManySorted ManySorted.Language Interpreter

namespace ManySorted.Language

universe u v

instance {S S' : Type u} (ι : S → S') (L' : Language.{u, v} S') [L'.IsBinary] :
    (L'.comap ι).IsBinary where
  isEmpty_of_ne σ t h :=
    match σ, h with
    | .nil, _ => IsBinary.isEmpty_of_ne (L := L') .nil (ι t) (fun _ _ e ↦ by cases e)
    | .of a, _ => IsBinary.isEmpty_of_ne (L := L') (.of (ι a)) (ι t) (fun _ _ e ↦ by cases e)
    | .prod .nil τ, _ => IsBinary.isEmpty_of_ne (L := L') (.prod .nil (τ.map ι)) (ι t)
        (fun _ _ e ↦ by injection e with e₁; cases e₁)
    | .prod (.prod σ₁ σ₂) τ, _ =>
      IsBinary.isEmpty_of_ne (L := L') (.prod (.prod (σ₁.map ι) (σ₂.map ι)) (τ.map ι)) (ι t)
        (fun _ _ e ↦ by injection e with e₁; cases e₁)
    | .prod (.of a) .nil, _ => IsBinary.isEmpty_of_ne (L := L') (.prod (.of (ι a)) .nil) (ι t)
        (fun _ _ e ↦ by injection e with _ e₂; cases e₂)
    | .prod (.of a) (.prod τ₁ τ₂), _ =>
      IsBinary.isEmpty_of_ne (L := L') (.prod (.of (ι a)) (.prod (τ₁.map ι) (τ₂.map ι))) (ι t)
        (fun _ _ e ↦ by injection e with _ e₂; cases e₂)
    | .prod (.of a) (.of b), h => absurd rfl (h a b)

end ManySorted.Language

namespace CCG

universe v

variable {α : Type} {B : Type} (τ : α → Ty B) {D : B → Type}
  {L L' : ManySorted.Language.{0, v} (Cat α)}

/-- A structure over the categories, on the domains of their types, has a rule of application at
every slash: one that applies a function to its argument. -/
def HasApplication (M : L.Structure fun c ↦ (c.toTy τ).Dom D) : Prop :=
  ∀ x y : Cat α, ∃ (m : Modality) (f : L.Binary (.slash .right x m y) y x),
    ∀ (g : ((Cat.slash .right x m y).toTy τ).Dom D) (a : (y.toTy τ).Dom D),
      M.funMap (σ := .prod (.of (.slash .right x m y)) (.of y)) f (g, a) = g a

variable {τ} {M : L.Structure fun c ↦ (c.toTy τ).Dom D}

/-- With application, every binary operation on the domains of three categories is a derived
operation, the values of the domains being constants: it is its curried form applied twice. -/
theorem binary_mem_derived (hM : HasApplication τ M) (l r c : Cat α)
    (h : (l.toTy τ).Dom D → (r.toTy τ).Dom D → (c.toTy τ).Dom D) :
    (fun p : (l.toTy τ).Dom D × (r.toTy τ).Dom D ↦ h p.1 p.2) ∈
      M.derived (α := fun c ↦ (c.toTy τ).Dom D) (fun {_} d ↦ d) (.prod (.of l) (.of r)) c := by
  obtain ⟨m₂, f₂, h₂⟩ := hM c r
  obtain ⟨m₁, f₁, h₁⟩ := hM (.slash .right c m₂ r) l
  refine ⟨.func f₂ (.prod (.func f₁ (.prod (.var (.inl fun a b ↦ h a b))
    (.var (.inr (.left .here))))) (.var (.inr (.right .here)))), funext fun p ↦ ?_⟩
  show M.funMap f₂ (M.funMap f₁ (_, p.1), p.2) = h p.1 p.2
  rw [h₁, h₂]
  rfl

/-- A system of binary rules has its derived operations with constants among those of a system
with application. -/
theorem derived_le_of_hasApplication [L'.IsBinary] (hM : HasApplication τ M)
    (M' : L'.Structure fun c ↦ (c.toTy τ).Dom D) :
    M'.derived (α := fun c ↦ (c.toTy τ).Dom D) (fun {_} d ↦ d) ≤
      M.derived (α := fun c ↦ (c.toTy τ).Dom D) (fun {_} d ↦ d) := by
  rw [← Structure.derived_operations M']
  refine Sublanguage.derived_le_structure_derived fun σ t f ↦ ?_
  rintro ⟨g, rfl⟩
  by_cases hσ : ∃ a b, σ = .prod (.of a) (.of b)
  · obtain ⟨a, b, rfl⟩ := hσ
    exact binary_mem_derived hM a b t fun x y ↦ M'.funMap (σ := .prod (.of a) (.of b)) g (x, y)
  · exact (IsBinary.isEmpty_of_ne σ t fun a b e ↦ hσ ⟨a, b, e⟩).elim g

/-- Two systems of binary rules with application have the same derived operations with
constants. -/
theorem derived_eq_of_hasApplication [L.IsBinary] [L'.IsBinary]
    {M' : L'.Structure fun c ↦ (c.toTy τ).Dom D} (hM : HasApplication τ M)
    (hM' : HasApplication τ M') :
    M.derived (α := fun c ↦ (c.toTy τ).Dom D) (fun {_} d ↦ d) =
      M'.derived (α := fun c ↦ (c.toTy τ).Dom D) (fun {_} d ↦ d) :=
  le_antisymm (derived_le_of_hasApplication hM' M) (derived_le_of_hasApplication hM M')

variable (τ D)

/-- The grammar of a rule system that permits application has application. -/
theorem hasApplication_grammar {R : RuleSystem α} (h : RuleSystem.application ≤ R) :
    HasApplication τ (inferInstance : (grammar R).Structure fun c ↦ (c.toTy τ).Dom D) :=
  fun x y ↦ ⟨.dot, (Rule.forward (x := x) (y := y) (m := .dot) []
    (RuleSystem.application_le_iff.1 h x ⟨.right, .dot, y⟩) :
      Rule R (.slash .right x .dot y) y x), fun _ _ ↦ rfl⟩

/-- Type-driven application over the categories has application. -/
theorem hasApplication_typeDriven :
    HasApplication τ (Structure.comap (Cat.toTy τ)
      (inferInstance : (application (B := B)).Structure (Ty.Dom D))) :=
  fun x y ↦ ⟨.dot, (Application.fa : Application (y.toTy τ ⇒ x.toTy τ) (y.toTy τ) (x.toTy τ)),
    fun _ _ ↦ rfl⟩

/-- The grammar of a rule system that permits application has the derived operations with
constants of type-driven application over the categories. -/
theorem derived_grammar_eq_typeDriven {R : RuleSystem α} (h : RuleSystem.application ≤ R) :
    (inferInstance : (grammar R).Structure fun c ↦ (c.toTy τ).Dom D).derived
        (α := fun c ↦ (c.toTy τ).Dom D) (fun {_} d ↦ d) =
      (Structure.comap (Cat.toTy τ)
        (inferInstance : (application (B := B)).Structure (Ty.Dom D))).derived
        (α := fun c ↦ (c.toTy τ).Dom D) (fun {_} d ↦ d) :=
  derived_eq_of_hasApplication (hasApplication_grammar τ D h) (hasApplication_typeDriven τ D)

variable {τ D} {γ : Cat α → Type} (obs : ∀ c, (c.toTy τ).Dom D → γ c) {c : Cat α}
  {a b : (c.toTy τ).Dom D}

/-- The grammars of two rule systems that permit application have the same contextual
equivalence: what a context can tell apart does not depend on the rule system. -/
theorem contextual_grammar_iff {R R' : RuleSystem α} (h : RuleSystem.application ≤ R)
    (h' : RuleSystem.application ≤ R') :
    (inferInstance : (grammar R).Structure fun c ↦ (c.toTy τ).Dom D).Contextual obs c a b ↔
      (inferInstance : (grammar R').Structure fun c ↦ (c.toTy τ).Dom D).Contextual obs c a b :=
  Structure.contextual_iff_of_derived_eq
    (derived_eq_of_hasApplication (hasApplication_grammar τ D h) (hasApplication_grammar τ D h'))

end CCG
