/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Sublanguage
public import Linglib.Syntax.CCG.Application

/-!
# The grammar of application is type-driven application with a condition

Type-driven application combines two constituents whenever the type of one is that of functions
from the type of the other. Over the categories, with the type of a category for its type, this
is a language of rules that does not look at the slashes. The grammar of application maps into
it, a rule to the application it performs, and the map is injective. Its image is the
applications in which the functor stands on the side its slash names: the left daughter looks
right for the right daughter, or the right daughter looks left for the left one.

So the derivations of the grammar of application are in bijection with the derivations by
type-driven application every rule of which meets that condition, and corresponding derivations
have the same value. The grammar adds to type-driven application one condition on each rule, and
nothing to its meanings.

The type of a category is the one Steedman's inverse of the Principle of Categorial Type
Transparency assigns it, and the condition is his Principle of Consistency at the rules of
application: a rule may not contradict the directionality of its principal function.

## Main definitions

* `CCG.Cat.Applies`: the functor of two categories stands on the side its slash names.
* `CCG.toTypeDriven`: the map from the grammar of application to type-driven application over
  the categories.
* `CCG.directed`: the applications that meet the condition, a sublanguage of type-driven
  application.
* `CCG.derivEquiv`: the bijection.

## Main results

* `CCG.range_toTypeDriven`: the image of the map is the directed applications.
* `CCG.realize_derivEquiv`: corresponding derivations have the same value.

## TODO

* The Principle of Inheritance, the corresponding condition on the rules of composition, and the
  characterization of the grammar of a rule system with composition among operations on functions
  that are not applications.

## References

* [steedman-2000]
* [heim-kratzer-1998]
* [klein-sag-1985]
-/

@[expose] public section

open ManySorted ManySorted.Language Interpreter

namespace Interpreter

variable {B : Type}

instance {l r u : Ty B} : Subsingleton (Application l r u) :=
  ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩

end Interpreter

namespace CCG

variable {α : Type} {B : Type}

private theorem Rule.heq_of_application {l r c l' r' c' : Cat α}
    (a : Rule (RuleSystem.application (α := α)) l r c)
    (b : Rule (RuleSystem.application (α := α)) l' r' c') (hl : l = l') (hr : r = r')
    (hc : c = c') : HEq a b := by
  cases a with
  | forward β h =>
    obtain rfl : β = [] := h
    cases b with
    | forward β' h' =>
      obtain rfl : β' = [] := h'
      cases hl
      rfl
    | backward β' h' =>
      obtain rfl : β' = [] := h'
      subst hl
      exact absurd (congrArg sizeOf hr) (by simp [Cat.pushArgs]; omega)
  | backward β h =>
    obtain rfl : β = [] := h
    cases b with
    | forward β' h' =>
      obtain rfl : β' = [] := h'
      subst hr
      exact absurd (congrArg sizeOf hl) (by simp [Cat.pushArgs]; omega)
    | backward β' h' =>
      obtain rfl : β' = [] := h'
      cases hr
      rfl

instance {l r c : Cat α} : Subsingleton (Rule (RuleSystem.application (α := α)) l r c) :=
  ⟨fun a b ↦ eq_of_heq (Rule.heq_of_application a b rfl rfl rfl)⟩

/-- The functor of two categories stands on the side its slash names: the left one looks right
for the right one, or the right one looks left for the left one, and gives `c`. For application
this is the Principle of Consistency of [steedman-2000], that a combinatory rule be consistent
with the directionality of its principal function. -/
def Cat.Applies (l r c : Cat α) : Prop :=
  (∃ m, l = .slash .right c m r) ∨ ∃ m, r = .slash .left c m l

variable (τ : α → Ty B)

/-- The map from the grammar of application to type-driven application over the categories: a
rule goes to the application it performs. -/
def toTypeDriven : applicationGrammar α →ᴸ (application (B := B)).comap (Cat.toTy τ) :=
  LHom.ofMk₂ nofun fun {l r c} f ↦
    match l, r, c, f with
    | _, _, _, .forward [] _ => Application.fa
    | _, _, _, .backward [] _ => Application.ba
    | _, _, _, .forward (_ :: _) h => nomatch h
    | _, _, _, .backward (_ :: _) h => nomatch h

theorem toTypeDriven_injective : ∀ ⦃σ : Signature (Cat α)⦄ ⦃c : Cat α⦄,
    Function.Injective ((toTypeDriven τ).onFunction (σ := σ) (t := c))
  | .prod (.of l) (.of r), c, a, b, _ => by
    change Rule _ l r c at a b
    exact Subsingleton.elim a b
  | .of _, _, a, _, _ => nomatch a
  | .nil, _, a, _, _ => nomatch a
  | .prod .nil _, _, a, _, _ => nomatch a
  | .prod (.prod _ _) _, _, a, _, _ => nomatch a
  | .prod (.of _) .nil, _, a, _, _ => nomatch a
  | .prod (.of _) (.prod _ _), _, a, _, _ => nomatch a

/-- The applications that are images of rules of the grammar are those in which the functor
stands on the side its slash names. -/
theorem mem_range_toTypeDriven {l r c : Cat α}
    (g : Application (l.toTy τ) (r.toTy τ) (c.toTy τ)) :
    g ∈ Set.range (fun f : Rule (RuleSystem.application (α := α)) l r c ↦
        (toTypeDriven τ).onFunction (σ := .prod (.of l) (.of r)) (t := c) f) ↔
      Cat.Applies l r c := by
  constructor
  · rintro ⟨f, -⟩
    cases f with
    | forward β h => obtain rfl : β = [] := h; exact .inl ⟨_, rfl⟩
    | backward β h => obtain rfl : β = [] := h; exact .inr ⟨_, rfl⟩
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨.forward [] rfl, Subsingleton.elim (α := Application _ _ _) _ g⟩
    · exact ⟨.backward [] rfl, Subsingleton.elim (α := Application _ _ _) _ g⟩

variable {W : Cat α → Type}

/-- The applications over the categories in which the functor stands on the side its slash
names, as a sublanguage of type-driven application. -/
def directed : Sublanguage ((application (B := B)).comap (Cat.toTy τ))
  | .prod (.of l) (.of r), c => {_g | Cat.Applies l r c}
  | _, _ => ∅

/-- The image of the grammar of application in type-driven application is the directed
applications. -/
theorem range_toTypeDriven : (toTypeDriven τ).range = directed τ := by
  funext σ c
  match σ with
  | .prod (.of l) (.of r) => exact Set.ext fun g ↦ mem_range_toTypeDriven τ g
  | .of _ => exact Set.ext fun f ↦ nomatch f
  | .nil => exact Set.ext fun f ↦ nomatch f
  | .prod .nil _ => exact Set.ext fun f ↦ nomatch f
  | .prod (.prod _ _) _ => exact Set.ext fun f ↦ nomatch f
  | .prod (.of _) .nil => exact Set.ext fun f ↦ nomatch f
  | .prod (.of _) (.prod _ _) => exact Set.ext fun f ↦ nomatch f

/-- The derivations of the grammar of application are the derivations by type-driven application
over the categories that the directed applications admit: every rule has its functor on the
side its slash names. -/
noncomputable def derivEquiv (σ : Signature (Cat α)) :
    (applicationGrammar α).Term W σ ≃
      {t : ((application (B := B)).comap (Cat.toTy τ)).Term W σ // (directed τ).Admits t} :=
  ((toTypeDriven τ).termEquivRange (toTypeDriven_injective τ) σ).trans
    (Equiv.subtypeEquivRight fun t ↦ by rw [range_toTypeDriven])

variable (D : B → Type)

/-- The map keeps the meanings of the rules. -/
theorem toTypeDriven_isExpansionOn :
    (toTypeDriven τ).IsExpansionOn (applicationStructure τ D)
      (Structure.comap (Cat.toTy τ)
        (inferInstance : (application (B := B)).Structure (Ty.Dom D))) :=
  LHom.ofMk₂_isExpansionOn nofun fun g _ _ ↦ by
    cases g with
    | forward β h => obtain rfl : β = [] := h; rfl
    | backward β h => obtain rfl : β = [] := h; rfl

variable {D}

/-- Corresponding derivations have the same value. -/
theorem realize_derivEquiv (ρ : ∀ {c : Cat α}, W c → (c.toTy τ).Dom D)
    {σ : Signature (Cat α)} (t : (applicationGrammar α).Term W σ) :
    (derivEquiv τ σ t : ((application (B := B)).comap (Cat.toTy τ)).Term W σ).realize
        (Structure.comap (Cat.toTy τ)
          (inferInstance : (application (B := B)).Structure (Ty.Dom D))) ρ =
      t.realize (applicationStructure τ D) ρ :=
  LHom.realize_onTerm (toTypeDriven_isExpansionOn τ D) ρ t

end CCG
