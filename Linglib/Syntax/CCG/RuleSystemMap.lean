/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Comap
public import Linglib.Syntax.CCG.Semantics

/-!
# The grammar as a function of the rule system

A combinatory categorial grammar is given by its atoms, their semantic types, and a rule system.
The rule systems are ordered by what they permit, and the grammar is monotone in the rule
system: where one permits what another does, the rules of the second are rules of the first,
with the same meanings. A derivation of the smaller grammar is therefore a derivation of the
larger with the same value.

## Main definitions

* `CCG.Rule.map`: a rule of a rule system, as a rule of one that permits it.
* `CCG.grammarMap`: the map of grammars along an inclusion of rule systems.

## Main results

* `CCG.grammarMap_isExpansionOn`: the map keeps the meanings of the rules.
* `CCG.realize_grammarMap`: a derivation has the same value in the larger grammar.

## References

* [steedman-2000]
* [baldridge-2002]
-/

@[expose] public section

open ManySorted ManySorted.Language Interpreter

namespace CCG

variable {α : Type*} {B : Type} {R R' : RuleSystem α}

/-- A rule of a rule system, as a rule of a rule system that permits what the first does. -/
def Rule.map (h : R ≤ R') : {l r c : Cat α} → Rule R l r c → Rule R' l r c
  | _, _, _, .forward β hβ => .forward β (h _ _ _ hβ)
  | _, _, _, .backward β hβ => .backward β (h _ _ _ hβ)

/-- The map of grammars along an inclusion of rule systems. -/
def grammarMap (h : R ≤ R') : grammar R →ᴸ grammar R' :=
  LHom.ofMk₂ nofun (Rule.map h)

variable (τ : α → Ty B) (D : B → Type)

/-- The map of grammars keeps the meanings of the rules. -/
theorem grammarMap_isExpansionOn (h : R ≤ R') :
    (grammarMap h).IsExpansionOn
      (inferInstance : (grammar R).Structure fun c ↦ (c.toTy τ).Dom D)
      (inferInstance : (grammar R').Structure fun c ↦ (c.toTy τ).Dom D) :=
  LHom.ofMk₂_isExpansionOn nofun fun g _ _ ↦ by cases g <;> rfl

variable {τ D} {W : Cat α → Type*}

/-- A derivation has the same value in the grammar of a rule system that permits more. -/
theorem realize_grammarMap (h : R ≤ R') (ρ : ∀ {c : Cat α}, W c → (c.toTy τ).Dom D)
    {σ : Signature (Cat α)} (t : (grammar R).Term W σ) :
    ((grammarMap h).onTerm t).realize
        (inferInstance : (grammar R').Structure fun c ↦ (c.toTy τ).Dom D) ρ =
      t.realize (inferInstance : (grammar R).Structure fun c ↦ (c.toTy τ).Dom D) ρ :=
  LHom.realize_onTerm (grammarMap_isExpansionOn τ D h) ρ t

end CCG
