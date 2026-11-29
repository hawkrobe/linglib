/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Comap
public import Linglib.Core.ModelTheory.ManySorted.Sublanguage
public import Linglib.Syntax.CCG.Semantics

/-!
# The lattice of rule systems

The rule systems are ordered by what they permit, and the grammar is monotone in the rule
system: where one permits what another does, the rules of the first are rules of the second,
with the same meanings, so a derivation of the smaller grammar is a derivation of the larger
with the same value.

The rule system that permits everything gives the grammar of the whole composition schema. A
rule system permits some of the rules of that grammar, and the rule systems are its
sublanguages: the two are isomorphic as orders, so the rule systems form the complete Boolean
algebra of sets of rules of the schema. The rules of the grammar of a rule system are the rules
of the schema it permits, and its derivations are the derivations of the schema all of whose
rules it permits. A language restricts the rules of the schema to certain categories or excludes
a kind of rule, and that is all the freedom it has.

## Main definitions

* `CCG.Rule.map`, `CCG.grammarMap`: a rule of a rule system as a rule of one that permits it,
  and the map of grammars along an inclusion of rule systems.
* `CCG.Rule.Permitted`: a rule system permits a rule of the schema.
* `CCG.RuleSystem.toSublanguage`, `CCG.RuleSystem.sublanguageIso`: the rules a rule system
  permits, and the isomorphism of the rule systems with the sublanguages of the schema.
* `CCG.Rule.equivPermitted`: the rules of a rule system are the rules of the schema it permits.
* `CCG.derivEquivTop`: the derivations of a rule system are the derivations of the schema it
  admits.

## Main results

* `CCG.realize_grammarMap`: a derivation has the same value in the larger grammar.
* `CCG.range_grammarMap_top`: the rules of a rule system, as rules of the schema, are those it
  permits.
* `CCG.admits_of_le`: a derivation a rule system admits is admitted by every one that permits
  what it does.

## Implementation notes

* The schema is composition of every degree, application being the case of degree zero. Type
  raising and substitution are not rules of it.

## TODO

* The string languages of the rule systems: that application alone gives the context-free
  languages, and how the languages of grammars with composition depend on restrictions on the
  target of a rule and on slash types.

## References

* [steedman-2000]
* [baldridge-2002]
* [kuhlmann-koller-satta-2015]
-/

@[expose] public section

open ManySorted ManySorted.Language Interpreter

namespace CCG

variable {α : Type*} {R R' : RuleSystem α}

/-! ### The grammar as a function of the rule system -/

section Map

variable {B : Type}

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

end Map

/-! ### Rule systems as sublanguages of the schema -/

/-- A rule system permits a rule of the schema. -/
def Rule.Permitted (R : RuleSystem α) : {l r c : Cat α} → Rule (⊤ : RuleSystem α) l r c → Prop
  | _, _, _, .forward (x := x) (y := y) (m := m) β _ => R x ⟨.right, m, y⟩ β
  | _, _, _, .backward (x := x) (y := y) (m := m) β _ => R x ⟨.left, m, y⟩ β

/-- A rule of the schema that a rule system permits, as a rule of the rule system. -/
def Rule.restrict : {l r c : Cat α} → (f : Rule (⊤ : RuleSystem α) l r c) → f.Permitted R →
    Rule R l r c
  | _, _, _, .forward β _, h => .forward β h
  | _, _, _, .backward β _, h => .backward β h

theorem Rule.permitted_map {l r c : Cat α} (f : Rule R l r c) :
    (Rule.map (le_top : R ≤ ⊤) f).Permitted R := by
  cases f with
  | forward β h => exact h
  | backward β h => exact h

/-- The rules of a rule system are the rules of the schema that it permits. -/
def Rule.equivPermitted (R : RuleSystem α) (l r c : Cat α) :
    Rule R l r c ≃ {f : Rule (⊤ : RuleSystem α) l r c // f.Permitted R} where
  toFun f := ⟨Rule.map le_top f, Rule.permitted_map f⟩
  invFun f := Rule.restrict f.1 f.2
  left_inv f := by cases f <;> rfl
  right_inv := fun ⟨f, _⟩ ↦ by cases f <;> rfl

/-- The rules of the schema that a rule system permits, as a sublanguage of its grammar. -/
def RuleSystem.toSublanguage (R : RuleSystem α) : Sublanguage (grammar (⊤ : RuleSystem α))
  | .prod (.of _) (.of _), _ => {f | Rule.Permitted R f}
  | _, _ => ∅

/-- The rule system that permits the rules of a sublanguage of the schema. -/
def RuleSystem.ofSublanguage (K : Sublanguage (grammar (⊤ : RuleSystem α))) : RuleSystem α :=
  fun x a β ↦
    match a with
    | ⟨.right, m, y⟩ => (Rule.forward (R := ⊤) (x := x) (y := y) (m := m) β trivial) ∈
        K (.prod (.of (.slash .right x m y)) (.of (y.pushArgs β))) (x.pushArgs β)
    | ⟨.left, m, y⟩ => (Rule.backward (R := ⊤) (x := x) (y := y) (m := m) β trivial) ∈
        K (.prod (.of (y.pushArgs β)) (.of (.slash .left x m y))) (x.pushArgs β)

theorem RuleSystem.toSublanguage_le_iff :
    R.toSublanguage ≤ R'.toSublanguage ↔ R ≤ R' := by
  constructor
  · rintro h x ⟨s, m, y⟩ β hR
    cases s
    · exact h (.prod (.of (y.pushArgs β)) (.of (.slash .left x m y))) (x.pushArgs β)
        (show Rule.backward (R := ⊤) β trivial ∈ R.toSublanguage _ _ from hR)
    · exact h (.prod (.of (.slash .right x m y)) (.of (y.pushArgs β))) (x.pushArgs β)
        (show Rule.forward (R := ⊤) β trivial ∈ R.toSublanguage _ _ from hR)
  · intro h σ c
    match σ with
    | .prod (.of l) (.of r) =>
      intro f hf
      change Rule _ l r c at f
      cases f with
      | forward β _ => exact h _ _ _ hf
      | backward β _ => exact h _ _ _ hf
    | .of _ => exact fun f ↦ nomatch f
    | .nil => exact fun f ↦ nomatch f
    | .prod .nil _ => exact fun f ↦ nomatch f
    | .prod (.prod _ _) _ => exact fun f ↦ nomatch f
    | .prod (.of _) .nil => exact fun f ↦ nomatch f
    | .prod (.of _) (.prod _ _) => exact fun f ↦ nomatch f

/-- The rule systems are the sublanguages of the grammar of the whole schema. -/
def RuleSystem.sublanguageIso :
    RuleSystem α ≃o Sublanguage (grammar (⊤ : RuleSystem α)) where
  toFun := RuleSystem.toSublanguage
  invFun := RuleSystem.ofSublanguage
  left_inv R := by
    funext x ⟨s, m, y⟩ β
    cases s <;> rfl
  right_inv K := by
    funext σ c
    match σ with
    | .prod (.of l) (.of r) =>
      refine Set.ext fun f ↦ ?_
      change Rule _ l r c at f
      cases f <;> exact Iff.rfl
    | .of _ => exact Set.ext fun f ↦ nomatch f
    | .nil => exact Set.ext fun f ↦ nomatch f
    | .prod .nil _ => exact Set.ext fun f ↦ nomatch f
    | .prod (.prod _ _) _ => exact Set.ext fun f ↦ nomatch f
    | .prod (.of _) .nil => exact Set.ext fun f ↦ nomatch f
    | .prod (.of _) (.prod _ _) => exact Set.ext fun f ↦ nomatch f
  map_rel_iff' := RuleSystem.toSublanguage_le_iff

theorem grammarMap_top_injective : ∀ ⦃σ : Signature (Cat α)⦄ ⦃c : Cat α⦄,
    Function.Injective ((grammarMap (le_top : R ≤ ⊤)).onFunction (σ := σ) (t := c))
  | .prod (.of l) (.of r), c =>
    Subtype.val_injective.comp (Rule.equivPermitted R l r c).injective
  | .of _, _ => fun f ↦ nomatch f
  | .nil, _ => fun f ↦ nomatch f
  | .prod .nil _, _ => fun f ↦ nomatch f
  | .prod (.prod _ _) _, _ => fun f ↦ nomatch f
  | .prod (.of _) .nil, _ => fun f ↦ nomatch f
  | .prod (.of _) (.prod _ _), _ => fun f ↦ nomatch f

/-- The image of the grammar of a rule system in the grammar of the schema is the rules it
permits. -/
theorem range_grammarMap_top :
    (grammarMap (le_top : R ≤ ⊤)).range = R.toSublanguage := by
  funext σ c
  match σ with
  | .prod (.of l) (.of r) =>
    refine Set.ext fun f ↦ ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨g, rfl⟩
      exact Rule.permitted_map g
    · exact ⟨Rule.restrict f hf,
        congrArg Subtype.val ((Rule.equivPermitted R l r c).right_inv ⟨f, hf⟩)⟩
  | .of _ => exact Set.ext fun f ↦ nomatch f
  | .nil => exact Set.ext fun f ↦ nomatch f
  | .prod .nil _ => exact Set.ext fun f ↦ nomatch f
  | .prod (.prod _ _) _ => exact Set.ext fun f ↦ nomatch f
  | .prod (.of _) .nil => exact Set.ext fun f ↦ nomatch f
  | .prod (.of _) (.prod _ _) => exact Set.ext fun f ↦ nomatch f

variable {W : Cat α → Type*}

/-- The derivations of the grammar of a rule system are the derivations of the schema all of
whose rules the rule system permits. -/
noncomputable def derivEquivTop (R : RuleSystem α) (σ : Signature (Cat α)) :
    (grammar R).Term W σ ≃
      {t : (grammar (⊤ : RuleSystem α)).Term W σ // R.toSublanguage.Admits t} :=
  ((grammarMap (le_top : R ≤ ⊤)).termEquivRange grammarMap_top_injective σ).trans
    (Equiv.subtypeEquivRight fun t ↦ by rw [range_grammarMap_top])

/-- A rule system that permits more admits more derivations of the schema. -/
theorem admits_of_le (h : R ≤ R') {σ : Signature (Cat α)}
    (t : (grammar (⊤ : RuleSystem α)).Term W σ) (ht : R.toSublanguage.Admits t) :
    R'.toSublanguage.Admits t :=
  Sublanguage.admits_mono (RuleSystem.toSublanguage_le_iff.2 h) t ht

end CCG
