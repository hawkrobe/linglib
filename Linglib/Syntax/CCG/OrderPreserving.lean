/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Composition.Parse
public import Linglib.Syntax.CCG.Application

/-!
# Composition that preserves the order of words

A composition is *harmonic* when the argument it passes on looks the way the primary slash does.
A category is *first-order* when none of its arguments is a function. Over a lexicon of
first-order categories, harmonic composition added to application gives new derivations and no
new orders of words: a derivation of an atomic category that uses harmonic composition has a
derivation by application alone over the same words in the same order, with the same meaning.

The proof gives each derivation of a function category a property by recursion on its category:
applied to derivations by application of its arguments, on the sides its slashes name, it is
again such a derivation, and at an atom it is equivalent to a derivation by application. A
derivation by application has the property, the property is kept by equivalence, and each rule
keeps it, composition because applying a composite to an argument is applying twice.

## Main definitions

* `CCG.RuleSystem.harmonic`: application and harmonic composition of one argument.
* `CCG.Cat.FirstOrder`: no argument of the category is a function.
* `CCG.Derivation.Equivalent`: two derivations have the same words in the same order and the
  same meaning whatever the words mean.

## Main results

* `CCG.exists_application_equivalent`: over first-order categories, a derivation of an atomic
  category with harmonic composition is equivalent to one by application alone.
* `CCG.meanings_harmonic_eq_application`: so the two grammars give every string the same
  meanings at an atomic category.

## Implementation notes

* Composition passes on one argument. The statement for composition of higher degree, whose
  arguments all look the way the primary slash does, is not proved.
* The hypothesis is on the categories of the words: each is first-order. The categories that a
  derivation builds from them are then first-order as well.

## TODO

* Composition of higher degree, and a grammar with a category that takes a function as its
  argument in which harmonic composition gives an order of words that application does not.
  The source restricts the claim to grammars without such categories.

## References

* [steedman-2000]
-/

@[expose] public section

open ManySorted ManySorted.Language Interpreter

namespace CCG

variable {α : Type} {W : Cat α → Type} {R R' : RuleSystem α}

namespace Derivation

/-- The leaves of a derivation with their categories, from left to right. -/
def leaves : {c : Cat α} → Derivation W R c → List (Σ c, W c)
  | _, .lex c w => [⟨c, w⟩]
  | _, .node _ d₁ d₂ => leaves d₁ ++ leaves d₂

/-- A derivation, as a derivation of a rule system that permits what its own does. -/
def mapRules (h : R ≤ R') : {c : Cat α} → Derivation W R c → Derivation W R' c
  | _, .lex c w => .lex c w
  | _, .node ru d₁ d₂ => .node (ru.map h) (mapRules h d₁) (mapRules h d₂)

@[simp]
theorem leaves_mapRules (h : R ≤ R') : ∀ {c : Cat α} (d : Derivation W R c),
    (d.mapRules h).leaves = d.leaves
  | _, .lex _ _ => rfl
  | _, .node _ d₁ d₂ => congrArg₂ (· ++ ·) (leaves_mapRules h d₁) (leaves_mapRules h d₂)

@[simp]
theorem realize_mapRules (h : R ≤ R') {B : Type} (τ : α → Ty B) {D : B → Type}
    (ρ : ∀ c, W c → (c.toTy τ).Dom D) : ∀ {c : Cat α} (d : Derivation W R c),
    (d.mapRules h).realize τ ρ = d.realize τ ρ
  | _, .lex _ _ => rfl
  | _, .node ru d₁ d₂ => by
    rw [mapRules, realize_node, realize_node, realize_mapRules h τ ρ d₁,
      realize_mapRules h τ ρ d₂]
    cases ru <;> rfl

/-- Two derivations are equivalent when they have the same words in the same order and the same
meaning whatever the words mean. -/
def Equivalent {c : Cat α} (d d' : Derivation W R c) : Prop :=
  d.leaves = d'.leaves ∧ ∀ {B : Type} (τ : α → Ty B) (D : B → Type)
    (ρ : ∀ c, W c → (c.toTy τ).Dom D), d.realize τ ρ = d'.realize τ ρ

theorem Equivalent.refl {c : Cat α} (d : Derivation W R c) : d.Equivalent d :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

theorem Equivalent.symm {c : Cat α} {d d' : Derivation W R c} (h : d.Equivalent d') :
    d'.Equivalent d :=
  ⟨h.1.symm, fun τ D ρ ↦ (h.2 τ D ρ).symm⟩

theorem Equivalent.trans {c : Cat α} {d d' d'' : Derivation W R c} (h : d.Equivalent d')
    (h' : d'.Equivalent d'') : d.Equivalent d'' :=
  ⟨h.1.trans h'.1, fun τ D ρ ↦ (h.2 τ D ρ).trans (h'.2 τ D ρ)⟩

theorem Equivalent.node_left {l r c : Cat α} (ru : Rule R l r c) {d d' : Derivation W R l}
    (h : d.Equivalent d') (e : Derivation W R r) :
    (Derivation.node ru d e).Equivalent (.node ru d' e) :=
  ⟨congrArg (· ++ e.leaves) h.1, fun τ D ρ ↦ by rw [realize_node, realize_node, h.2 τ D ρ]⟩

theorem Equivalent.node_right {l r c : Cat α} (ru : Rule R l r c) (d : Derivation W R l)
    {e e' : Derivation W R r} (h : e.Equivalent e') :
    (Derivation.node ru d e).Equivalent (.node ru d e') :=
  ⟨congrArg (d.leaves ++ ·) h.1, fun τ D ρ ↦ by rw [realize_node, realize_node, h.2 τ D ρ]⟩

end Derivation

/-- Application, and composition of one argument that looks the way the primary slash does. -/
def RuleSystem.harmonic : RuleSystem α :=
  fun _ a β ↦ β = [] ∨ ∃ b, β = [b] ∧ b.side = a.side

theorem RuleSystem.application_le_harmonic :
    RuleSystem.application ≤ RuleSystem.harmonic (α := α) :=
  fun _ _ _ h ↦ .inl h

/-- A category is first-order: none of its arguments is a function. -/
def Cat.FirstOrder : Cat α → Prop
  | .atom _ => True
  | .slash _ x _ (.atom _) => FirstOrder x
  | .slash _ _ _ (.slash _ _ _ _) => False

/-- A derivation by application, as a derivation with harmonic composition. -/
private abbrev up {c : Cat α} (e : Derivation W RuleSystem.application c) :
    Derivation W RuleSystem.harmonic c :=
  e.mapRules RuleSystem.application_le_harmonic

/-- Forward application in the harmonic rule system. -/
private abbrev fa {x : Cat α} {m : Modality} {y : Cat α}
    (d : Derivation W RuleSystem.harmonic (.slash .right x m y))
    (e : Derivation W RuleSystem.harmonic y) : Derivation W RuleSystem.harmonic x :=
  .node (Rule.forward [] (.inl rfl) : Rule RuleSystem.harmonic (.slash .right x m y) y x) d e

/-- Backward application in the harmonic rule system. -/
private abbrev ba {x : Cat α} {m : Modality} {y : Cat α}
    (e : Derivation W RuleSystem.harmonic y)
    (d : Derivation W RuleSystem.harmonic (.slash .left x m y)) :
    Derivation W RuleSystem.harmonic x :=
  .node (Rule.backward [] (.inl rfl) : Rule RuleSystem.harmonic y (.slash .left x m y) x) e d

/-- A derivation, applied to derivations by application of its arguments on the sides its
slashes name, is equivalent to a derivation by application. -/
private def Sat : (X : Cat α) → Derivation W RuleSystem.harmonic X → Prop
  | .atom a, d => ∃ e : Derivation W RuleSystem.application (.atom a), (up e).Equivalent d
  | .slash .right X _ (.atom y), d =>
    ∀ e : Derivation W RuleSystem.application (.atom y), Sat X (fa d (up e))
  | .slash .left X _ (.atom y), d =>
    ∀ e : Derivation W RuleSystem.application (.atom y), Sat X (ba (up e) d)
  | .slash _ _ _ (.slash _ _ _ _), _ => True

private theorem sat_congr : ∀ (X : Cat α) {d d' : Derivation W RuleSystem.harmonic X},
    d.Equivalent d' → Sat X d → Sat X d'
  | .atom _, _, _, h, ⟨e, he⟩ => ⟨e, he.trans h⟩
  | .slash .right X _ (.atom _), _, _, h, hs => fun e ↦
    sat_congr X (Derivation.Equivalent.node_left _ h _) (hs e)
  | .slash .left X _ (.atom _), _, _, h, hs => fun e ↦
    sat_congr X (Derivation.Equivalent.node_right _ _ h) (hs e)
  | .slash .right _ _ (.slash _ _ _ _), _, _, _, _ => trivial
  | .slash .left _ _ (.slash _ _ _ _), _, _, _, _ => trivial

private theorem sat_up : ∀ (X : Cat α), X.FirstOrder →
    ∀ a : Derivation W RuleSystem.application X, Sat X (up a)
  | .atom _, _, a => ⟨a, .refl _⟩
  | .slash .right X m (.atom y), hX, a => fun e ↦
    sat_up X hX (.node (Rule.forward [] rfl :
      Rule RuleSystem.application (.slash .right X m (.atom y)) (.atom y) X) a e)
  | .slash .left X m (.atom y), hX, a => fun e ↦
    sat_up X hX (.node (Rule.backward [] rfl :
      Rule RuleSystem.application (.atom y) (.slash .left X m (.atom y)) X) e a)
  | .slash _ _ _ (.slash _ _ _ _), hX, _ => hX.elim

private theorem sat (hW : ∀ c, W c → c.FirstOrder) : ∀ {c : Cat α}
    (d : Derivation W RuleSystem.harmonic c), c.FirstOrder ∧ Sat c d
  | _, .lex c w => ⟨hW c w, sat_up c (hW c w) (.lex c w)⟩
  | _, .node ru d₁ d₂ => by
    obtain ⟨h₁, s₁⟩ := sat hW d₁
    obtain ⟨h₂, s₂⟩ := sat hW d₂
    cases ru with
    | @forward x y m β h =>
      cases y with
      | slash _ _ _ _ => exact h₁.elim
      | atom y =>
        rcases h with rfl | ⟨⟨side, n, z⟩, rfl, hb⟩
        · obtain ⟨e, he⟩ := s₂
          exact ⟨h₁, sat_congr x (Derivation.Equivalent.node_right _ d₁ he) (s₁ e)⟩
        · obtain rfl : side = .right := hb
          cases z with
          | slash _ _ _ _ => exact h₂.elim
          | atom z =>
            refine ⟨h₁, fun e ↦ ?_⟩
            obtain ⟨e', he'⟩ := s₂ e
            refine sat_congr x ?_ (s₁ e')
            refine (Derivation.Equivalent.node_right _ d₁ he').trans
              ⟨(List.append_assoc ..).symm, fun _ _ _ ↦ rfl⟩
    | @backward x y m β h =>
      cases y with
      | slash _ _ _ _ => exact h₂.elim
      | atom y =>
        rcases h with rfl | ⟨⟨side, n, z⟩, rfl, hb⟩
        · obtain ⟨e, he⟩ := s₁
          exact ⟨h₂, sat_congr x (Derivation.Equivalent.node_left _ he d₂) (s₂ e)⟩
        · obtain rfl : side = .left := hb
          cases z with
          | slash _ _ _ _ => exact h₁.elim
          | atom z =>
            refine ⟨h₂, fun e ↦ ?_⟩
            obtain ⟨e', he'⟩ := s₁ e
            refine sat_congr x ?_ (s₂ e')
            refine (Derivation.Equivalent.node_left _ he' d₂).trans
              ⟨List.append_assoc .., fun _ _ _ ↦ rfl⟩

/-- Over first-order categories, harmonic composition gives no new orders of words: a derivation
of an atomic category that uses it has a derivation by application alone, over the same words
in the same order and with the same meaning. -/
theorem exists_application_equivalent (hW : ∀ c, W c → c.FirstOrder) {a : α}
    (d : Derivation W RuleSystem.harmonic (.atom a)) :
    ∃ e : Derivation W RuleSystem.application (.atom a),
      (e.mapRules RuleSystem.application_le_harmonic).Equivalent d :=
  (sat hW d).2

/-! ### The meanings of a string -/

namespace Derivation

@[simp]
theorem leaves_toDeriv : ∀ {c : Cat α} (d : Derivation W R c), d.toDeriv.leaves = d.leaves
  | _, .lex _ _ => rfl
  | _, .node ru d₁ d₂ => by
    show (Deriv.binary ru d₁.toDeriv d₂.toDeriv).leaves = d₁.leaves ++ d₂.leaves
    rw [Term.leaves_binary, leaves_toDeriv d₁, leaves_toDeriv d₂]

/-- The derivations that the terms of a shape are. -/
def ofTerm : {σ : Signature (Cat α)} → (grammar R).Term W σ →
    σ.Interpret (Derivation W R)
  | _, .var w => .lex _ w
  | _, .func (σ := .prod (.of _) (.of _)) f t => .node f (ofTerm t).1 (ofTerm t).2
  | _, .func (σ := .nil) f _ => nomatch f
  | _, .func (σ := .of _) f _ => nomatch f
  | _, .func (σ := .prod .nil _) f _ => nomatch f
  | _, .func (σ := .prod (.prod _ _) _) f _ => nomatch f
  | _, .func (σ := .prod (.of _) .nil) f _ => nomatch f
  | _, .func (σ := .prod (.of _) (.prod _ _)) f _ => nomatch f
  | _, .prod a b => (ofTerm a, ofTerm b)
  | _, .nil => ⟨⟩

theorem ofArgs_map_toDeriv_ofTerm : ∀ {σ : Signature (Cat α)} (t : (grammar R).Term W σ),
    Term.ofArgs σ (Signature.Interpret.map (fun _ d ↦ d.toDeriv) σ (ofTerm t)) = t
  | _, .var _ => rfl
  | _, .func (σ := .prod (.of _) (.of _)) f t =>
    congrArg (Term.func f) (ofArgs_map_toDeriv_ofTerm t)
  | _, .func (σ := .nil) f _ => nomatch f
  | _, .func (σ := .of _) f _ => nomatch f
  | _, .func (σ := .prod .nil _) f _ => nomatch f
  | _, .func (σ := .prod (.prod _ _) _) f _ => nomatch f
  | _, .func (σ := .prod (.of _) .nil) f _ => nomatch f
  | _, .func (σ := .prod (.of _) (.prod _ _)) f _ => nomatch f
  | _, .prod a b => congrArg₂ Term.prod (ofArgs_map_toDeriv_ofTerm a) (ofArgs_map_toDeriv_ofTerm b)
  | _, .nil => rfl

/-- A derivation of the grammar of a rule system is the image of a derivation. -/
theorem toDeriv_ofTerm {c : Cat α} (d : (grammar R).Deriv W c) : (ofTerm d).toDeriv = d :=
  ofArgs_map_toDeriv_ofTerm d

end Derivation

/-- Over first-order categories, harmonic composition gives a string no meaning at an atomic
category that application does not give it: the two grammars relate the same strings to the same
meanings. -/
theorem meanings_harmonic_eq_application (hW : ∀ c, W c → c.FirstOrder) {Lx : Type}
    (lex : Lx → List (Sigma W)) {B : Type} (τ : α → Ty B) (D : B → Type)
    (ρ : ∀ {c : Cat α}, W c → (c.toTy τ).Dom D) (ws : List Lx) (a : α) :
    meanings lex (inferInstance : (grammar (RuleSystem.harmonic (α := α))).Structure
        fun c ↦ (c.toTy τ).Dom D) ρ ws (.atom a) =
      meanings lex (inferInstance : (grammar (RuleSystem.application (α := α))).Structure
        fun c ↦ (c.toTy τ).Dom D) ρ ws (.atom a) := by
  refine Set.Subset.antisymm ?_
    (meanings_subset_of_isExpansionOn
      (grammarMap_isExpansionOn τ D RuleSystem.application_le_harmonic) ws _)
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨e, he⟩ := exists_application_equivalent hW (Derivation.ofTerm d)
  refine ⟨e.toDeriv, ?_, ?_⟩
  · have := he.1
    rw [Derivation.leaves_mapRules, ← Derivation.leaves_toDeriv,
      ← Derivation.leaves_toDeriv (Derivation.ofTerm d), Derivation.toDeriv_ofTerm] at this
    rwa [this]
  · have := he.2 τ D fun c w ↦ ρ w
    rw [Derivation.realize_mapRules] at this
    exact this.trans (congrArg (fun t : (grammar _).Deriv W _ ↦ t.realize _ _)
      (Derivation.toDeriv_ofTerm d))

end CCG
