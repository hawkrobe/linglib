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
* `CCG.derived_applicationGrammar_lt`: without constants, the grammar of application derives
  strictly less than a grammar with a composition.

## Implementation notes

* The constants are arbitrary values of the domains, so the collapse is currying and says
  nothing of the combinators themselves. What composition, type raising and substitution derive
  with no other constant is a different question.
* The strictness result is about categories: nothing of the category `x/z` is derived. It does
  not say that the composite of two functions is underivable where some term of that category
  exists.

## TODO

* What the rules of composition, type raising and substitution derive without constants,
  against the terms of the lambda calculus in which every abstracted variable occurs.
* That composition of slashes of one direction, added to application over a lexicon whose
  categories take no functions as arguments, gives new derivations and no new orders of words.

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

/-! ### Without constants -/

section Strict

variable {x y z : α} {m₁ m₂ : Modality}

/-- No rule of application combines two of the categories `x/y` and `y/z` over atoms. -/
private theorem not_applies {a b c : Cat α}
    (ha : a = .slash .right (.atom x) m₁ (.atom y) ∨ a = .slash .right (.atom y) m₂ (.atom z))
    (hb : b = .slash .right (.atom x) m₁ (.atom y) ∨ b = .slash .right (.atom y) m₂ (.atom z)) :
    ¬Cat.Applies a b c := by
  rintro (⟨m, h⟩ | ⟨m, h⟩) <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases h

/-- Every sort of a shape is one of the categories `x/y` and `y/z`. -/
private def Among (x y z : α) (m₁ m₂ : Modality) : Signature (Cat α) → Prop
  | .nil => True
  | .of s => s = .slash .right (.atom x) m₁ (.atom y) ∨ s = .slash .right (.atom y) m₂ (.atom z)
  | .prod σ σ' => Among x y z m₁ m₂ σ ∧ Among x y z m₁ m₂ σ'

/-- A term of the grammar of application over two argument places of categories `x/y` and `y/z`,
without constants, is one of the places: no rule applies. -/
private theorem among_of_term : ∀ {σ : Signature (Cat α)}
    (_ : (applicationGrammar α).Term (fun s ↦ PEmpty.{1} ⊕
      (Signature.prod (.of (.slash .right (.atom x) m₁ (.atom y)))
        (.of (.slash .right (.atom y) m₂ (.atom z)))).Place s) σ), Among x y z m₁ m₂ σ
  | _, .var (.inl e) => nomatch e
  | _, .var (.inr (.left .here)) => .inl rfl
  | _, .var (.inr (.right .here)) => .inr rfl
  | _, .func (σ := .prod (.of a) (.of b)) (t := c) f r => by
    obtain ⟨ha, hb⟩ := among_of_term r
    change Rule _ a b c at f
    refine absurd ?_ (not_applies (c := c) ha hb)
    cases f with
    | forward β h => obtain rfl : β = [] := h; exact .inl ⟨_, rfl⟩
    | backward β h => obtain rfl : β = [] := h; exact .inr ⟨_, rfl⟩
  | _, .func (σ := .nil) f _ => nomatch f
  | _, .func (σ := .of _) f _ => nomatch f
  | _, .func (σ := .prod .nil _) f _ => nomatch f
  | _, .func (σ := .prod (.prod _ _) _) f _ => nomatch f
  | _, .func (σ := .prod (.of _) .nil) f _ => nomatch f
  | _, .func (σ := .prod (.of _) (.prod _ _)) f _ => nomatch f
  | _, .prod a b => ⟨among_of_term a, among_of_term b⟩
  | _, .nil => trivial

variable (τ D)

/-- Without constants, the grammar of application derives no operation from the categories `x/y`
and `y/z` over distinct atoms to `x/z`: composition is not a derived operation of application. -/
theorem derived_applicationGrammar_eq_empty (hxy : x ≠ y) (hyz : y ≠ z) (m : Modality) :
    (applicationStructure τ D).derived (α := fun _ ↦ PEmpty.{1}) (fun {_} e ↦ e.elim)
        (.prod (.of (.slash .right (.atom x) m₁ (.atom y)))
          (.of (.slash .right (.atom y) m₂ (.atom z))))
        (.slash .right (.atom x) m (.atom z)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun G hG ↦ ?_
  obtain ⟨T, -⟩ := hG
  rcases among_of_term T with h | h
  · injection h with _ _ _ h'
    exact hyz (by injection h' with h'; exact h'.symm)
  · injection h with _ h' _ _
    exact hxy (by injection h')

/-- A rule system that permits the composition of `x/y` with `y/z` derives an operation from
them to `x/z`. -/
theorem derived_grammar_nonempty {R : RuleSystem α}
    (h : R (.atom x) ⟨.right, m₁, .atom y⟩ [⟨.right, m₂, .atom z⟩]) :
    ((inferInstance : (grammar R).Structure fun c ↦ (c.toTy τ).Dom D).derived
        (α := fun _ ↦ PEmpty.{1}) (fun {_} e ↦ e.elim)
        (.prod (.of (.slash .right (.atom x) m₁ (.atom y)))
          (.of (.slash .right (.atom y) m₂ (.atom z))))
        (.slash .right (.atom x) m₂ (.atom z))).Nonempty :=
  ⟨_, Structure.operations_le_derived _ _ _ _ ⟨(Rule.forward [⟨.right, m₂, .atom z⟩] h :
    Rule R (.slash .right (.atom x) m₁ (.atom y)) (.slash .right (.atom y) m₂ (.atom z))
      (.slash .right (.atom x) m₂ (.atom z))), rfl⟩⟩

/-- Without constants the grammar of application derives strictly less than the grammar of a
rule system that permits application and a composition over distinct atoms. -/
theorem derived_applicationGrammar_lt {R : RuleSystem α} (hR : RuleSystem.application ≤ R)
    (h : R (.atom x) ⟨.right, m₁, .atom y⟩ [⟨.right, m₂, .atom z⟩]) (hxy : x ≠ y)
    (hyz : y ≠ z) :
    (applicationStructure τ D).derived (α := fun _ ↦ PEmpty.{1}) (fun {_} e ↦ e.elim) <
      (inferInstance : (grammar R).Structure fun c ↦ (c.toTy τ).Dom D).derived
        (α := fun _ ↦ PEmpty.{1}) (fun {_} e ↦ e.elim) :=
  lt_of_le_of_ne (Structure.derived_le_of_isExpansionOn (grammarMap_isExpansionOn τ D hR))
    fun e ↦ by
      have hne := derived_grammar_nonempty τ D h
      rw [← e, derived_applicationGrammar_eq_empty τ D hxy hyz m₂] at hne
      exact Set.not_nonempty_empty hne

/-- The multimodal rule systems of degree at least one derive strictly more, without constants,
than the grammar of application. -/
theorem derived_applicationGrammar_lt_multimodal {degree : ℕ} (hd : 1 ≤ degree) (hxy : x ≠ y)
    (hyz : y ≠ z) :
    (applicationStructure τ D).derived (α := fun _ ↦ PEmpty.{1}) (fun {_} e ↦ e.elim) <
      (inferInstance : (grammar (RuleSystem.multimodal (α := α) degree)).Structure
        fun c ↦ (c.toTy τ).Dom D).derived (α := fun _ ↦ PEmpty.{1}) (fun {_} e ↦ e.elim) :=
  derived_applicationGrammar_lt τ D (m₁ := .diamond) (m₂ := .diamond)
    (RuleSystem.application_le_multimodal degree)
    ⟨hd, List.pairwise_singleton _ _, by simp⟩ hxy hyz

end Strict

end CCG
