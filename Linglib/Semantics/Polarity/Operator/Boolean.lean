/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Polarity.Operator.Basic
public import Linglib.Semantics.Negation.Strength.Hom

/-!
# Operators from the Boolean operations

Clausal negation is the complement, a positive assertion is the identity, and a *without*-phrase
is a relative complement. Negation holds every strength, the *without*-phrase the anti-additive
strength and no more, and the identity none.

## References

* [zwarts-1998]
-/

@[expose] public section

namespace PolarityItem.Operator

open Negation Presupposition

/-- A domain of individuals and a predicate over it. -/
structure Predicate where
  /-- The individuals. -/
  ι : Type
  /-- The predicate. -/
  A : Set ι

/-! ### The contexts as functions -/

/-- Clausal negation, as a function of the predicate it negates. -/
abbrev Context.negation (α : Type) : (α → Prop) → α → Prop := compl

/-- A positive assertion, the identity on the predicate. -/
abbrev Context.positiveAssertion (α : Type) : (α → Prop) → α → Prop := id

/-- A *without*-phrase, as a function of the predicate of the phrase. -/
abbrev Context.withoutClause (p : Predicate) : Set p.ι → Set p.ι := fun V ↦ p.A \ V

/-- Clausal negation: the complement. -/
def negation : Operator := .classical ⟨Type, fun α ↦ α → Prop, fun α ↦ α → Prop, Context.negation⟩

/-- A positive assertion places the identity over the item. -/
def positiveAssertion : Operator :=
  .classical ⟨Type, fun α ↦ α → Prop, fun α ↦ α → Prop, Context.positiveAssertion⟩

/-- A *without*-phrase: the matrix predicate holds without the predicate of the phrase. -/
def withoutClause : Operator :=
  .classical ⟨Predicate, fun p ↦ Set p.ι, fun p ↦ Set p.ι, Context.withoutClause⟩

theorem holds_negation (s : Negation.Strength) : negation.Holds s :=
  (show negation.Holds .antimorphic from fun _ ↦
    ⟨fun _ _ ↦ compl_sup, fun _ ↦ rfl⟩).of_le le_top

theorem holds_withoutClause_iff {s : Negation.Strength} :
    withoutClause.Holds s ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive (g := fun p : Predicate ↦ (p.A ⊓ ·))
    (fun _ ↦ funext fun _ ↦ sdiff_eq) (fun _ _ _ ↦ inf_inf_distrib_left _ _ _)
    ⟨⟨Unit, ∅⟩, fun h ↦ Set.empty_ne_univ (by simpa using h ∅)⟩

theorem not_isStrawsonUE_negation : ¬ negation.IsStrawsonUE :=
  not_forall.2 ⟨Unit, fun h ↦ h (bot_le (a := ⊤)) () id trivial⟩

theorem not_isStrawsonUE_withoutClause : ¬ withoutClause.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, Set.univ⟩, fun h ↦
    (h (bot_le (a := ⊤)) (Set.mem_sdiff_of_mem (Set.mem_univ ()) (Set.notMem_empty ()))).2 trivial⟩

/-- The identity is not downward entailing. -/
theorem not_holds_anti_positiveAssertion :
    ¬ positiveAssertion.Holds .monotoneDecreasing := fun h ↦
  (h Unit) (bot_le (a := ⊤)) () trivial

end PolarityItem.Operator
