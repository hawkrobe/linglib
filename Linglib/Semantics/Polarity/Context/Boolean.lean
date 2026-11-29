/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Presupposition.Strawson
public import Linglib.Semantics.Negation.Strength.Hom

/-!
# Contexts from the Boolean operations

Clausal negation is the complement, a positive assertion is the identity, and a *without*-phrase
is a relative complement. Negation holds every strength, the *without*-phrase the anti-additive
strength and no more, and the identity none.

## References

* [zwarts-1998]
-/

@[expose] public section

namespace PolarityItem.Context

open Negation Presupposition

/-- A domain of individuals and a predicate over it. -/
structure Predicate where
  /-- The individuals. -/
  ι : Type
  /-- The predicate. -/
  A : Set ι

/-- Clausal negation, as a function of the predicate it negates. -/
abbrev negation (α : Type) : (α → Prop) → α → Prop := compl

/-- A positive assertion, the identity on the predicate. -/
abbrev positiveAssertion (α : Type) : (α → Prop) → α → Prop := id

/-- A *without*-phrase, as a function of the predicate of the phrase. -/
abbrev withoutClause (p : Predicate) : Set p.ι → Set p.ι := fun V ↦ p.A \ V

/-- Clausal negation has every strength of negation. -/
theorem hasStrength_negation (s : Negation.Strength) : ∀ α, HasStrength (negation α) s :=
  fun α ↦ (show HasStrength (negation α) .antimorphic from
    ⟨fun _ _ ↦ compl_sup, fun _ ↦ rfl⟩).of_le le_top

/-- A *without*-phrase is anti-additive and no stronger. -/
theorem hasStrength_withoutClause_iff {s : Negation.Strength} :
    (∀ p, HasStrength (withoutClause p) s) ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive (g := fun p : Predicate ↦ (p.A ⊓ ·))
    (fun _ ↦ funext fun _ ↦ sdiff_eq) (fun _ _ _ ↦ inf_inf_distrib_left _ _ _)
    ⟨⟨Unit, ∅⟩, fun h ↦ Set.empty_ne_univ (by simpa using h ∅)⟩

theorem not_monotone_negation : ¬ ∀ α, Monotone (negation α) :=
  not_forall.2 ⟨Unit, fun h ↦ h (bot_le (a := ⊤)) () id trivial⟩

theorem not_monotone_withoutClause : ¬ ∀ p, Monotone (withoutClause p) :=
  not_forall.2 ⟨⟨Unit, Set.univ⟩, fun h ↦
    (h (bot_le (a := ⊤)) (Set.mem_sdiff_of_mem (Set.mem_univ ()) (Set.notMem_empty ()))).2 trivial⟩

/-- The identity is not downward entailing. -/
theorem not_hasStrength_positiveAssertion :
    ¬ ∀ α, HasStrength (positiveAssertion α) .monotoneDecreasing := fun h ↦
  (h Unit) (bot_le (a := ⊤)) () trivial

end PolarityItem.Context
