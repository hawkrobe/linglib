/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Polarity.Operator.Basic
public import Linglib.Semantics.Negation.Strength.Hom
public import Linglib.Semantics.Tense.Before
public import Linglib.Semantics.Tense.Since
public import Linglib.Semantics.Conditionals.Horizon

/-!
# Operators from subordinate clauses

A *before*-clause is anti-additive and no stronger. The antecedent of a conditional and temporal
*since* are anti-additive only modulo their presuppositions.

## References

* [anscombe-1964]
* [von-fintel-1999]
-/

@[expose] public section

namespace PolarityItem.Operator

open Negation Presupposition Tense

/-- A time line and the run times of a main clause. -/
structure MainClause where
  /-- The times. -/
  T : Type
  /-- The times are linearly ordered. -/
  [ord : LinearOrder T]
  /-- The run times of the main clause. -/
  A : NonemptyInterval T → Prop

attribute [instance] MainClause.ord

/-- The modal horizon and the consequent of a counterfactual. -/
structure Horizon where
  /-- The evaluation indices. -/
  I : Type
  /-- The worlds. -/
  W : Type
  /-- The modal horizon. -/
  horizon : I → Set W
  /-- The consequent. -/
  q : Set W

/-- A time line and the shift back to the reference time of *since*. -/
structure Ago where
  /-- The times. -/
  T : Type
  /-- The times are linearly ordered. -/
  [ord : LinearOrder T]
  /-- The shift back. -/
  ago : T → T

attribute [instance] Ago.ord

/-! ### The contexts as functions -/

/-- A *before*-clause, as a function of the clause. -/
abbrev Context.beforeClause (p : MainClause) : (NonemptyInterval p.T → Prop) → Prop :=
  beforeEver p.A

/-- A conditional, as a function of its antecedent. -/
noncomputable abbrev Context.conditionalAntecedent (p : Horizon) : Set p.W → p.I → Trivalent :=
  fun P ↦ Conditional.horizonCounterfactual p.horizon P p.q

/-- Temporal *since*, as a function of its clause. -/
noncomputable abbrev Context.sinceTemporal (p : Ago) : Set p.T → p.T → Trivalent := since p.ago

/-- A *before*-clause, on Anscombe's universal reading ([anscombe-1964]). -/
def beforeClause : Operator :=
  .classical ⟨MainClause, fun p ↦ NonemptyInterval p.T → Prop, fun _ ↦ Prop,
    Context.beforeClause⟩

/-- The antecedent of a conditional ([von-fintel-1999]). -/
noncomputable def conditionalAntecedent : Operator :=
  .strawson ⟨Horizon, fun p ↦ Set p.W, fun p ↦ p.I,
    Context.conditionalAntecedent⟩

/-- Temporal *since*. -/
noncomputable def sinceTemporal : Operator :=
  .strawson ⟨Ago, fun p ↦ Set p.T, fun p ↦ p.T, Context.sinceTemporal⟩

theorem holds_beforeClause_iff {s : Negation.Strength} :
    beforeClause.Holds s ↔ s ≤ .antiAdditive := by
  refine holds_iff_le (fun p ↦ beforeEver_sup p.A) fun s hs h ↦ ?_
  obtain rfl : s = .antimorphic := by revert hs; cases s <;> decide
  have := (h ⟨ℕ, ⊥⟩).map_bot
  simp [beforeEver] at this

theorem not_isStrawsonUE_beforeClause : ¬ beforeClause.IsStrawsonUE :=
  not_forall.2 ⟨⟨ℕ, (· = NonemptyInterval.pure 0)⟩, fun h ↦
    let ⟨t, _, ht⟩ := h (bot_le (a := ⊤))
      ⟨0, ⟨_, rfl, by simp⟩, fun _ ⟨_, hi, _⟩ ↦ hi.elim⟩
    lt_irrefl t (ht t ⟨NonemptyInterval.pure t, trivial, by simp⟩)⟩

theorem not_isStrawsonUE_conditionalAntecedent : ¬ conditionalAntecedent.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, Bool, fun _ ↦ .univ, {true}⟩,
    Conditional.not_isStrawsonUE_horizonCounterfactual⟩

theorem not_isStrawsonUE_sinceTemporal : ¬ sinceTemporal.IsStrawsonUE :=
  not_forall.2 ⟨⟨ℤ, (· - 5)⟩, not_isStrawsonUE_since⟩

theorem isStrawsonAntiAdditive_conditionalAntecedent :
    conditionalAntecedent.IsStrawsonAntiAdditive :=
  fun p ↦ Conditional.isStrawsonAntiAdditive_horizonCounterfactual p.horizon p.q

theorem isStrawsonDE_conditionalAntecedent : conditionalAntecedent.IsStrawsonDE :=
  isStrawsonAntiAdditive_conditionalAntecedent.isStrawsonDE

theorem not_holds_conditionalAntecedent :
    ¬ conditionalAntecedent.Holds .monotoneDecreasing := fun h ↦
  Conditional.not_antitone_posExt_horizonCounterfactual
    ((h ⟨Unit, Unit, fun _ ↦ .univ, .univ⟩))

theorem isStrawsonAntiAdditive_sinceTemporal : sinceTemporal.IsStrawsonAntiAdditive :=
  fun p ↦ isStrawsonAntiAdditive_since p.ago

theorem isStrawsonDE_sinceTemporal : sinceTemporal.IsStrawsonDE :=
  isStrawsonAntiAdditive_sinceTemporal.isStrawsonDE

theorem not_holds_sinceTemporal : ¬ sinceTemporal.Holds .monotoneDecreasing := fun h ↦
  not_antitone_posExt_since ((h ⟨ℤ, (· - 5)⟩))

end PolarityItem.Operator
