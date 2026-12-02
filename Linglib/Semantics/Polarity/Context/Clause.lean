/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Presupposition.Strawson
public import Linglib.Semantics.Negation.Strength.Hom
public import Linglib.Semantics.Tense.Before
public import Linglib.Semantics.Tense.Since
public import Linglib.Semantics.Conditionals.Horizon

/-!
# Contexts from subordinate clauses

A *before*-clause is anti-additive and no stronger. The antecedent of a conditional and temporal
*since* are anti-additive only modulo their presuppositions.

## References

* [anscombe-1964]
* [von-fintel-1999]
-/

@[expose] public section

namespace PolarityItem.Context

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

/-- A *before*-clause, as a function of the clause. -/
abbrev beforeClause (p : MainClause) : (NonemptyInterval p.T → Prop) → Prop :=
  beforeEver p.A

/-- A conditional, as a function of its antecedent. -/
noncomputable abbrev conditionalAntecedent (p : Horizon) : Set p.W → p.I → Trivalent :=
  fun P ↦ Conditional.horizonCounterfactual p.horizon P p.q

/-- Temporal *since*, as a function of its clause. -/
noncomputable abbrev sinceTemporal (p : Ago) : Set p.T → p.T → Trivalent := since p.ago

/-- A *before*-clause is anti-additive and no stronger. -/
theorem hasStrength_beforeClause_iff {s : Negation.Strength} :
    (∀ p, HasStrength (beforeClause p) s) ↔ s ≤ .antiAdditive := by
  refine forall_hasStrength_iff_le (fun p ↦ beforeEver_sup p.A) fun s hs h ↦ ?_
  obtain rfl : s = .antimorphic := by revert hs; cases s <;> decide
  have := (h ⟨ℕ, ⊥⟩).map_bot
  simp [beforeEver] at this

theorem not_monotone_beforeClause : ¬ ∀ p, Monotone (beforeClause p) :=
  not_forall.2 ⟨⟨ℕ, (· = NonemptyInterval.pure 0)⟩, fun h ↦
    let ⟨t, _, ht⟩ := h (bot_le (a := ⊤))
      ⟨0, ⟨_, rfl, by simp⟩, fun _ ⟨_, hi, _⟩ ↦ hi.elim⟩
    lt_irrefl t (ht t ⟨NonemptyInterval.pure t, trivial, by simp⟩)⟩

theorem not_isStrawsonUE_conditionalAntecedent : ¬ ∀ p, IsStrawsonUE (conditionalAntecedent p) :=
  not_forall.2 ⟨⟨Unit, Bool, fun _ ↦ .univ, {true}⟩,
    Conditional.not_isStrawsonUE_horizonCounterfactual (i := ()) ⟨true, by simp⟩ (by simp)⟩

theorem not_isStrawsonUE_sinceTemporal : ¬ ∀ p, IsStrawsonUE (sinceTemporal p) :=
  not_forall.2 ⟨⟨ℤ, (· - 5)⟩, not_isStrawsonUE_since (t := 0) (by simp)⟩

/-- The antecedent of a conditional is anti-additive with its presupposition granted. -/
theorem isStrawsonAntiAdditive_conditionalAntecedent :
    ∀ p, IsStrawsonAntiAdditive (conditionalAntecedent p) :=
  fun p ↦ Conditional.isStrawsonAntiAdditive_horizonCounterfactual p.horizon p.q

theorem isStrawsonDE_conditionalAntecedent : ∀ p, IsStrawsonDE (conditionalAntecedent p) :=
  fun p ↦ (isStrawsonAntiAdditive_conditionalAntecedent p).isStrawsonDE

/-- With its presupposition counted, the antecedent of a conditional is not monotone decreasing. -/
theorem not_hasStrength_conditionalAntecedent :
    ¬ ∀ p, HasStrength (fun x ↦ Trivalent.posExt (conditionalAntecedent p x))
      .monotoneDecreasing := fun h ↦
  Conditional.not_antitone_posExt_horizonCounterfactual (i := ()) ⟨(), by simp⟩
    (h ⟨Unit, Unit, fun _ ↦ .univ, .univ⟩)

/-- Temporal *since* is anti-additive with its presupposition granted. -/
theorem isStrawsonAntiAdditive_sinceTemporal : ∀ p, IsStrawsonAntiAdditive (sinceTemporal p) :=
  fun p ↦ isStrawsonAntiAdditive_since p.ago

theorem isStrawsonDE_sinceTemporal : ∀ p, IsStrawsonDE (sinceTemporal p) :=
  fun p ↦ (isStrawsonAntiAdditive_sinceTemporal p).isStrawsonDE

/-- With its presupposition counted, temporal *since* is not monotone decreasing. -/
theorem not_hasStrength_sinceTemporal :
    ¬ ∀ p, HasStrength (fun x ↦ Trivalent.posExt (sinceTemporal p x)) .monotoneDecreasing := fun h ↦
  not_antitone_posExt_since _ (h ⟨ℤ, (· - 5)⟩)

end PolarityItem.Context
