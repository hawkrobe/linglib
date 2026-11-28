/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Polarity.Operator.Basic
public import Linglib.Semantics.Negation.Strength.Hom
public import Linglib.Semantics.Embedding.NegRaising.Basic
public import Linglib.Semantics.Embedding.Preference.BestWorlds

/-!
# Operators from attitude predicates

*Doubt* is monotone decreasing and no stronger, and *deny* and negation over a neg-raising
attitude are anti-additive and no stronger. An adversative is anti-additive only modulo its
presupposition.

## References

* [gajewski-2007]
* [von-fintel-1999]
-/

@[expose] public section

namespace PolarityItem.Operator

open Negation Presupposition

/-- An accessibility relation over worlds, and the evaluation world. -/
structure Accessibility where
  /-- The worlds. -/
  W : Type
  /-- The accessibility relation. -/
  R : SetRel W W
  /-- The evaluation world. -/
  w : W

/-- The modal base of a neg-raising attitude and the alternatives into which the presupposition
of its complement projects. -/
structure Bases where
  /-- The worlds. -/
  W : Type
  /-- The modal base. -/
  R : SetRel W W
  /-- The alternatives into which the presupposition of the complement projects. -/
  H : SetRel W W

/-- The doxastic state, the domain, and the ordering source of an adversative attitude. -/
structure Attitude where
  /-- The worlds. -/
  W : Type
  /-- The doxastic state. -/
  dox : W → Set W
  /-- The domain. -/
  base : W → Set W
  /-- The ordering source. -/
  g : W → Set (Set W)

/-! ### The contexts as functions -/

/-- A verb of doubting, as a function of its complement. -/
abbrev Context.doubtVerb (p : Accessibility) : Set p.W → Prop := fun P ↦ p.w ∉ p.R.core P

/-- A verb of denying, as a function of its complement. -/
abbrev Context.denyVerb (p : Accessibility) : Set p.W → Prop := fun P ↦ p.w ∈ p.R.core Pᶜ

/-- Negation over a neg-raising attitude, as a function of the complement. -/
noncomputable abbrev Context.superordinateNegation (p : Bases) : Set p.W → p.W → Trivalent :=
  NegRaising.negation p.R p.H

/-- An adversative predicate, as a function of its complement. -/
noncomputable abbrev Context.adversative (p : Attitude) : Set p.W → p.W → Trivalent :=
  Desire.BestWorlds.regret p.dox p.base p.g

/-- A verb of doubting: the subject does not believe the complement. -/
def doubtVerb : Operator :=
  .classical ⟨Accessibility, fun p ↦ Set p.W, fun _ ↦ Prop, Context.doubtVerb⟩

/-- A verb of denying: the subject asserts the negation of the complement. -/
def denyVerb : Operator :=
  .classical ⟨Accessibility, fun p ↦ Set p.W, fun _ ↦ Prop, Context.denyVerb⟩

/-- Negation over a neg-raising attitude in a superordinate clause ([gajewski-2007]). -/
noncomputable def superordinateNegation : Operator :=
  .strawson ⟨Bases, fun p ↦ Set p.W, fun p ↦ p.W, Context.superordinateNegation⟩

/-- An adversative predicate, as in *sorry* and *regret* ([von-fintel-1999]). -/
noncomputable def adversative : Operator :=
  .strawson ⟨Attitude, fun p ↦ Set p.W, fun p ↦ p.W,
    Context.adversative⟩

private theorem monotone_mem_core {W : Type} {R : SetRel W W} {w : W} :
    Monotone fun P ↦ w ∈ R.core P :=
  fun _ _ hPQ hP ↦ SetRel.core_mono hPQ hP

private theorem map_inf_mem_core {W : Type} {R : SetRel W W} {w : W} (P Q : Set W) :
    (w ∈ R.core (P ⊓ Q)) = ((w ∈ R.core P) ⊓ (w ∈ R.core Q)) := by
  simp [SetRel.core_inter]

/-- Necessity does not preserve joins at a world that accesses two worlds. -/
private theorem not_map_sup_mem_core :
    ¬∀ P Q : Set Bool, (true ∈ SetRel.core (.univ : SetRel Bool Bool) (P ⊔ Q)) =
      ((true ∈ SetRel.core (.univ : SetRel Bool Bool) P) ⊔
        (true ∈ SetRel.core (.univ : SetRel Bool Bool) Q)) := fun h ↦ by
  have := eq_iff_iff.1 (h {true} {false})
  simp only [SetRel.mem_core, Set.mem_union, Set.mem_singleton_iff, sup_Prop_eq] at this
  exact (this.1 fun b _ ↦ by cases b <;> simp).elim
    (fun h ↦ absurd (h (b := false) trivial) (by decide))
    fun h ↦ absurd (h (b := true) trivial) (by decide)

theorem holds_doubtVerb_iff {s : Negation.Strength} :
    doubtVerb.Holds s ↔ s ≤ .monotoneDecreasing :=
  forall_hasStrength_iff_le_monotoneDecreasing
    (g := fun p : Accessibility ↦ fun P ↦ p.w ∈ p.R.core P) (fun _ ↦ rfl)
    (fun _ ↦ monotone_mem_core) ⟨⟨Bool, .univ, true⟩, not_map_sup_mem_core⟩

theorem holds_denyVerb_iff {s : Negation.Strength} :
    denyVerb.Holds s ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Accessibility ↦ fun P ↦ p.w ∈ p.R.core P) (fun _ ↦ rfl)
    (fun _ ↦ map_inf_mem_core) ⟨⟨Bool, .univ, true⟩, not_map_sup_mem_core⟩

/-- Negation over a neg-raising attitude is anti-additive. It is not antimorphic, since it is
false of every complement where the modal base is empty. -/
theorem holds_superordinateNegation_iff {s : Negation.Strength} :
    superordinateNegation.Holds s ↔ s ≤ .antiAdditive :=
  holds_iff_le (fun p ↦ NegRaising.posExt_negation_sup p.R p.H) fun s hs h ↦ by
    obtain rfl : s = .antimorphic := by revert hs; cases s <;> decide
    have := (h ⟨Unit, ∅, ∅⟩).map_bot
    simpa [NegRaising.posExt_negation] using congrArg (() ∈ ·) this

theorem not_isStrawsonUE_doubtVerb : ¬ doubtVerb.IsStrawsonUE :=
  not_forall.2 ⟨⟨Bool, .univ, true⟩, fun h ↦ h (bot_le (a := ⊤))
    (fun hc ↦ Set.notMem_empty _ (hc (Set.mem_univ (true, true)))) fun _ _ ↦ trivial⟩

theorem not_isStrawsonUE_denyVerb : ¬ denyVerb.IsStrawsonUE :=
  not_forall.2 ⟨⟨Bool, .univ, true⟩, fun h ↦
    h (bot_le (a := ⊤)) (fun _ _ ↦ Set.notMem_empty _) (Set.mem_univ (true, true))
      (Set.mem_univ true)⟩

theorem not_isStrawsonUE_superordinateNegation :
    ¬ superordinateNegation.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, .univ, .univ⟩, Presupposition.not_isStrawsonUE (w := ())
    (Set.empty_subset Set.univ)
    (by simp [NegRaising.negation, NegRaising.box_eq_false_iff, ModalLogic.Box])
    (by simp [NegRaising.negation, NegRaising.box, ModalLogic.Box])⟩

theorem not_isStrawsonUE_adversative : ¬ adversative.IsStrawsonUE :=
  not_forall.2 ⟨⟨Fin 3, fun _ ↦ {0}, fun _ ↦ .univ, fun _ ↦ {{1}}⟩,
    Desire.BestWorlds.not_isStrawsonUE_regret⟩

theorem isStrawsonAntiAdditive_adversative : adversative.IsStrawsonAntiAdditive :=
  fun p ↦ Desire.BestWorlds.isStrawsonAntiAdditive_regret p.dox p.base p.g

theorem isStrawsonDE_adversative : adversative.IsStrawsonDE :=
  isStrawsonAntiAdditive_adversative.isStrawsonDE

theorem not_holds_adversative : ¬ adversative.Holds .monotoneDecreasing := fun h ↦
  Desire.BestWorlds.not_antitone_posExt_regret fun _ _ hab ↦
    h ⟨Bool, fun _ ↦ {true}, fun _ ↦ .univ, fun _ ↦ {{false}}⟩ hab

end PolarityItem.Operator
