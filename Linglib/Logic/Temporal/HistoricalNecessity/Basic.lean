/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Temporal.HistoricalNecessity.Defs
public import Mathlib.Logic.Function.DependsOn

/-!
# Tense and historical necessity: the satisfaction clauses

Each connective of the language of tense and necessity has its expected truth conditions: the
derived tenses and possibilities are possibility along the relation of their dual.

On a T × W frame historical necessity quantifies over the historical alternatives of the world
at the time. Since historical equivalence is antitone in the time, a step into the future
followed by a step to a historical alternative is a step to an alternative followed by a step
into the future.

## Main results

* `Temporal.Formula.sat_Fut`, `Temporal.Formula.sat_Pst`, `Temporal.Formula.sat_poss`: the dual
  operators are possibility.
* `Temporal.Formula.dependsOn_sat`: truth depends only on the valuation of the atoms that occur.
* `Temporal.TWFrame.future_comp_historical_subset`: on a T × W frame a future step followed by a
  step to an alternative is a step to an alternative followed by a future step.

## References

* [thomason-1984]
* [von-kutschera-1997]
-/

@[expose] public section

open ModalLogic
open scoped SetRel

namespace Temporal

namespace Formula

variable {M Atom I : Type*} {F : SetRel I I} {R : M → SetRel I I} {V : Atom → I → Prop}
  {a b : Formula M Atom} {m : M} {i : I}

@[simp] theorem sat_atom {p : Atom} : (atom p : Formula M Atom).Sat F R V i ↔ V p i := Iff.rfl

@[simp] theorem sat_neg : a.neg.Sat F R V i ↔ ¬ a.Sat F R V i := Iff.rfl

@[simp] theorem sat_and : (a.and b).Sat F R V i ↔ a.Sat F R V i ∧ b.Sat F R V i := Iff.rfl

@[simp] theorem sat_G : a.G.Sat F R V = □[F] (a.Sat F R V) := rfl

@[simp] theorem sat_H : a.H.Sat F R V = □[F.inv] (a.Sat F R V) := rfl

@[simp] theorem sat_nec : (a.nec m).Sat F R V = □[R m] (a.Sat F R V) := rfl

@[simp] theorem sat_Fut : a.Fut.Sat F R V = ◇[F] (a.Sat F R V) := compl_box_compl F _

@[simp] theorem sat_Pst : a.Pst.Sat F R V = ◇[F.inv] (a.Sat F R V) :=
  compl_box_compl F.inv _

@[simp] theorem sat_poss : (a.poss m).Sat F R V = ◇[R m] (a.Sat F R V) :=
  compl_box_compl (R m) _

@[simp] theorem sat_imp : (a.imp b).Sat F R V i ↔ (a.Sat F R V i → b.Sat F R V i) := by
  simp only [Formula.imp, sat_neg, sat_and, not_and, not_not]

@[simp] theorem sat_or : (a.or b).Sat F R V i ↔ (a.Sat F R V i ∨ b.Sat F R V i) := by
  simp only [Formula.or, sat_neg, sat_and, not_and_or, not_not]

/-- The truth of a formula at a point depends only on the valuation of the atoms that occur in
it. -/
theorem dependsOn_sat (a : Formula M Atom) : DependsOn (fun V ↦ a.Sat F R V) a.atoms := by
  induction a with
  | atom p => exact fun _ _ h ↦ h p rfl
  | neg a ih => exact fun _ _ h ↦ congrArg (fun f i ↦ ¬ f i) (ih h)
  | and a b iha ihb =>
    exact fun _ _ h ↦ congrArg₂ (fun f g i ↦ f i ∧ g i) (iha fun p hp ↦ h p (.inl hp))
      (ihb fun p hp ↦ h p (.inr hp))
  | G a ih => exact fun _ _ h ↦ congrArg □[F] (ih h)
  | H a ih => exact fun _ _ h ↦ congrArg □[F.inv] (ih h)
  | nec m a ih => exact fun _ _ h ↦ congrArg □[R m] (ih h)

end Formula

/-! ### T × W frames -/

namespace TWFrame

variable {T World : Type*} [Preorder T] (F : TWFrame World T) {P : Index World T → Prop}
  {w : World} {t : T}

/-- A step into the future followed by a step to a historical alternative is a step to a
historical alternative followed by a step into the future. -/
theorem future_comp_historical_subset :
    Index.future ○ F.historical ⊆ F.historical ○ Index.future :=
  Index.temporal_comp_modal_subset_iff.2 fun _ _ h _ hp ↦
    F.antitone_sim (le_of_lt h) hp

variable {F}

theorem box_historical : □[F.historical] P ⟨w, t⟩ ↔ ∀ w', F.sim t w w' → P ⟨w', t⟩ :=
  Index.box_modal

theorem diamond_historical : ◇[F.historical] P ⟨w, t⟩ ↔ ∃ w', F.sim t w w' ∧ P ⟨w', t⟩ :=
  Index.diamond_modal

end TWFrame

end Temporal
