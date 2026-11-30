/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Temporal.Defs

/-!
# Tense and historical necessity: the satisfaction clauses

Each connective of the language of tense and necessity has its expected truth conditions: the
derived tenses and possibilities are possibility along the relation of their dual.

On a T × W frame the tenses quantify over the times of a world and historical necessity over the
historical alternatives of the world at the time. Historical equivalence at a time is an
equivalence relation, so historical necessity is an S5 modality, and since it is antitone in the
time, a step into the future followed by a step to a historical alternative is a step to an
alternative followed by a step into the future.

## Main results

* `Temporal.Formula.sat_Fut`, `Temporal.Formula.sat_Pst`, `Temporal.Formula.sat_poss`: the dual
  operators are possibility.
* `Temporal.Formula.sat_congr`: truth depends only on the valuation of the atoms that occur.
* `Temporal.TWFrame.future_comp_historical_subset`: on a T × W frame the future and historical
  alternativeness commute.

## References

* [thomason-1984]
* [von-kutschera-1997]
-/

@[expose] public section

open ModalLogic
open scoped SetRel

namespace Temporal

namespace Formula

variable {M Atom I : Type*} (F : SetRel I I) (R : M → SetRel I I) (V : Atom → I → Prop)
  (a b : Formula M Atom) (m : M) (i : I)

@[simp] theorem sat_atom (p : Atom) : (atom p : Formula M Atom).sat F R V i ↔ V p i := Iff.rfl

@[simp] theorem sat_neg : a.neg.sat F R V i ↔ ¬ a.sat F R V i := Iff.rfl

@[simp] theorem sat_and : (a.and b).sat F R V i ↔ a.sat F R V i ∧ b.sat F R V i := Iff.rfl

@[simp] theorem sat_G : a.G.sat F R V = □[F] (a.sat F R V) := rfl

@[simp] theorem sat_H : a.H.sat F R V = □[F.inv] (a.sat F R V) := rfl

@[simp] theorem sat_nec : (a.nec m).sat F R V = □[R m] (a.sat F R V) := rfl

@[simp] theorem sat_Fut : a.Fut.sat F R V = ◇[F] (a.sat F R V) :=
  funext fun i ↦ propext <| by
    change ¬ □[F] (fun j ↦ ¬ a.sat F R V j) i ↔ _
    rw [not_box]
    simp only [not_not]

@[simp] theorem sat_Pst : a.Pst.sat F R V = ◇[F.inv] (a.sat F R V) :=
  funext fun i ↦ propext <| by
    change ¬ □[F.inv] (fun j ↦ ¬ a.sat F R V j) i ↔ _
    rw [not_box]
    simp only [not_not]

@[simp] theorem sat_poss : (a.poss m).sat F R V = ◇[R m] (a.sat F R V) :=
  funext fun i ↦ propext <| by
    change ¬ □[R m] (fun j ↦ ¬ a.sat F R V j) i ↔ _
    rw [not_box]
    simp only [not_not]

@[simp] theorem sat_imp : (a.imp b).sat F R V i ↔ (a.sat F R V i → b.sat F R V i) := by
  simp only [Formula.imp, sat_neg, sat_and, not_and, not_not]

@[simp] theorem sat_or : (a.or b).sat F R V i ↔ (a.sat F R V i ∨ b.sat F R V i) := by
  simp only [Formula.or, sat_neg, sat_and, not_and_or, not_not]

variable {F R a}

/-- The truth of a formula at a point depends only on the valuation of the atoms that occur in
it. -/
theorem sat_congr {V₁ V₂ : Atom → I → Prop} :
    ∀ {a : Formula M Atom}, (∀ p ∈ a.atoms, V₁ p = V₂ p) → a.sat F R V₁ = a.sat F R V₂
  | .atom p, h => h p rfl
  | .neg a, h => funext fun i ↦ congrArg Not (congrFun (sat_congr (a := a) h) i)
  | .and a b, h => funext fun i ↦ propext <| and_congr
    (iff_of_eq (congrFun (sat_congr (a := a) fun p hp ↦ h p (.inl hp)) i))
    (iff_of_eq (congrFun (sat_congr (a := b) fun p hp ↦ h p (.inr hp)) i))
  | .G a, h => congrArg □[F] (sat_congr (a := a) h)
  | .H a, h => congrArg □[F.inv] (sat_congr (a := a) h)
  | .nec m a, h => congrArg □[R m] (sat_congr (a := a) h)

end Formula

end Temporal

/-! ### The tenses on indices -/

namespace Index

variable {World T : Type*} [LT T] {P : Index World T → Prop} {w : World} {t : T}

theorem box_future : □[Index.future] P ⟨w, t⟩ ↔ ∀ t', t < t' → P ⟨w, t'⟩ := Index.box_temporal

theorem box_past : □[Index.past] P ⟨w, t⟩ ↔ ∀ t', t' < t → P ⟨w, t'⟩ := Index.box_temporal

theorem diamond_future : ◇[Index.future] P ⟨w, t⟩ ↔ ∃ t', t < t' ∧ P ⟨w, t'⟩ :=
  Index.diamond_temporal

theorem diamond_past : ◇[Index.past] P ⟨w, t⟩ ↔ ∃ t', t' < t ∧ P ⟨w, t'⟩ :=
  Index.diamond_temporal

end Index

/-! ### T × W frames -/

namespace Temporal.TWFrame

variable {T World : Type*} [Preorder T] (F : TWFrame World T) {P : Index World T → Prop}
  {w : World} {t : T}

instance (t : T) : (F.alt t).IsRefl := ⟨(F.sim t).refl'⟩

instance (t : T) : (F.alt t).IsSymm := ⟨fun _ _ ↦ (F.sim t).symm'⟩

instance (t : T) : (F.alt t).IsTrans := ⟨fun _ _ _ ↦ (F.sim t).trans'⟩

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

end Temporal.TWFrame
