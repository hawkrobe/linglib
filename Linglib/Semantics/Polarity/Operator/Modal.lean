/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Polarity.Operator.Basic
public import Mathlib.Basic.Rel

/-!
# Modal operators

Possibility and necessity are upward entailing, so they hold no strength of negation, and they
license free choice.

## References

* [chierchia-2006]
-/

@[expose] public section

namespace PolarityItem.Operator

open Negation Presupposition

/-- An accessibility relation over worlds. -/
structure Frame where
  /-- The worlds. -/
  W : Type
  /-- The accessibility relation. -/
  R : SetRel W W

/-! ### The contexts as functions -/

/-- Necessity over a frame. -/
abbrev Context.necessity (p : Frame) : Set p.W → Set p.W := p.R.core

/-- Possibility over a frame. -/
abbrev Context.modalPossibility (p : Frame) : Set p.W → Set p.W := p.R.preimage

/-- Necessity over a frame. -/
abbrev necessityFamily : Operator.ModalFamily := ⟨Frame, fun p ↦ p.W, Context.necessity⟩

/-- A possibility modal. -/
def modalPossibility : Operator := .modal ⟨Frame, fun p ↦ p.W, Context.modalPossibility⟩

/-- A frame over three worlds in which the first world accesses the other two, and each of the
other two is the one world at which one of two individuals is a witness. -/
private def branching : SetRel (Fin 3) (Fin 3) := {p | p.1 = 0 ∧ p.2 ≠ 0}

private def witnessAt (d : Fin 2) : Set (Fin 3) := {d.succ}

theorem licensesFreeChoice_necessityFamily : (Operator.modal necessityFamily).LicensesFreeChoice :=
  ⟨⟨Fin 3, branching⟩, Fin 2, witnessAt, .univ, by decide, 0,
    Exhaustification.mem_antiExh_iff.2 ⟨fun v hv ↦
      let ⟨d, hd⟩ := Fin.exists_succ_eq.2 hv.2; Set.mem_iUnion₂.2 ⟨d, Finset.mem_univ _, hd.symm⟩,
      .inr fun S hS _ h ↦
        let ⟨c, _, hc⟩ := Finset.exists_of_ssubset hS
        let ⟨_, he, hec⟩ := Set.mem_iUnion₂.1 (@h c.succ ⟨rfl, c.succ_ne_zero⟩)
        hc (Fin.succ_injective _ hec ▸ he)⟩⟩

theorem licensesFreeChoice_modalPossibility : modalPossibility.LicensesFreeChoice :=
  ⟨⟨Fin 3, branching⟩, Fin 2, witnessAt, .univ, by decide, 0, by
    show 0 ∈ Exhaustification.antiExh
      (fun S ↦ branching.preimage (⋃ d ∈ S, witnessAt d)) .univ
    rw [Exhaustification.antiExh_preimage_biUnion witnessAt branching Finset.univ_nonempty]
    exact Set.mem_iInter₂.2 fun d _ ↦ ⟨d.succ, rfl, rfl, d.succ_ne_zero⟩⟩

/-- Necessity is upward entailing. -/
theorem isStrawsonUE_necessityFamily : (Operator.modal necessityFamily).IsStrawsonUE :=
  fun _ ↦ SetRel.core_mono

/-- Possibility is upward entailing. -/
theorem isStrawsonUE_modalPossibility : modalPossibility.IsStrawsonUE :=
  fun _ ↦ SetRel.preimage_mono

/-- Necessity is not downward entailing, since it is the identity at a world that accesses
itself. -/
theorem not_holds_anti_necessityFamily :
    ¬ (Operator.modal necessityFamily).Holds .monotoneDecreasing :=
  fun h ↦ by
    have := (h ⟨Unit, .univ⟩) (Set.empty_subset .univ)
    simp [Set.subset_def, SetRel.core] at this

/-- Possibility is not downward entailing, since it is the identity at a world that accesses
itself. -/
theorem not_holds_anti_modalPossibility : ¬ modalPossibility.Holds .monotoneDecreasing :=
  fun h ↦ by
    have := (h ⟨Unit, .univ⟩) (Set.empty_subset .univ)
    simp [Set.subset_def, SetRel.preimage] at this

end PolarityItem.Operator
