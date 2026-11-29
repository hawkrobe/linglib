/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Antitonicity of a difference

For an antitone map `f` into a generalized Boolean algebra and any map `g`, the difference
`fun x ↦ f x \ g x` is antitone exactly when `g a ⊓ f b ≤ g b` for all `a ≤ b`: inside `f b`, the
part removed at the smaller argument is already removed at the larger one. When `g` is antitone as
well this says that `g a ⊓ f b = g b ⊓ f b`, so that inside `f b` the removed part does not depend
on the argument.

`[UPSTREAM]` Upstream home: beside the lemmas on `\` in `Mathlib/Order/BooleanAlgebra/Basic.lean`.

## Main results

* `antitone_sdiff_iff`: the characterization.
* `antitone_sdiff_iff_of_antitone`: its form for an antitone `g`.
* `not_antitone_sdiff`: a difference is not antitone as soon as some `g a ⊓ f b ≤ g b` fails.
-/

@[expose] public section

variable {α β : Type*} [Preorder α] [GeneralizedBooleanAlgebra β] {f g : α → β}

theorem antitone_sdiff_iff (hf : Antitone f) :
    Antitone (fun x ↦ f x \ g x) ↔ ∀ ⦃a b⦄, a ≤ b → g a ⊓ f b ≤ g b := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · rw [← sdiff_eq_bot_iff, ← le_bot_iff]
    calc (g a ⊓ f b) \ g b ≤ g a ⊓ (f b \ g b) := by rw [inf_sdiff_assoc]
      _ ≤ g a ⊓ (f a \ g a) := inf_le_inf_left _ (h hab)
      _ = ⊥ := inf_sdiff_self_right
  · refine le_sdiff.2 ⟨sdiff_le.trans (hf hab), disjoint_iff.2 ?_⟩
    rw [← le_bot_iff, inf_comm, ← inf_sdiff_assoc]
    exact (sdiff_le_sdiff_right (h hab)).trans (sdiff_self).le

theorem antitone_sdiff_iff_of_antitone (hf : Antitone f) (hg : Antitone g) :
    Antitone (fun x ↦ f x \ g x) ↔ ∀ ⦃a b⦄, a ≤ b → g a ⊓ f b = g b ⊓ f b :=
  (antitone_sdiff_iff hf).trans <| forall₃_congr fun _ _ hab ↦
    ⟨fun h ↦ le_antisymm (le_inf h inf_le_right) (inf_le_inf_right _ (hg hab)),
      fun h ↦ h.le.trans inf_le_left⟩

theorem not_antitone_sdiff {a b : α} (hab : a ≤ b) (h : ¬g a ⊓ f b ≤ g b) (hf : Antitone f) :
    ¬Antitone (fun x ↦ f x \ g x) :=
  fun ha ↦ h ((antitone_sdiff_iff hf).1 ha hab)
