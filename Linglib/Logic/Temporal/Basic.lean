/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Temporal.Defs
public import Mathlib.Order.Preorder.Chain

/-!
# Tense and historical necessity: the satisfaction clauses

Historical equivalence at a time is an equivalence relation, so historical necessity is an S5
modality. Since it is antitone in the time and relates a world that has the time only to worlds that
have it, a
step into the future followed by a step to a historical alternative is a step to an alternative
followed by a step into the future: what has been settled is settled to have been. Where the
times of each world are linearly ordered, a past future and a future past are a past, a present
or a future. Each connective of the object language has its expected truth conditions, which on
a T × W frame quantify over all times.

## Main results

* `Temporal.KampFrame.future_comp_historical_subset`: the future and historical alternativeness
  commute.
* `Temporal.KampFrame.diamond_inv_future_box_historical_le`,
  `Temporal.KampFrame.diamond_historical_diamond_inv_future_le`: the past of a historical
  necessity is a historical necessity of the past, and a possible past was possible.
* `Temporal.KampFrame.diamond_inv_future_diamond_future_le`,
  `Temporal.KampFrame.diamond_future_diamond_inv_future_le`: linearity along a world.

## References

* [thomason-1984]
* [von-kutschera-1997]
-/

@[expose] public section

open scoped ModalLogic SetRel

namespace Temporal

variable {T World Atom : Type*} [Preorder T]

namespace KampFrame

variable (K : KampFrame World T) (V : Atom → T → World → Prop)

instance (t : T) : (K.alt t).IsRefl := ⟨(K.sim t).refl'⟩

instance (t : T) : (K.alt t).IsSymm := ⟨fun _ _ ↦ (K.sim t).symm'⟩

instance (t : T) : (K.alt t).IsTrans := ⟨fun _ _ _ ↦ (K.sim t).trans'⟩

instance : K.historical.IsSymm := ⟨fun _ _ ⟨ht, h⟩ ↦ ⟨ht.symm, ht ▸ (K.sim _).symm' h⟩⟩

instance : K.historical.IsTrans :=
  ⟨fun _ _ _ ⟨ht, h⟩ ⟨ht', h'⟩ ↦ ⟨ht.trans ht', (K.sim _).trans' h (ht ▸ h')⟩⟩

instance : K.future.IsTrans :=
  ⟨fun _ _ _ ⟨hw, hi, _, hlt⟩ ⟨hw', _, hk, hlt'⟩ ↦ ⟨hw.trans hw', hi, hw ▸ hk, hlt.trans hlt'⟩⟩

/-! ### Time and historical equivalence -/

section Future

variable {K} {i j : Index World T} {w v : World} {t u : T} {P : Index World T → Prop}

@[simp] theorem mem_future :
    i ~[K.future] j ↔
      i.world = j.world ∧ i.time ∈ K.times i.world ∧ j.time ∈ K.times i.world ∧ i.time < j.time :=
  Iff.rfl

theorem box_future :
    □[K.future] P ⟨w, t⟩ ↔ (t ∈ K.times w → ∀ u ∈ K.times w, t < u → P ⟨w, u⟩) :=
  Index.box_inWorld.trans
    ⟨fun H ht u hu hlt ↦ H u ⟨ht, hu, hlt⟩, fun H u ⟨ht, hu, hlt⟩ ↦ H ht u hu hlt⟩

theorem diamond_future :
    ◇[K.future] P ⟨w, t⟩ ↔ t ∈ K.times w ∧ ∃ u ∈ K.times w, t < u ∧ P ⟨w, u⟩ :=
  Index.diamond_inWorld.trans ⟨fun ⟨u, ⟨ht, hu, hlt⟩, hP⟩ ↦ ⟨ht, u, hu, hlt, hP⟩,
    fun ⟨ht, u, hu, hlt, hP⟩ ↦ ⟨u, ⟨ht, hu, hlt⟩, hP⟩⟩

theorem box_inv_future :
    □[K.future.inv] P ⟨w, t⟩ ↔ (t ∈ K.times w → ∀ u ∈ K.times w, u < t → P ⟨w, u⟩) := by
  refine ⟨fun H ht u hu hlt ↦ H ⟨w, u⟩ ⟨rfl, hu, ht, hlt⟩, ?_⟩
  rintro H ⟨v, u⟩ ⟨hv, hu, ht, hlt⟩
  obtain rfl : v = w := hv
  exact H ht u hu hlt

theorem diamond_inv_future :
    ◇[K.future.inv] P ⟨w, t⟩ ↔ t ∈ K.times w ∧ ∃ u ∈ K.times w, u < t ∧ P ⟨w, u⟩ := by
  refine ⟨?_, fun ⟨ht, u, hu, hlt, hP⟩ ↦ ⟨⟨w, u⟩, ⟨rfl, hu, ht, hlt⟩, hP⟩⟩
  rintro ⟨⟨v, u⟩, ⟨hv, hu, ht, hlt⟩, hP⟩
  obtain rfl : v = w := hv
  exact ⟨ht, u, hu, hlt, hP⟩

variable (K) in
/-- A step into the future followed by a step to a historical alternative is a step to a
historical alternative followed by a step into the future. -/
theorem future_comp_historical_subset : K.future ○ K.historical ⊆ K.historical ○ K.future := by
  rintro ⟨⟨w, t⟩, ⟨v, u⟩⟩ ⟨⟨_, _⟩, ⟨rfl, ht, hu, hlt⟩, ⟨rfl, hs⟩⟩
  have hs' := K.antitone_sim hlt.le hs
  exact ⟨⟨v, t⟩, ⟨rfl, hs'⟩, rfl, (K.mem_times_iff hs').1 ht, (K.mem_times_iff hs).1 hu, hlt⟩

/-- The past of a historical necessity is a historical necessity of the past. -/
theorem diamond_inv_future_box_historical_le (P : Index World T → Prop) :
    ◇[K.future.inv] (□[K.historical] P) ≤ □[K.historical] (◇[K.future.inv] P) :=
  ModalLogic.diamond_box_le_box_diamond
    (by rw [SetRel.inv_inv]; exact K.future_comp_historical_subset) P

/-- A possible past was possible. -/
theorem diamond_historical_diamond_inv_future_le (P : Index World T → Prop) :
    ◇[K.historical] (◇[K.future.inv] P) ≤ ◇[K.future.inv] (◇[K.historical] P) := by
  rw [← ModalLogic.diamond_comp, ← ModalLogic.diamond_comp]
  refine ModalLogic.diamond_le_diamond_iff.2 (fun ⟨i, j⟩ ⟨k, hik, hkj⟩ ↦ ?_) P
  obtain ⟨l, hjl, hli⟩ :=
    K.future_comp_historical_subset (a := (j, i)) ⟨k, hkj, SetRel.symm K.historical hik⟩
  exact ⟨l, hli, SetRel.symm K.historical hjl⟩

/-! ### Linearity along a world -/

section Linear

variable (hK : ∀ w, IsChain (· < ·) (K.times w))
include hK

/-- Two indices of one world whose times are times of the world are equal or one is in the
future of the other. -/
theorem future_or_eq_or_future (ht : t ∈ K.times w) (hu : u ∈ K.times w) :
    (⟨w, t⟩ : Index World T) ~[K.future] ⟨w, u⟩ ∨ t = u ∨
      (⟨w, u⟩ : Index World T) ~[K.future] ⟨w, t⟩ :=
  (eq_or_ne t u).elim (.inr ∘ .inl) fun h ↦ (hK w ht hu h).elim
    (fun hlt ↦ .inl ⟨rfl, ht, hu, hlt⟩) fun hlt ↦ .inr (.inr ⟨rfl, hu, ht, hlt⟩)

/-- A past future is a past, a present or a future. -/
theorem diamond_inv_future_diamond_future_le (P : Index World T → Prop) :
    ◇[K.future.inv] (◇[K.future] P) ≤ ◇[K.future.inv] P ⊔ P ⊔ ◇[K.future] P := by
  rintro ⟨w, t⟩ H
  obtain ⟨ht, _, -, -, H⟩ := diamond_inv_future.1 H
  obtain ⟨-, u, hu, -, hP⟩ := diamond_future.1 H
  obtain hf | rfl | hf := future_or_eq_or_future hK ht hu
  exacts [.inr ⟨_, hf, hP⟩, .inl (.inr hP), .inl (.inl ⟨_, hf, hP⟩)]

/-- A future past is a past, a present or a future. -/
theorem diamond_future_diamond_inv_future_le (P : Index World T → Prop) :
    ◇[K.future] (◇[K.future.inv] P) ≤ ◇[K.future.inv] P ⊔ P ⊔ ◇[K.future] P := by
  rintro ⟨w, t⟩ H
  obtain ⟨ht, _, -, -, H⟩ := diamond_future.1 H
  obtain ⟨-, u, hu, -, hP⟩ := diamond_inv_future.1 H
  obtain hf | rfl | hf := future_or_eq_or_future hK ht hu
  exacts [.inr ⟨_, hf, hP⟩, .inl (.inr hP), .inl (.inl ⟨_, hf, hP⟩)]

end Linear

end Future

/-! ### Satisfaction -/

section Sat

variable (a b : Formula Atom) (t : T) (w : World) {i : Index World T}

@[simp] theorem sat_atom (p : Atom) : K.sat V (.atom p) ⟨w, t⟩ ↔ V p t w := Iff.rfl

@[simp] theorem sat_neg : K.sat V (.neg a) ⟨w, t⟩ ↔ ¬ K.sat V a ⟨w, t⟩ := Iff.rfl

@[simp] theorem sat_and : K.sat V (.and a b) ⟨w, t⟩ ↔ K.sat V a ⟨w, t⟩ ∧ K.sat V b ⟨w, t⟩ :=
  Iff.rfl

protected theorem sat_G :
    K.sat V (.G a) ⟨w, t⟩ ↔
      (t ∈ K.times w → ∀ t' ∈ K.times w, t < t' → K.sat V a ⟨w, t'⟩) :=
  box_future

protected theorem sat_H :
    K.sat V (.H a) ⟨w, t⟩ ↔
      (t ∈ K.times w → ∀ t' ∈ K.times w, t' < t → K.sat V a ⟨w, t'⟩) :=
  box_inv_future

@[simp] theorem sat_N : K.sat V (.N a) ⟨w, t⟩ ↔ ∀ w', K.sim t w w' → K.sat V a ⟨w', t⟩ :=
  Index.box_modal

protected theorem sat_box :
    K.sat V (.box a) ⟨w, t⟩ ↔ ∀ w', t ∈ K.times w' → K.sat V a ⟨w', t⟩ :=
  Index.box_modal

@[simp] theorem sat_M : K.sat V a.M ⟨w, t⟩ ↔ ∃ w', K.sim t w w' ∧ K.sat V a ⟨w', t⟩ := by
  simp only [Formula.M, sat_neg, sat_N, not_forall, not_not, exists_prop]

protected theorem sat_Fut :
    K.sat V a.Fut ⟨w, t⟩ ↔ t ∈ K.times w ∧ ∃ t' ∈ K.times w, t < t' ∧ K.sat V a ⟨w, t'⟩ := by
  simp only [Formula.Fut, sat_neg, KampFrame.sat_G, not_forall, not_not, exists_prop]

protected theorem sat_Pst :
    K.sat V a.Pst ⟨w, t⟩ ↔ t ∈ K.times w ∧ ∃ t' ∈ K.times w, t' < t ∧ K.sat V a ⟨w, t'⟩ := by
  simp only [Formula.Pst, sat_neg, KampFrame.sat_H, not_forall, not_not, exists_prop]

@[simp] theorem sat_imp :
    K.sat V (a.imp b) ⟨w, t⟩ ↔ (K.sat V a ⟨w, t⟩ → K.sat V b ⟨w, t⟩) := by
  simp only [Formula.imp, sat_neg, sat_and, not_and, not_not]

@[simp] theorem sat_or : K.sat V (a.or b) ⟨w, t⟩ ↔ (K.sat V a ⟨w, t⟩ ∨ K.sat V b ⟨w, t⟩) := by
  simp only [Formula.or, sat_neg, sat_and, not_and_or, not_not]

variable {K V a}

theorem sat_N_iff_box : K.sat V (.N a) i ↔ □[K.historical] (K.sat V a) i := Iff.rfl

theorem sat_Fut_iff_diamond : K.sat V a.Fut i ↔ ◇[K.future] (K.sat V a) i := by
  change ¬ □[K.future] (fun j ↦ ¬ K.sat V a j) i ↔ _
  rw [ModalLogic.not_box]
  simp only [not_not]

theorem sat_Pst_iff_diamond : K.sat V a.Pst i ↔ ◇[K.future.inv] (K.sat V a) i := by
  change ¬ □[K.future.inv] (fun j ↦ ¬ K.sat V a j) i ↔ _
  rw [ModalLogic.not_box]
  simp only [not_not]

theorem sat_M_iff_diamond : K.sat V a.M i ↔ ◇[K.historical] (K.sat V a) i := by
  change ¬ □[K.historical] (fun j ↦ ¬ K.sat V a j) i ↔ _
  rw [ModalLogic.not_box]
  simp only [not_not]

end Sat

end KampFrame

/-! ### T × W frames

Every world of a T × W frame has every time, so the tenses quantify over all times. -/

namespace TWFrame

variable (F : TWFrame World T) (V : Atom → T → World → Prop) (a : Formula Atom) (t : T)
  (w : World)

@[simp] theorem sat_G : F.sat V (.G a) ⟨w, t⟩ ↔ ∀ t', t < t' → F.sat V a ⟨w, t'⟩ := by
  simp [KampFrame.sat_G]

@[simp] theorem sat_H : F.sat V (.H a) ⟨w, t⟩ ↔ ∀ t', t' < t → F.sat V a ⟨w, t'⟩ := by
  simp [KampFrame.sat_H]

@[simp] theorem sat_Fut : F.sat V a.Fut ⟨w, t⟩ ↔ ∃ t', t < t' ∧ F.sat V a ⟨w, t'⟩ := by
  simp [KampFrame.sat_Fut]

@[simp] theorem sat_Pst : F.sat V a.Pst ⟨w, t⟩ ↔ ∃ t', t' < t ∧ F.sat V a ⟨w, t'⟩ := by
  simp [KampFrame.sat_Pst]

@[simp] theorem sat_box : F.sat V (.box a) ⟨w, t⟩ ↔ ∀ w', F.sat V a ⟨w', t⟩ := by
  simp [KampFrame.sat_box]

@[simp] theorem sat_dia : F.sat V a.dia ⟨w, t⟩ ↔ ∃ w', F.sat V a ⟨w', t⟩ := by
  simp only [Formula.dia, KampFrame.sat_neg, sat_box, not_forall, not_not]

end TWFrame

end Temporal
