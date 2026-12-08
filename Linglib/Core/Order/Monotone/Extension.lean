/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.SupClosed

/-!
# Monotone extensions and majorants of functions with finitely many values

`[UPSTREAM]` A function monotone on a set `s` of a preorder, taking finitely many values on `s` in
a join-semilattice with a bottom, admits a monotone extension to the whole space: the value at `x`
is the join of the values at the points of `s` below `x`, the least such extension.

A function can also be required to take the value `k i` throughout the set `s i`, for each `i` in
a finset. A monotone such function exists exactly when the prescriptions agree with the order,
`k i ≤ k j` whenever some point of `s i` lies below some point of `s j`.

Over a complete lattice every function `f` has a least monotone function above it, whose value at
`x` is $⨆_{y ≤ x} f(y)$. When the lattice is finite and totally ordered, each of these suprema
is a value of `f` at a point below `x`, and `f` is a function of its least monotone majorant
exactly when it is monotone.

Upstream home: beside `MonotoneOn.exists_monotone_extension` in
`Mathlib/Order/Monotone/Extension.lean`, which asks for a conditionally complete linear order and
bounds in place of finitely many values.
-/

@[expose] public section

open Set

variable {ι α β : Type*} [Preorder α] [SemilatticeSup β] [OrderBot β] {f : α → β} {s : Set α}

/-- If a function is monotone on a set `s` and takes finitely many values there, then it admits a
monotone extension to the whole space. -/
theorem MonotoneOn.exists_monotone_extension_of_finite (h : MonotoneOn f s)
    (hf : (f '' s).Finite) : ∃ g : α → β, Monotone g ∧ EqOn f g s := by
  classical
  refine ⟨fun x ↦ (hf.toFinset.filter fun b ↦ ∃ y ∈ s, y ≤ x ∧ f y = b).sup id,
    fun x x' hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact Finset.sup_mono <| Finset.monotone_filter_right _ fun _ _ ⟨y, hy, hyx, e⟩ ↦
      ⟨y, hy, hyx.trans hx, e⟩
  · refine le_antisymm (Finset.le_sup (f := id) (Finset.mem_filter.2
      ⟨hf.mem_toFinset.2 ⟨x, hx, rfl⟩, x, hx, le_rfl, rfl⟩)) (Finset.sup_le fun b hb ↦ ?_)
    obtain ⟨-, y, hy, hyx, rfl⟩ := Finset.mem_filter.1 hb
    exact h hy hx hyx

/-- If a function is antitone on a set `s` and takes finitely many values there, then it admits an
antitone extension to the whole space. -/
theorem AntitoneOn.exists_antitone_extension_of_finite (h : AntitoneOn f s)
    (hf : (f '' s).Finite) : ∃ g : α → β, Antitone g ∧ EqOn f g s :=
  let ⟨g, hg, hfg⟩ := MonotoneOn.exists_monotone_extension_of_finite (α := αᵒᵈ) h.dual_left hf
  ⟨g ∘ OrderDual.toDual, hg.dual_left, hfg⟩

variable {t : Finset ι} {s : ι → Set α} {k : ι → β}

/-- A monotone function takes the value `k i` on each `s i` exactly when `k i ≤ k j` whenever a
point of `s i` lies below a point of `s j`. -/
theorem exists_monotone_forall_eq_iff :
    (∃ f : α → β, Monotone f ∧ ∀ i ∈ t, ∀ x ∈ s i, f x = k i) ↔
      ∀ i ∈ t, ∀ j ∈ t, (∃ x ∈ s i, ∃ y ∈ s j, x ≤ y) → k i ≤ k j := by
  classical
  refine ⟨fun ⟨f, hf, hk⟩ i hi j hj ⟨x, hx, y, hy, hxy⟩ ↦ hk i hi x hx ▸ hk j hj y hy ▸ hf hxy,
    fun h ↦ ?_⟩
  let f x := (t.filter (x ∈ s ·)).sup k
  have hf : ∀ i ∈ t, ∀ x ∈ s i, f x = k i := fun i hi x hx ↦
    le_antisymm (Finset.sup_le fun j hj ↦ h j (Finset.mem_filter.1 hj).1 i hi
      ⟨x, (Finset.mem_filter.1 hj).2, x, hx, le_rfl⟩)
      (Finset.le_sup (f := k) (Finset.mem_filter.2 ⟨hi, hx⟩))
  have hmono : MonotoneOn f (⋃ i ∈ t, s i) := fun x _ y hy hxy ↦ by
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
    exact hf j hj y hyj ▸ Finset.sup_le fun i hi ↦ h i (Finset.mem_filter.1 hi).1 j hj
      ⟨x, (Finset.mem_filter.1 hi).2, y, hyj, hxy⟩
  obtain ⟨g, hg, hfg⟩ := hmono.exists_monotone_extension_of_finite <|
    (t.finite_toSet.image k).subset <| by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact ⟨i, hi, (hf i hi x hxi).symm⟩
  exact ⟨g, hg, fun i hi x hx ↦ (hfg (mem_biUnion hi hx)).symm.trans (hf i hi x hx)⟩

/-- An antitone function takes the value `k i` on each `s i` exactly when `k i ≤ k j` whenever a
point of `s j` lies below a point of `s i`. -/
theorem exists_antitone_forall_eq_iff :
    (∃ f : α → β, Antitone f ∧ ∀ i ∈ t, ∀ x ∈ s i, f x = k i) ↔
      ∀ i ∈ t, ∀ j ∈ t, (∃ x ∈ s j, ∃ y ∈ s i, x ≤ y) → k i ≤ k j :=
  Iff.trans ⟨fun ⟨f, hf, hk⟩ ↦ ⟨f ∘ OrderDual.ofDual, hf.dual_left, hk⟩,
    fun ⟨f, hf, hk⟩ ↦ ⟨f ∘ OrderDual.toDual, hf.dual_left, hk⟩⟩ <|
    (exists_monotone_forall_eq_iff (α := αᵒᵈ) (s := fun i ↦ OrderDual.ofDual ⁻¹' s i)).trans <|
      forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ imp_congr_left
        ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h⟩, fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h⟩⟩

/-! ### The least monotone majorant -/

section majorant

variable {γ : Type*} [CompleteLattice γ] [Std.Total (α := γ) (· ≤ ·)] [Finite γ] {f : α → γ}

/-- A function into a finite totally ordered complete lattice is a function of its least monotone
majorant exactly when it is monotone. -/
theorem factorsThrough_biSup_le_iff : f.FactorsThrough (fun x ↦ ⨆ y ≤ x, f y) ↔ Monotone f := by
  have hle (x) : f x ≤ ⨆ y ≤ x, f y := le_iSup₂ (f := fun y _ ↦ f y) x le_rfl
  refine ⟨fun h ↦ ?_, fun hf a b hab ↦ ?_⟩
  · suffices (fun x ↦ ⨆ y ≤ x, f y) = f from
      this ▸ fun _ _ hab ↦ biSup_mono fun _ hy ↦ hy.trans hab
    funext x
    obtain ⟨y, hyx, hy⟩ : sSup (f '' Iic x) ∈ f '' Iic x :=
      SupClosed.sSup_mem_of_nonempty (fun a ha b hb ↦ (total_of (· ≤ ·) a b).elim
        (fun h ↦ (sup_eq_right.2 h).symm ▸ hb) fun h ↦ (sup_eq_left.2 h).symm ▸ ha)
        (toFinite _) ⟨f x, x, le_rfl, rfl⟩ subset_rfl
    rw [sSup_image] at hy
    exact hy.symm.trans (h <| le_antisymm (biSup_mono fun _ hz ↦ hz.trans hyx)
      (hy.symm.trans_le (hle y)))
  · have heq (x) : ⨆ y ≤ x, f y = f x := le_antisymm (iSup₂_le fun _ hy ↦ hf hy) (hle x)
    simpa only [heq] using hab

/-- A function into a finite totally ordered complete lattice is a function of its least antitone
majorant exactly when it is antitone. -/
theorem factorsThrough_biSup_ge_iff :
    f.FactorsThrough (fun x ↦ ⨆ (y) (_ : x ≤ y), f y) ↔ Antitone f :=
  (factorsThrough_biSup_le_iff (α := αᵒᵈ) (f := f ∘ OrderDual.ofDual)).trans
    monotone_comp_ofDual_iff

end majorant
