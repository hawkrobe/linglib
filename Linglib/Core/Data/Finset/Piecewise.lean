module

public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Set.Function

/-!
# Piecewise functions on finite sets

[UPSTREAM] Where `s.piecewise f g` agrees with `f` and with `g`: on every subset of `s`, and on
every set disjoint from `s`. When the values are not all equal these are the only such sets:
`s.piecewise f g` agrees with `f` on `t` for all `f` and `g` exactly when `t ⊆ s`, and with `g`
exactly when `s` and `t` are disjoint.
-/

public section

namespace Finset

variable {ι β : Type*} {s t : Finset ι} [∀ i, Decidable (i ∈ s)] {f g : ι → β}

theorem eqOn_piecewise_of_subset (h : t ⊆ s) : Set.EqOn (s.piecewise f g) f t :=
  fun _ hi ↦ piecewise_eq_of_mem _ _ _ (h hi)

theorem eqOn_piecewise_of_disjoint (h : Disjoint s t) : Set.EqOn (s.piecewise f g) g t :=
  fun _ hi ↦ piecewise_eq_of_notMem _ _ _ (disjoint_right.1 h hi)

variable [Nontrivial β]

theorem forall_eqOn_piecewise_iff_subset :
    (∀ f g : ι → β, Set.EqOn (s.piecewise f g) f t) ↔ t ⊆ s := by
  refine ⟨fun h i hi ↦ ?_, fun h _ _ ↦ eqOn_piecewise_of_subset h⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne β
  by_contra his
  exact hxy (by simpa [his] using (h (fun _ ↦ x) (fun _ ↦ y) (mem_coe.2 hi)).symm)

theorem forall_eqOn_piecewise_iff_disjoint :
    (∀ f g : ι → β, Set.EqOn (s.piecewise f g) g t) ↔ Disjoint s t := by
  refine ⟨fun h ↦ disjoint_left.2 fun i his hit ↦ ?_, fun h _ _ ↦ eqOn_piecewise_of_disjoint h⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne β
  exact hxy (by simpa [his] using h (fun _ ↦ x) (fun _ ↦ y) (mem_coe.2 hit))

end Finset
