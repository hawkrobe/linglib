module

public import Linglib.Semantics.Quantifier.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Closure

/-!
# Witness sets

A witness set for a quantifier `Q` that lives on `A` is a subset of `A` that `Q` holds of, a notion
of Barwise and Cooper. Such a quantifier holds of `X` if and only if `A ∩ X` is a witness set. An
increasing quantifier holds of `X` if and only if `X` contains a witness set, and a decreasing one
if and only if `X ∩ A` is contained in a witness set. The minimal witness sets of a quantifier
living on `A` are its minimal sets: those of *some* `A` are the singletons of the members of `A`,
and that of *every* `A` is `A`.

## Main results

* `Set.DependsOn.apply_iff_witness`: a quantifier living on `A` holds of `X` if and only if
  `A ∩ X` is a witness set.
* `Set.DependsOn.monotone_apply_iff`: an increasing quantifier living on `A` holds of `X` if
  and only if `X` contains a witness set.
* `Set.DependsOn.minimal_witness_iff`: the minimal witness sets of a quantifier living on `A`
  are its minimal sets.

## References

* [barwise-cooper-1981]
-/

@[expose] public section

namespace Quantifier

variable {α : Type*} {Q : Quantifier α} {A X w : Set α}

/-- A witness set for a quantifier living on `A` is a subset of `A` in the quantifier
([barwise-cooper-1981] §4.9). -/
@[mk_iff]
structure Witness (Q : Quantifier α) (A w : Set α) : Prop where
  /-- A witness set is a subset of the set the quantifier lives on. -/
  subset : w ⊆ A
  /-- The quantifier holds of a witness set. -/
  apply : Q w

/-- A quantifier living on `A` holds of `X` if and only if `A ∩ X` is a witness set. -/
theorem _root_.Set.DependsOn.apply_iff_witness (h : Set.DependsOn Q A) :
    Q X ↔ Q.Witness A (A ∩ X) :=
  ⟨fun hX ↦ ⟨Set.inter_subset_left, (h.apply_inter X).mpr hX⟩, fun hw ↦ (h.apply_inter X).mp hw.apply⟩

/-- An increasing quantifier living on `A` holds of `X` if and only if `X` contains a witness set
([barwise-cooper-1981], C11). -/
theorem _root_.Set.DependsOn.monotone_apply_iff (h : Set.DependsOn Q A) (hm : Monotone Q) :
    Q X ↔ ∃ w, Q.Witness A w ∧ w ⊆ X :=
  ⟨fun hX ↦ ⟨_, h.apply_iff_witness.1 hX, Set.inter_subset_right⟩,
    fun ⟨_, hw, hwX⟩ ↦ hm hwX hw.apply⟩

/-- A decreasing quantifier living on `A` holds of `X` if and only if `X ∩ A` is contained in a
witness set ([barwise-cooper-1981], C11). -/
theorem _root_.Set.DependsOn.antitone_apply_iff (h : Set.DependsOn Q A) (hm : Antitone Q) :
    Q X ↔ ∃ w, Q.Witness A w ∧ X ∩ A ⊆ w :=
  ⟨fun hX ↦ ⟨_, h.apply_iff_witness.1 hX, (Set.inter_comm X A).le⟩,
    fun ⟨_, hw, hXw⟩ ↦ (h.apply_inter X).mp (hm ((Set.inter_comm A X).le.trans hXw) hw.apply)⟩

/-- The minimal witness sets of a quantifier living on `A` are its minimal sets. -/
theorem _root_.Set.DependsOn.minimal_witness_iff (h : Set.DependsOn Q A) :
    Minimal (Q.Witness A) w ↔ Minimal Q w :=
  ⟨fun hm ↦ ⟨hm.prop.apply, fun _ hy hyw ↦ hm.le_of_le ⟨hyw.trans hm.prop.subset, hy⟩ hyw⟩,
    fun hm ↦
      have hle : w ⊆ A ∩ w := hm.le_of_le ((h.apply_inter w).mpr hm.prop) Set.inter_subset_right
      ⟨⟨hle.trans Set.inter_subset_left, hm.prop⟩, fun _ hy hyw ↦ hm.le_of_le hy.apply hyw⟩⟩

/-! ### *Some* and *every* -/

/-- *Some* `A` holds of the upper closure of the singletons of `A`. -/
theorem Det.setOf_some_eq_upperClosure (A : Set α) :
    {B | Det.some A B} = upperClosure ((fun x ↦ ({x} : Set α)) '' A) := by
  ext B; simp [Det.some, Set.Nonempty]

/-- The minimal sets in *some* `A` are the singletons of its members. -/
theorem Det.minimal_some_iff : Minimal (Det.some A) w ↔ ∃ x ∈ A, w = {x} := by
  refine ⟨fun ⟨⟨x, hxA, hxw⟩, hmin⟩ ↦ ⟨x, hxA, ?_⟩, ?_⟩
  · exact (hmin (y := {x}) ⟨x, hxA, rfl⟩ (Set.singleton_subset_iff.2 hxw)).antisymm
      (Set.singleton_subset_iff.2 hxw)
  · rintro ⟨x, hxA, rfl⟩
    refine ⟨⟨x, hxA, rfl⟩, fun v ⟨y, _, hyv⟩ hvx ↦ ?_⟩
    obtain rfl : y = x := hvx hyv
    exact Set.singleton_subset_iff.2 hyv

/-- The minimal set in *every* `A` is `A`. -/
theorem Det.minimal_every_iff : Minimal (Det.every A) w ↔ w = A :=
  minimal_ge_iff

end Quantifier
