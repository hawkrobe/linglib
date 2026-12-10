/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Bounds.Image
public import Mathlib.Order.GaloisConnection.Basic
public import Linglib.Core.Data.Part
public import Linglib.Phonology.Segmental.Defs

/-!
# Basic theory of segments

A segment is determined by the feature values it has, and it includes a feature matrix exactly
when it has each of the matrix's values, so that including `[+nasal, −voice]` is being [+nasal]
and [−voice]. Under inclusion the segments form a meet-semilattice with a least element, the
meet of two segments having the values they share.

Changing a segment `s` by a matrix `d` gives `d.or s`. The operation is associative with the
empty matrix as its identity, and a change leaves a segment as it is exactly when the segment
includes the matrix. Two segments have the same restriction to a set of features exactly when
they agree on it, and a set of features is distinctive for an inventory when no two of its
segments do.

## Main definitions

* `Segment.specs s`: the set of feature values that `s` has.
* `Segment.specsOrderEmbedding`: `Segment.specs` as an order embedding into sets of feature
  values.
* `Segment.toPartOrderIso`: the order isomorphism of segments with the partial functions
  `Feature → Part Bool`.
* `Segment.Distinct`: two segments are distinct when some feature has opposite values in them.
* `IsDistinctive C I`: no two segments of the inventory `I` agree on the features in `C`.

## Main results

* `Segment.setFeature_le_iff`: a segment includes a matrix with one more value exactly when it
  has that value and includes the rest.
* `Segment.or_eq_right_iff`: `d.or s = s` exactly when `d ≤ s`.
* `Segment.isLUB_or`: the change of a segment by a matrix it is not distinct from is their join.
* `Segment.bddAbove_pair_iff`: two segments are included in one segment exactly when no feature
  has a different value in each.
* `Segment.not_distinct_iff_bddAbove`: two segments are not distinct exactly when one segment
  includes both.
* `Segment.not_distinct_iff_le`: a matrix is not distinct from a fully specified segment exactly
  when the segment includes it.
* `Segment.restrict_eq_restrict_iff`: two segments have the same restriction to a set of
  features exactly when they agree on it.

## References

* [hayes-2009]
-/

@[expose] public section

namespace Phonology

variable {s t d : Segment} {f g : Feature} {v : Bool} {C D : Finset Feature}
  {I J : Finset Segment}

namespace Segment

/-! ### Feature values -/

/-- The feature values a segment has. -/
def specs (s : Segment) : Finset (Feature × Bool) := Finset.univ.filter fun p ↦ s p.1 = some p.2

@[simp] theorem mem_specs : (f, v) ∈ s.specs ↔ s f = some v := by simp [specs]

theorem subset_specs_iff {d : Finset (Feature × Bool)} :
    d ⊆ s.specs ↔ ∀ p ∈ d, s p.1 = some p.2 := by
  simp [Finset.subset_iff, specs]

/-- A segment is determined by the feature values it has. -/
theorem specs_injective : Function.Injective specs := fun s t h ↦ ext' fun f ↦ by
  cases hs : s f with
  | some v => exact (mem_specs.1 (h ▸ mem_specs.2 hs)).symm
  | none =>
    cases ht : t f with
    | some v => exact absurd (mem_specs.1 (h ▸ mem_specs.2 ht)) (by simp [hs])
    | none => rfl

/-! ### Inclusion -/

/-- A segment includes a feature matrix exactly when it has each of the matrix's values. -/
theorem le_iff_specs_subset : d ≤ s ↔ d.specs ⊆ s.specs := by
  simp [le_def, Finset.subset_iff]

instance : PartialOrder Segment where
  le_refl _ _ _ := id
  le_trans _ _ _ h h' f v hv := h' f v (h f v hv)
  le_antisymm _ _ h h' :=
    specs_injective <| (le_iff_specs_subset.1 h).antisymm (le_iff_specs_subset.1 h')

/-- `Segment.specs` as an order embedding: segments under inclusion are sets of feature values
under containment. -/
def specsOrderEmbedding : Segment ↪o Finset (Feature × Bool) :=
  ⟨⟨specs, specs_injective⟩, le_iff_specs_subset.symm⟩

@[simp] theorem coe_specsOrderEmbedding : ⇑specsOrderEmbedding = specs := rfl

instance : DecidableLT Segment := decidableLTOfDecidableLE

instance : OrderBot Segment where
  bot_le _ := nofun

/-- The meet of two segments is what they share: the values they both have. -/
instance : SemilatticeInf Segment where
  inf s t := ⟨fun f ↦ if s f = t f then s f else none⟩
  inf_le_left s t f v h := by
    change (if s f = t f then s f else none) = some v at h
    split_ifs at h; exact h
  inf_le_right s t f v h := by
    change (if s f = t f then s f else none) = some v at h
    split_ifs at h with he; exact he ▸ h
  le_inf r s t hs ht f v h := by
    change (if s f = t f then s f else none) = some v
    rw [hs f v h, ht f v h, ite_eq_left rfl]

theorem inf_apply (s t : Segment) (f : Feature) : (s ⊓ t) f = if s f = t f then s f else none :=
  rfl

/-- Including a matrix with one more value is having that value and including the rest. -/
@[simp] theorem setFeature_le_iff (h : d f = none) :
    d.setFeature f v ≤ s ↔ s f = some v ∧ d ≤ s := by
  refine ⟨fun H ↦ ⟨H f v (Function.update_self ..), fun g w hg ↦ H g w ?_⟩, ?_⟩
  · exact (Function.update_of_ne (by rintro rfl; simp [h] at hg) ..).trans hg
  · rintro ⟨hf, H⟩ g w hg
    obtain rfl | hne := eq_or_ne g f
    · exact ((Function.update_self ..).symm.trans hg) ▸ hf
    · exact H g w ((Function.update_of_ne hne ..).symm.trans hg)

/-! ### Partial functions -/

/-- Segments under inclusion are the partial functions from features to values under
extension. -/
noncomputable def toPartOrderIso : Segment ≃o (Feature → Part Bool) where
  toEquiv := (⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ : Segment ≃ (Feature → Option Bool)).trans
    (Equiv.piCongrRight fun _ ↦ Part.equivOption.symm)
  map_rel_iff' {s t} :=
    show (∀ f, ∀ a ∈ (s f : Part Bool), a ∈ (t f : Part Bool)) ↔ _ by
      simp only [Part.mem_coe, Option.mem_def]; rfl

@[simp] theorem toPartOrderIso_apply (s : Segment) (f : Feature) :
    toPartOrderIso s f = ↑(s f) := rfl

/-- Two segments are included in one segment exactly when no feature has a different value in
each. -/
theorem bddAbove_pair_iff :
    BddAbove ({s, t} : Set Segment) ↔ ∀ f, s f = none ∨ t f = none ∨ s f = t f := by
  rw [← toPartOrderIso.bddAbove_image, Set.image_pair, bddAbove_pi]
  simp only [Set.image_pair]
  exact forall_congr' fun _ ↦ Part.bddAbove_pair_coe_iff

/-! ### Distinctness -/

/-- Two segments are **distinct** when some feature has opposite values in them. Segments that
are not distinct can be specified further into one segment. -/
def Distinct (s t : Segment) : Prop := ∃ f v, s f = some v ∧ t f = some (!v)

instance (s t : Segment) : Decidable (Distinct s t) :=
  inferInstanceAs (Decidable (∃ f v, s f = some v ∧ t f = some (!v)))

theorem Distinct.symm : Distinct s t → Distinct t s := fun ⟨f, v, hs, ht⟩ ↦
  ⟨f, !v, ht, by simpa using hs⟩

theorem distinct_comm : Distinct s t ↔ Distinct t s := ⟨.symm, .symm⟩

theorem not_distinct_iff : ¬ Distinct s t ↔ ∀ f, s f = none ∨ t f = none ∨ s f = t f := by
  simp only [Distinct, not_exists, not_and]
  refine forall_congr' fun f ↦ ?_
  rcases s f with _ | _ | _ <;> rcases t f with _ | _ | _ <;> simp

/-- Two segments are not distinct exactly when one segment includes both. -/
theorem not_distinct_iff_bddAbove : ¬ Distinct s t ↔ BddAbove ({s, t} : Set Segment) :=
  not_distinct_iff.trans bddAbove_pair_iff.symm

@[simp] theorem not_distinct_bot_left (s : Segment) : ¬ Distinct ⊥ s := fun ⟨_, _, h, _⟩ ↦
  nomatch h

theorem not_distinct_of_le (h : d ≤ s) : ¬ Distinct d s :=
  not_distinct_iff_bddAbove.2 ⟨s, by simp [upperBounds, h]⟩

theorem Distinct.mono_left (h : d ≤ t) (hd : Distinct d s) : Distinct t s :=
  let ⟨f, v, hf, hs⟩ := hd
  ⟨f, v, h f v hf, hs⟩

/-- A matrix is not distinct from a fully specified segment exactly when the segment includes
it. -/
theorem not_distinct_iff_le (hs : ∀ f, s f ≠ none) : ¬ Distinct d s ↔ d ≤ s := by
  refine ⟨fun h f v hd ↦ ?_, not_distinct_of_le⟩
  rcases not_distinct_iff.1 h f with h | h | h
  · simp [h] at hd
  · exact absurd h (hs f)
  · exact h ▸ hd

/-! ### Changes -/

@[simp] theorem setFeature_apply_self (s : Segment) (f : Feature) (v : Bool) :
    s.setFeature f v f = v :=
  Function.update_self _ _ _

@[simp] theorem setFeature_apply_of_ne (h : f ≠ g) (s : Segment) (v : Bool) :
    (s.setFeature f v) g = s g :=
  Function.update_of_ne (Ne.symm h) _ _

/-- Setting a feature changes no value on a set of features that lacks it. -/
theorem eqOn_setFeature (hf : f ∉ C) (s : Segment) (v : Bool) :
    Set.EqOn (s.setFeature f v) s ↑C := fun _ hg ↦
  setFeature_apply_of_ne (by rintro rfl; exact hf hg) s v

@[simp] protected theorem bot_or (s : Segment) : (⊥ : Segment).or s = s := ext' fun _ ↦ rfl

@[simp] protected theorem or_bot (s : Segment) : s.or ⊥ = s := ext' fun f ↦ by simp

protected theorem or_assoc (d e s : Segment) : (d.or e).or s = d.or (e.or s) :=
  ext' fun f ↦ by simp [Option.or_assoc]

/-- A changed segment includes the matrix of the change. -/
theorem le_or_left (d s : Segment) : d ≤ d.or s := fun f v h ↦ by simp [h]

/-- A change leaves a segment as it is exactly when the segment includes its matrix. -/
theorem or_eq_right_iff : d.or s = s ↔ d ≤ s := by
  refine ⟨fun h ↦ h ▸ le_or_left d s, fun h ↦ ext' fun f ↦ ?_⟩
  cases hd : d f with
  | none => simp [hd]
  | some v => simp [hd, h f v hd]

@[simp] protected theorem or_self (s : Segment) : s.or s = s := or_eq_right_iff.2 le_rfl

/-- Changing a segment to a matrix with a single value sets that feature. -/
theorem setFeature_bot_or (f : Feature) (v : Bool) (s : Segment) :
    ((⊥ : Segment).setFeature f v).or s = s.setFeature f v := by
  refine ext' fun g ↦ ?_
  obtain rfl | h := eq_or_ne f g
  · simp
  · simp [setFeature_apply_of_ne h]

/-- Setting a feature leaves a segment as it is exactly when the segment has that value. -/
theorem distinct_setFeature_bot :
    Distinct ((⊥ : Segment).setFeature f v) s ↔ s f = some (!v) := by
  refine ⟨fun ⟨g, w, hg, hs⟩ ↦ ?_, fun h ↦ ⟨f, v, by simp, h⟩⟩
  obtain rfl | hne := eq_or_ne f g
  · obtain rfl : v = w := by simpa using hg
    exact hs
  · simp [setFeature_apply_of_ne hne] at hg

theorem setFeature_eq_self_iff : s.setFeature f v = s ↔ s f = some v := by
  rw [← setFeature_bot_or, or_eq_right_iff, setFeature_le_iff (bot_apply f), and_iff_left bot_le]

/-- On segments that are not distinct the change is the same in either order. -/
protected theorem or_comm (h : ¬ Distinct d s) : d.or s = s.or d := ext' fun f ↦ by
  rcases not_distinct_iff.1 h f with h | h | h <;> simp [h]

/-- The change of a segment by a matrix it is not distinct from is their join, the least
segment that includes both. -/
theorem isLUB_or (h : ¬ Distinct d s) : IsLUB ({d, s} : Set Segment) (d.or s) := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · simpa [upperBounds] using ⟨le_or_left d s, Segment.or_comm h ▸ le_or_left s d⟩
  · have hu : d ≤ u ∧ s ≤ u := by simpa [upperBounds] using hu
    intro f v hf
    rcases hd : d f with _ | w
    · exact hu.2 f v (by simpa [hd] using hf)
    · exact hu.1 f v (by simpa [hd] using hf)

/-! ### Subtraction -/

/-- `s \ d` is `s` without the values it shares with `d`. -/
instance : SDiff Segment := ⟨fun s d ↦ ⟨fun f ↦ if s f = d f then none else s f⟩⟩

theorem sdiff_apply (s d : Segment) (f : Feature) :
    (s \ d) f = if s f = d f then none else s f :=
  rfl

theorem sdiff_le (s d : Segment) : s \ d ≤ s := fun f v h ↦ by
  rw [sdiff_apply] at h
  split_ifs at h
  exact h

theorem specs_sdiff (s d : Segment) : (s \ d).specs = s.specs \ d.specs := by
  ext ⟨f, v⟩
  simp only [mem_specs, sdiff_apply, Finset.mem_sdiff]
  split_ifs with h
  · simp [← h]
  · exact ⟨fun hs ↦ ⟨hs, fun hd ↦ h (hs.trans hd.symm)⟩, And.left⟩

/-! ### Restriction -/

theorem restrict_apply (C : Finset Feature) (s : Segment) (f : Feature) :
    restrict C s f = if f ∈ C then s f else none := rfl

instance (s t : Segment) (C : Finset Feature) : Decidable (Set.EqOn s t ↑C) :=
  decidable_of_iff (∀ f ∈ C, s f = t f) Iff.rfl

/-- Two segments have the same restriction to a feature set exactly when they agree on it. -/
theorem restrict_eq_restrict_iff : restrict C s = restrict C t ↔ Set.EqOn s t ↑C := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ ext' fun f ↦ ?_⟩
  · simpa [restrict_apply, Finset.mem_coe.1 hf] using congrArg (· f) h
  · by_cases hf : f ∈ C
    · simp [restrict_apply, hf, h (Finset.mem_coe.2 hf)]
    · simp [restrict_apply, hf]

theorem restrict_le (C : Finset Feature) (s : Segment) : restrict C s ≤ s := fun f v h ↦ by
  rw [restrict_apply] at h
  split_ifs at h
  exact h

/-- Setting a feature changes nothing in the restriction to a set of features that lacks it. -/
theorem restrict_setFeature (hf : f ∉ C) (s : Segment) (v : Bool) :
    restrict C (s.setFeature f v) = restrict C s :=
  restrict_eq_restrict_iff.2 (eqOn_setFeature hf s v)

/-- Restricting to a feature set a segment that has taken another's values on the set keeps
the other's values. -/
theorem restrict_piecewise (s t : Segment) : restrict C (piecewise C s t) = restrict C s :=
  Segment.ext (Finset.piecewise_idem_left ..)

/-- Restricting to one feature set and then another keeps the features in both. -/
theorem restrict_restrict (s : Segment) : restrict D (restrict C s) = restrict (C ∩ D) s := by
  refine ext' fun f ↦ ?_
  by_cases hD : f ∈ D <;> by_cases hC : f ∈ C <;> simp [restrict_apply, hC, hD]

end Segment

/-! ### Distinctive feature sets -/

/-- A feature set is distinctive for an inventory when no two segments of the inventory agree
on it. -/
def IsDistinctive (C : Finset Feature) (I : Finset Segment) : Prop :=
  Set.InjOn (Segment.restrict C) (I : Set Segment)

theorem isDistinctive_iff :
    IsDistinctive C I ↔ ∀ s ∈ I, ∀ t ∈ I, Set.EqOn s t ↑C → s = t := by
  simp only [IsDistinctive, Set.InjOn, Finset.mem_coe, Segment.restrict_eq_restrict_iff]

instance : Decidable (IsDistinctive C I) :=
  decidable_of_iff (∀ s ∈ I, ∀ t ∈ I, (∀ f ∈ C, s f = t f) → s = t) isDistinctive_iff.symm

/-- A distinctive feature set stays distinctive when features are added and segments removed. -/
theorem IsDistinctive.mono (h : IsDistinctive C I) (hCD : C ⊆ D) (hJI : J ⊆ I) :
    IsDistinctive D J :=
  isDistinctive_iff.2 fun s hs t ht he ↦
    isDistinctive_iff.1 h s (hJI hs) t (hJI ht) (he.mono (Finset.coe_subset.2 hCD))

end Phonology

