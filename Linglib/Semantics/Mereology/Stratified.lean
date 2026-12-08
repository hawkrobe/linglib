module

public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Interval.Set.Defs
public import Linglib.Semantics.Mereology.Atomic

/-!
# Stratified reference

A region `s` stratifies an individual `x` along a map `d` at a granularity `g`, a set of values
of `d`, when `x` is a sum of members of `s` that `d` sends into `g`, the strata. The individuals
that `s` stratifies are `supClosure (s ∩ d ⁻¹' g)`. With `d` a thematic role and `g` the atoms
this is distributivity along the role; with `d` the run time or a measure and `g` the values
below `d x` it is the condition a *for*-adverbial or a pseudopartitive puts on its predicate.

## Main definitions

* `Mereology.stratified`: the individuals a region stratifies along a map at a granularity.

## Main results

* `Mereology.stratified_stratified`, `SupClosed.stratified_subset`: on cumulative regions
  `stratified d g` is idempotent and shrinks its argument, so a cumulative region stratifies each
  of its members exactly when the operator fixes it.
* `Mereology.QUA.mem_stratified_iff`: a quantized region stratifies a member exactly when the
  member is itself a stratum, so never at the granularity of the values below its own.
* `Mereology.exists_notMem_stratified_Iio`: along a map into a well-founded order no nonempty
  region stratifies each of its members at the values below its own.
* `Mereology.mem_stratified_Iio_iff_of_strictMono`: along a strictly monotone map, being
  stratified at the values below one's own does not depend on the map.
* `Mereology.exists_le_of_mem_stratified_isAtom`: the distributive inference, that an individual
  stratified along a sum-preserving role at atomic granularity has, for each atom of its role
  value, a part in the region with that atom as its role value.

## Implementation notes

The granularity is a set of values. Where the source lets it depend on the individual described,
it is the set `Set.Iio (d x)` at each `x`. Regions are closed under binary sums, as in
`Linglib/Semantics/Mereology/Basic.lean`.

The map `d` is total, where the dimensions of [champollion-2017] (thematic roles, traces,
measures) are partial functions. Along a partial dimension the strata are the members of the
region on which it is defined and whose value lies in the granularity, so stratified reference
along it is stratified reference of the region restricted to its domain, along any total map that
agrees with it there.

## References

* [champollion-2017]
-/

@[expose] public section

namespace Mereology

variable {α β : Type*}

section SemilatticeSup

variable [SemilatticeSup α] {d : α → β} {g g' : Set β} {s t : Set α} {x : α}

/-- The individuals that the region `s` stratifies along `d` at granularity `g` are the sums of
members of `s` whose image under `d` lies in `g`. -/
def stratified (d : α → β) (g : Set β) (s : Set α) : Set α :=
  supClosure (s ∩ d ⁻¹' g)

theorem inter_preimage_subset_stratified : s ∩ d ⁻¹' g ⊆ stratified d g s :=
  subset_supClosure

theorem stratified_mono (hs : s ⊆ t) (hg : g ⊆ g') : stratified d g s ⊆ stratified d g' t :=
  supClosure_mono (Set.inter_subset_inter hs (Set.preimage_mono hg))

theorem supClosed_stratified : SupClosed (stratified d g s) :=
  supClosed_supClosure

theorem stratified_subset_supClosure : stratified d g s ⊆ supClosure s :=
  supClosure_mono Set.inter_subset_left

@[simp]
theorem stratified_univ : stratified d Set.univ s = supClosure s := by
  simp [stratified]

theorem _root_.SupClosed.stratified_subset (hs : SupClosed s) : stratified d g s ⊆ s :=
  supClosure_min Set.inter_subset_left hs

@[simp]
theorem stratified_stratified : stratified d g (stratified d g s) = stratified d g s :=
  supClosed_stratified.stratified_subset.antisymm <|
    supClosure_mono fun _ hy ↦ ⟨subset_supClosure hy, hy.2⟩

/-- A cumulative region stratifies each of its members exactly when it is the region of the
individuals it stratifies. -/
theorem _root_.SupClosed.subset_stratified_iff (hs : SupClosed s) :
    s ⊆ stratified d g s ↔ stratified d g s = s :=
  ⟨fun h ↦ hs.stratified_subset.antisymm h, fun h ↦ h.ge⟩

/-- At a granularity closed under sums, along a sum-preserving map, a cumulative region
stratifies exactly its members that are strata, as with the events whose theme is a given
individual. -/
theorem _root_.SupClosed.stratified_eq {F : Type*} [SemilatticeSup β] [FunLike F α β]
    [SupHomClass F α β] (hs : SupClosed s) (hg : SupClosed g) (θ : F) :
    stratified θ g s = s ∩ θ ⁻¹' g :=
  (hs.inter (hg.preimage θ)).supClosure_eq

theorem exists_le_of_mem_stratified (hx : x ∈ stratified d g s) : ∃ y ∈ s, d y ∈ g ∧ y ≤ x :=
  let ⟨y, hy, hle⟩ := exists_le_of_mem_supClosure hx
  ⟨y, hy.1, hy.2, hle⟩

/-- A quantized region stratifies one of its members exactly when the member is itself a
stratum. -/
theorem QUA.mem_stratified_iff (hs : QUA s) (hx : x ∈ s) : x ∈ stratified d g s ↔ d x ∈ g :=
  ⟨fun h ↦ let ⟨_, hy, hg, hle⟩ := exists_le_of_mem_stratified h; hs.eq hy hx hle ▸ hg,
    fun h ↦ inter_preimage_subset_stratified ⟨hx, h⟩⟩

/-! ### Strata below the whole -/

section Iio

variable [Preorder β]

/-- No member of a quantized region is stratified at the values below its own. -/
theorem QUA.notMem_stratified_Iio (hs : QUA s) (hx : x ∈ s) :
    x ∉ stratified d (Set.Iio (d x)) s :=
  fun h ↦ lt_irrefl _ ((hs.mem_stratified_iff hx).1 h)

/-- An individual none of whose parts in the region has a smaller value, as with temperature, is
not stratified at the values below its own. -/
theorem notMem_stratified_Iio (h : ∀ y ∈ s, y ≤ x → ¬ d y < d x) :
    x ∉ stratified d (Set.Iio (d x)) s :=
  fun hx ↦ let ⟨y, hy, hlt, hle⟩ := exists_le_of_mem_stratified hx; h y hy hle hlt

/-- Along a map into a well-founded order a nonempty region has a member that is not stratified
at the values below its own, one of least value. A region can stratify each of its members this
way only along a map whose values descend without end, as intervals of dense time do. -/
theorem exists_notMem_stratified_Iio [WellFoundedLT β] (hs : s.Nonempty) :
    ∃ x ∈ s, x ∉ stratified d (Set.Iio (d x)) s :=
  let ⟨_, ⟨x, hx, rfl⟩, hmin⟩ := wellFounded_lt.has_min (d '' s) (hs.image d)
  ⟨x, hx, notMem_stratified_Iio fun y hy _ ↦ hmin (d y) ⟨y, hy, rfl⟩⟩

/-- An individual stratified at the values below its own is a sum of proper parts in the
region. -/
theorem mem_supClosure_inter_Iio_of_mem_stratified (hx : x ∈ stratified d (Set.Iio (d x)) s) :
    x ∈ supClosure (s ∩ Set.Iio x) :=
  have h : s ∩ d ⁻¹' Set.Iio (d x) ∩ Set.Iic x ⊆ s ∩ Set.Iio x := fun _ hy ↦
    ⟨hy.1.1, hy.2.lt_of_ne fun h ↦ lt_irrefl (d x) (h ▸ hy.1.2)⟩
  supClosure_mono h (mem_supClosure_inter_Iic.2 hx)

/-- Along a strictly monotone map, as a monotonic measure is, an individual is stratified at the
values below its own exactly when it is a sum of proper parts in the region. -/
theorem mem_stratified_Iio_iff_of_strictMono (hd : StrictMono d) :
    x ∈ stratified d (Set.Iio (d x)) s ↔ x ∈ supClosure (s ∩ Set.Iio x) :=
  have h : s ∩ Set.Iio x ⊆ s ∩ d ⁻¹' Set.Iio (d x) := fun _ hy ↦ ⟨hy.1, hd hy.2⟩
  ⟨mem_supClosure_inter_Iio_of_mem_stratified, fun hx ↦ supClosure_mono h hx⟩

end Iio

end SemilatticeSup

/-! ### Atomic strata -/

/-- The distributive inference: an individual stratified along a sum-preserving map into a
distributive lattice at atomic granularity has, for each atom below its value, a part in the
region whose value is that atom. -/
theorem exists_le_of_mem_stratified_isAtom {F : Type*} [SemilatticeSup α] [DistribLattice β]
    [OrderBot β] [FunLike F α β] [SupHomClass F α β] {θ : F} {s : Set α} {x : α} {a : β}
    (hx : x ∈ stratified θ {b | IsAtom b} s) (ha : IsAtom a) (hle : a ≤ θ x) :
    ∃ y ∈ s, y ≤ x ∧ θ y = a := by
  induction hx using supClosure_induction with
  | mem y hy => exact ⟨y, hy.1, le_rfl, (((hy.2 : IsAtom (θ y)).le_iff_eq ha.1).1 hle).symm⟩
  | sup y z _ _ ihy ihz =>
    rw [map_sup] at hle
    obtain h | h := ha.le_sup_iff.1 hle
    · obtain ⟨w, hw, hwy, rfl⟩ := ihy h
      exact ⟨w, hw, hwy.trans le_sup_left, rfl⟩
    · obtain ⟨w, hw, hwz, rfl⟩ := ihz h
      exact ⟨w, hw, hwz.trans le_sup_right, rfl⟩

end Mereology
