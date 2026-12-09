module

public import Mathlib.Order.Antichain
public import Mathlib.Order.Minimal
public import Mathlib.Data.Set.Lattice.Image

/-!
# Minimal covers and super covers

A family `C` of sets covers a set `S` when `S ⊆ ⋃₀ C`. It is a minimal cover when no proper
subfamily covers `S`, and a super cover when it is nonempty and each of its members also meets
`S`. A cover is minimal exactly when each member contains a point of `S` that no other member
contains, so within `S` no member of a minimal cover is included in another. Some part of `S` is
super covered by `C` exactly when each member of `C` meets `S`, and some nonempty part is
minimally covered exactly when each member has a point of `S` to itself. A minimal cover of a
nonempty set is a super cover.

Modals over a disjunction ask the disjuncts to divide up the relevant worlds, as a super cover
for [simons-2005] and as a minimal cover for [booth-2022a].

## Main definitions

* `MinimalCovering.IsMinCover`: minimal covers.
* `MinimalCovering.IsSuperCover`: super covers.

## Main results

* `MinimalCovering.isMinCover_iff_inter_sdiff`: a cover is minimal exactly when each member has a
  covered point to itself.
* `MinimalCovering.IsMinCover.eq_of_inter_subset`: within the covered set, no member of a minimal
  cover is included in another.
* `MinimalCovering.exists_isSuperCover_iff`: some part of a set is super covered exactly when
  each member meets the set.
* `MinimalCovering.exists_isMinCover_iff`: some nonempty part of a set is minimally covered
  exactly when each member has a point of the set to itself.
* `MinimalCovering.IsMinCover.isSuperCover`: a minimal cover of a nonempty set is a super cover.

## Implementation notes

`IsMinCover C S` is mathlib's `Minimal` for the predicate of covering `S`, which is closed
upward, so `Set.minimal_iff_forall_sdiff_singleton` is the characterization by needed members.

## References

* [simons-2005]
* [booth-2022a]
* [booth-2022b]
-/

@[expose] public section

namespace MinimalCovering

variable {W : Type*}

/-- `C` is a minimal cover of `S`: it covers `S`, `S ⊆ ⋃₀ C`, and no proper subfamily does. -/
def IsMinCover (C : Set (Set W)) (S : Set W) : Prop :=
  Minimal (fun X ↦ S ⊆ ⋃₀ X) C

/-- `C` is a super cover of `S` ([simons-2005]): `C` is nonempty, each of its members meets `S`,
and each member of `S` belongs to one of them. -/
def IsSuperCover (C : Set (Set W)) (S : Set W) : Prop :=
  C.Nonempty ∧ (∀ c ∈ C, (c ∩ S).Nonempty) ∧ S ⊆ ⋃₀ C

variable {C : Set (Set W)} {S A B X : Set W}

theorem IsMinCover.subset_sUnion (h : IsMinCover C S) : S ⊆ ⋃₀ C :=
  h.prop

/-- A cover is minimal exactly when each member is needed: dropping it leaves part of `S`
uncovered. -/
theorem isMinCover_iff : IsMinCover C S ↔ S ⊆ ⋃₀ C ∧ ∀ c ∈ C, ¬ S ⊆ ⋃₀ (C \ {c}) :=
  Set.minimal_iff_forall_sdiff_singleton fun _ _ hS hXY ↦ hS.trans (Set.sUnion_mono hXY)

/-- A cover is minimal exactly when each member contains a point of `S` that no other member
contains. -/
theorem isMinCover_iff_inter_sdiff :
    IsMinCover C S ↔ S ⊆ ⋃₀ C ∧ ∀ c ∈ C, (S ∩ (c \ ⋃₀ (C \ {c}))).Nonempty := by
  refine isMinCover_iff.trans (and_congr_right fun hS ↦ forall₂_congr fun c _ ↦ ?_)
  refine ⟨fun h ↦ ?_, fun ⟨v, hvS, _, hv⟩ h ↦ hv (h hvS)⟩
  obtain ⟨v, hvS, hv⟩ := Set.not_subset.1 h
  obtain ⟨d, hdC, hvd⟩ := hS hvS
  obtain rfl : d = c := by_contra fun hdc ↦ hv ⟨d, ⟨hdC, hdc⟩, hvd⟩
  exact ⟨v, hvS, hvd, hv⟩

/-- Some nonempty part of `S` is minimally covered by `C` exactly when `C` is nonempty and each of
its members contains a point of `S` that no other member contains. -/
theorem exists_isMinCover_iff :
    (∃ S' ⊆ S, S'.Nonempty ∧ IsMinCover C S') ↔
      C.Nonempty ∧ ∀ c ∈ C, (S ∩ (c \ ⋃₀ (C \ {c}))).Nonempty := by
  refine ⟨fun ⟨S', hS', ⟨v, hv⟩, h⟩ ↦ ?_, fun ⟨⟨c₀, hc₀⟩, h⟩ ↦ ?_⟩
  · obtain ⟨c, hc, -⟩ := h.subset_sUnion hv
    exact ⟨⟨c, hc⟩, fun c hc ↦ ((isMinCover_iff_inter_sdiff.1 h).2 c hc).mono
      (Set.inter_subset_inter_left _ hS')⟩
  refine ⟨⋃ c ∈ C, S ∩ (c \ ⋃₀ (C \ {c})), Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left,
    (h c₀ hc₀).mono (Set.subset_biUnion_of_mem hc₀), isMinCover_iff_inter_sdiff.2
      ⟨Set.iUnion₂_subset fun c hc _ hv ↦ ⟨c, hc, hv.2.1⟩, fun c hc ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := h c hc
  exact ⟨v, Set.mem_biUnion hc hv, hv.2⟩

/-- Within the covered set, no member of a minimal cover is included in another. -/
theorem IsMinCover.eq_of_inter_subset (h : IsMinCover C S) (hA : A ∈ C) (hB : B ∈ C)
    (hAB : A ∩ S ⊆ B) : A = B :=
  by_contra fun hne ↦
    let ⟨_, hvS, hvA, hv⟩ := (isMinCover_iff_inter_sdiff.1 h).2 A hA
    hv ⟨B, ⟨hB, Ne.symm hne⟩, hAB ⟨hvA, hvS⟩⟩

theorem IsMinCover.isAntichain (h : IsMinCover C S) : IsAntichain (· ⊆ ·) C :=
  fun _ hA _ hB hne hAB ↦ hne (h.eq_of_inter_subset hA hB (Set.inter_subset_left.trans hAB))

/-- A minimal cover with two members has no member including the covered set. -/
theorem IsMinCover.not_subset (h : IsMinCover C S) (hC : C.Nontrivial) (hX : X ∈ C) : ¬ S ⊆ X :=
  fun hSX ↦
    let ⟨_, hY, hYX⟩ := hC.exists_ne X
    hYX (h.eq_of_inter_subset hY hX (Set.inter_subset_right.trans hSX))

theorem isMinCover_empty_iff : IsMinCover C ∅ ↔ C = ∅ :=
  ⟨fun h ↦ Set.subset_empty_iff.1 (h.le_of_le (Set.empty_subset _) (Set.empty_subset _)),
    fun h ↦ h ▸ ⟨Set.empty_subset _, fun _ _ _ ↦ Set.empty_subset _⟩⟩

theorem IsMinCover.nonempty (h : IsMinCover C S) (hC : C.Nonempty) : S.Nonempty :=
  let ⟨c, hc⟩ := hC
  ((isMinCover_iff_inter_sdiff.1 h).2 c hc).mono Set.inter_subset_left

theorem isMinCover_singleton_iff : IsMinCover {X} S ↔ S.Nonempty ∧ S ⊆ X := by
  simp only [isMinCover_iff_inter_sdiff, Set.sUnion_singleton, Set.mem_singleton_iff, forall_eq,
    sdiff_self, Set.bot_eq_empty, Set.sUnion_empty, Set.sdiff_empty]
  exact ⟨fun ⟨h, hX⟩ ↦ ⟨hX.mono Set.inter_subset_left, h⟩,
    fun ⟨hS, h⟩ ↦ ⟨h, (Set.inter_eq_left.2 h).symm ▸ hS⟩⟩

theorem isMinCover_pair_iff (hAB : A ≠ B) :
    IsMinCover {A, B} S ↔ S ⊆ A ∪ B ∧ ¬ S ⊆ A ∧ ¬ S ⊆ B := by
  simp [isMinCover_iff, Set.pair_sdiff_left hAB, Set.pair_sdiff_right hAB, and_comm]

theorem isMinCover_pair_iff_inter_sdiff (hAB : A ≠ B) :
    IsMinCover {A, B} S ↔ S ⊆ A ∪ B ∧ (S ∩ (A \ B)).Nonempty ∧ (S ∩ (B \ A)).Nonempty := by
  simp [isMinCover_iff_inter_sdiff, Set.pair_sdiff_left hAB, Set.pair_sdiff_right hAB]

theorem exists_isMinCover_pair_iff (hAB : A ≠ B) :
    (∃ S' ⊆ S, S'.Nonempty ∧ IsMinCover {A, B} S') ↔
      (S ∩ (A \ B)).Nonempty ∧ (S ∩ (B \ A)).Nonempty := by
  simp [exists_isMinCover_iff, Set.pair_sdiff_left hAB, Set.pair_sdiff_right hAB]

theorem IsSuperCover.subset_sUnion (h : IsSuperCover C S) : S ⊆ ⋃₀ C :=
  h.2.2

/-- A super cover covers a nonempty set, since its members meet it. -/
theorem IsSuperCover.nonempty (h : IsSuperCover C S) : S.Nonempty :=
  let ⟨c, hc⟩ := h.1
  (h.2.1 c hc).mono Set.inter_subset_right

theorem isSuperCover_pair_iff :
    IsSuperCover {A, B} S ↔ (A ∩ S).Nonempty ∧ (B ∩ S).Nonempty ∧ S ⊆ A ∪ B := by
  simp [IsSuperCover, and_assoc]

/-- Some part of `S` is super covered by `C` exactly when `C` is nonempty and each of its members
meets `S`. -/
theorem exists_isSuperCover_iff :
    (∃ S' ⊆ S, IsSuperCover C S') ↔ C.Nonempty ∧ ∀ c ∈ C, (c ∩ S).Nonempty := by
  refine ⟨fun ⟨S', hS', hC, h, _⟩ ↦ ⟨hC, fun c hc ↦ (h c hc).mono
    (Set.inter_subset_inter_right _ hS')⟩, fun ⟨hC, h⟩ ↦ ⟨S ∩ ⋃₀ C, Set.inter_subset_left, hC,
      fun c hc ↦ ?_, Set.inter_subset_right⟩⟩
  obtain ⟨v, hvc, hvS⟩ := h c hc
  exact ⟨v, hvc, hvS, c, hc, hvc⟩

/-- A point `v` belongs to some part of `S` that `C` super covers exactly when it belongs to `S`
and to a member of `C`, and each member of `C` meets `S`. -/
theorem exists_mem_isSuperCover_iff {v : W} :
    (∃ S' ⊆ S, v ∈ S' ∧ IsSuperCover C S') ↔
      v ∈ S ∧ v ∈ ⋃₀ C ∧ ∀ c ∈ C, (c ∩ S).Nonempty :=
  ⟨fun ⟨_, hS', hv, h⟩ ↦ ⟨hS' hv, h.subset_sUnion hv, (exists_isSuperCover_iff.1 ⟨_, hS', h⟩).2⟩,
    fun ⟨hvS, hvC, h⟩ ↦ ⟨S ∩ ⋃₀ C, Set.inter_subset_left, ⟨hvS, hvC⟩, hvC.imp fun _ ↦ And.left,
      fun c hc ↦ (h c hc).imp fun _ hu ↦ ⟨hu.1, hu.2, c, hc, hu.1⟩, Set.inter_subset_right⟩⟩

/-- A minimal cover of a nonempty set is a super cover, since a member missing the set could be
dropped. -/
theorem IsMinCover.isSuperCover (h : IsMinCover C S) (hS : S.Nonempty) : IsSuperCover C S := by
  obtain ⟨v, hv⟩ := hS
  obtain ⟨c, hc, -⟩ := h.subset_sUnion hv
  exact ⟨⟨c, hc⟩, fun c hc ↦
    let ⟨v, hvS, hvc, _⟩ := (isMinCover_iff_inter_sdiff.1 h).2 c hc
    ⟨v, hvc, hvS⟩, h.subset_sUnion⟩

end MinimalCovering
