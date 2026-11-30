module

public import Mathlib.Order.Hom.BoundedLattice
public import Linglib.Logic.Team.Connectives

/-!
# Modalities of team logics

A relation on the points, given as the finite set `R x` of successors of each point `x`, lifts to
operations on team properties in two ways. The flat modalities ask something of the successor set
of each point of a team: `Team.nec R P` that it be in `P`, and `Team.poss R P` that it have a
non-empty part in `P`, so that `poss R P = nec R (might P)`. The image modalities ask something of
the successors of the team as a whole: `Team.necImage R P` that their union be in `P`, and
`Team.possLax R P` that some set of them containing a successor of each point be in `P`.

## Main definitions

* `Team.nec`, `Team.poss`: the flat modalities, those of BSML.
* `Team.biUnionHom`, `Team.necImage`, `Team.possLax`: the union of the successor sets and the image
  modalities, those of modal dependence and inclusion logic and of the quantifiers of QBSML.
* `Team.IsStateBased`, `Team.IsIndisputable`: every point of a team sees exactly the team, or
  all of them see the same points.

## Main results

* `Team.nec_flat`, `Team.poss_flat`, `Team.necImage_flat`, `Team.possLax_flat`: on a flat
  property each modality is the flat property of the classical modality.
* `Team.nec_union`, `Team.poss_union`: the flat modalities send unions to tensor disjunctions.
* `Team.poss_inter_ne_sups`: free choice for the flat possibility modality.

## Implementation notes

`Team.necImage R` is a preimage under the `SupBotHom` `Team.biUnionHom R`, so its closure lemmas
are those of preimages under lattice homomorphisms.

## References

* [aloni-2022]
* [aloni-anttila-yang-2024]
* [anttila-haggblom-yang-2025]
* [vaananen-2008]
-/

@[expose] public section

open scoped SetFamily

namespace Team

variable {α : Type*} {p q : α → Prop} {P Q : TeamProperty α} {R : α → Finset α}
  {t : Finset α}

/-! ### The flat modalities -/

/-- The flat necessity modality over successor sets `R` holds of a team when the successor set of
each of its points is in `P`. -/
def nec (R : α → Finset α) (P : TeamProperty α) : TeamProperty α :=
  flat fun x ↦ R x ∈ P

/-- The flat possibility modality holds of a team when each of its points has a non-empty set of
successors in `P`: it is `nec` of the teams with a non-empty part in `P`. -/
def poss (R : α → Finset α) (P : TeamProperty α) : TeamProperty α :=
  nec R (might P)

@[simp] theorem mem_nec : t ∈ nec R P ↔ ∀ x ∈ t, R x ∈ P := Iff.rfl

@[simp] theorem mem_poss : t ∈ poss R P ↔ ∀ x ∈ t, ∃ s ⊆ R x, s.Nonempty ∧ s ∈ P :=
  forall₂_congr fun _ _ ↦ mem_might

instance nec.instDecidableMem (R : α → Finset α) (P : TeamProperty α) [DecidablePred (· ∈ P)]
    (t : Finset α) : Decidable (t ∈ nec R P) :=
  inferInstanceAs (Decidable (∀ x ∈ t, R x ∈ P))

theorem poss_mono (h : P ⊆ Q) : poss R P ⊆ poss R Q :=
  fun _ ht x hx ↦ might_mono h (ht x hx)

theorem nec_inter (R : α → Finset α) (P Q : TeamProperty α) :
    nec R (P ∩ Q) = nec R P ∩ nec R Q :=
  Set.ext fun _ ↦ forall₂_and

theorem isFlat_nec (R : α → Finset α) (P : TeamProperty α) : IsFlat (nec R P) := isFlat_flat _

theorem isFlat_poss (R : α → Finset α) (P : TeamProperty α) : IsFlat (poss R P) := isFlat_flat _

theorem poss_flat (R : α → Finset α) (p : α → Prop) :
    poss R (flat p) = flat fun x ↦ ∃ y ∈ R x, p y :=
  Set.ext fun _ ↦ mem_poss.trans (forall₂_congr fun x _ ↦ exists_nonempty_subset_forall_iff (R x) p)

theorem nec_flat (R : α → Finset α) (p : α → Prop) :
    nec R (flat p) = flat fun x ↦ ∀ y ∈ R x, p y := rfl

/-! ### State-based relations -/

/-- `R` is state-based on the team `t` when every point of `t` sees exactly `t`
([aloni-2022] Definition 5). -/
def IsStateBased (R : α → Finset α) (t : Finset α) : Prop :=
  ∀ w ∈ t, R w = t

instance [DecidableEq α] (R : α → Finset α) (t : Finset α) : Decidable (IsStateBased R t) :=
  inferInstanceAs (Decidable (∀ w ∈ t, _))

/-- `R` is indisputable on the team `t` when all points of `t` see the same points
([aloni-2022] Definition 5). -/
def IsIndisputable (R : α → Finset α) (t : Finset α) : Prop :=
  ∀ w ∈ t, ∀ v ∈ t, R w = R v

theorem IsStateBased.isIndisputable (h : IsStateBased R t) : IsIndisputable R t :=
  fun w hw v hv ↦ (h w hw).trans (h v hv).symm

/-- On a team that a state-based relation sends each point to, having a non-empty part in `P` is
a possibility of `P`. -/
theorem IsStateBased.mem_poss (h : IsStateBased R t) (ht : t ∈ might P) : t ∈ poss R P :=
  mem_nec.2 fun w hw ↦ (h w hw).symm ▸ ht

/-- Under an indisputable relation, a possibility throughout a non-empty part of a team is a
possibility throughout the team. -/
theorem IsIndisputable.mem_poss {s : Finset α} (h : IsIndisputable R t) (hst : s ⊆ t)
    (hs : s.Nonempty) (hP : s ∈ poss R P) : t ∈ poss R P :=
  let ⟨v, hv⟩ := hs
  mem_nec.2 fun w hw ↦ h w hw v (hst hv) ▸ mem_nec.1 hP v hv

/-! ### The image modalities -/

variable [DecidableEq α]

/-- The union of the successor sets of a team's points, `t ↦ t.biUnion R`, as a `SupBotHom`. -/
def biUnionHom {β : Type*} [DecidableEq β] (R : α → Finset β) :
    SupBotHom (Finset α) (Finset β) where
  toFun t := t.biUnion R
  map_sup' _ _ := Finset.union_biUnion
  map_bot' := Finset.biUnion_empty

@[simp] theorem biUnionHom_apply {β : Type*} [DecidableEq β] (R : α → Finset β) (t : Finset α) :
    biUnionHom R t = t.biUnion R := rfl

/-- The necessity modality of modal dependence logic holds of a team when the union of the
successor sets of its points is in `P` ([vaananen-2008] clause (T9), p. 245). -/
def necImage (R : α → Finset α) (P : TeamProperty α) : TeamProperty α :=
  biUnionHom R ⁻¹' P

/-- The lax possibility modality of modal inclusion logic holds of a team when some set of
successors of its points is in `P` and contains a successor of each point
([anttila-haggblom-yang-2025] Definition 2.2). -/
def possLax (R : α → Finset α) (P : TeamProperty α) : TeamProperty α :=
  {t | ∃ S ⊆ t.biUnion R, (∀ x ∈ t, ∃ y ∈ S, y ∈ R x) ∧ S ∈ P}

@[simp] theorem mem_necImage : t ∈ necImage R P ↔ t.biUnion R ∈ P := Iff.rfl

@[simp] theorem mem_possLax :
    t ∈ possLax R P ↔ ∃ S ⊆ t.biUnion R, (∀ x ∈ t, ∃ y ∈ S, y ∈ R x) ∧ S ∈ P := Iff.rfl

instance poss.instDecidableMem (R : α → Finset α) (P : TeamProperty α)
    [DecidablePred (· ∈ P)] (t : Finset α) : Decidable (t ∈ poss R P) :=
  decidable_of_iff (∀ x ∈ t, ∃ s ∈ (R x).powerset, s.Nonempty ∧ s ∈ P) <| by
    simp only [mem_poss, Finset.mem_powerset]

instance necImage.instDecidableMem (R : α → Finset α) (P : TeamProperty α)
    [DecidablePred (· ∈ P)] (t : Finset α) : Decidable (t ∈ necImage R P) :=
  inferInstanceAs (Decidable (t.biUnion R ∈ P))

instance possLax.instDecidableMem [Fintype α] (R : α → Finset α) (P : TeamProperty α)
    [DecidablePred (· ∈ P)] (t : Finset α) : Decidable (t ∈ possLax R P) :=
  inferInstanceAs (Decidable (∃ S ⊆ t.biUnion R, (∀ x ∈ t, ∃ y ∈ S, y ∈ R x) ∧ S ∈ P))

theorem _root_.IsLowerSet.necImage (hP : IsLowerSet P) : IsLowerSet (necImage R P) :=
  hP.preimage (OrderHomClass.mono (biUnionHom R))

theorem _root_.SupClosed.necImage (hP : SupClosed P) : SupClosed (necImage R P) :=
  hP.preimage (biUnionHom R)

theorem empty_mem_necImage (hP : ∅ ∈ P) : ∅ ∈ necImage R P :=
  show biUnionHom R ⊥ ∈ P from (map_bot (biUnionHom R)).symm ▸ hP

theorem _root_.IsLowerSet.possLax (hP : IsLowerSet P) : IsLowerSet (possLax R P) := by
  rintro s t hts ⟨S, -, hS, hSP⟩
  refine ⟨S.filter (· ∈ t.biUnion R), fun _ hy ↦ (Finset.mem_filter.mp hy).2,
    fun x hx ↦ ?_, hP (Finset.filter_subset _ _) hSP⟩
  exact (hS x (hts hx)).imp fun y ⟨hy, hr⟩ ↦
    ⟨Finset.mem_filter.mpr ⟨hy, Finset.mem_biUnion.mpr ⟨x, hx, hr⟩⟩, hr⟩

theorem _root_.SupClosed.possLax (hP : SupClosed P) : SupClosed (possLax R P) := by
  rintro s ⟨S, hSs, hS, hSP⟩ t ⟨T, hTt, hT, hTP⟩
  refine ⟨S ∪ T, ?_, fun x hx ↦ ?_, hP hSP hTP⟩
  · show S ∪ T ⊆ (s ∪ t).biUnion R
    rw [Finset.union_biUnion]
    exact Finset.union_subset_union hSs hTt
  · rcases Finset.mem_union.mp hx with h | h
    · exact (hS x h).imp fun _ ⟨hy, hr⟩ ↦ ⟨Finset.mem_union_left _ hy, hr⟩
    · exact (hT x h).imp fun _ ⟨hy, hr⟩ ↦ ⟨Finset.mem_union_right _ hy, hr⟩

theorem empty_mem_possLax (hP : ∅ ∈ P) : ∅ ∈ possLax R P :=
  ⟨∅, Finset.empty_subset _, fun _ hx ↦ absurd hx (Finset.notMem_empty _), hP⟩

theorem mem_possLax_flat : t ∈ possLax R (flat p) ↔ ∀ x ∈ t, ∃ y ∈ R x, p y where
  mp := fun ⟨_, _, hS, hSp⟩ x hx ↦ (hS x hx).imp fun _ ⟨hyS, hyR⟩ ↦ ⟨hyR, hSp _ hyS⟩
  mpr h := by
    classical
    exact ⟨(t.biUnion R).filter p, Finset.filter_subset _ _, fun x hx ↦ (h x hx).imp
      fun _ ⟨hyR, hy⟩ ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hyR⟩, hy⟩, hyR⟩,
      fun _ hy ↦ (Finset.mem_filter.mp hy).2⟩

theorem possLax_flat (R : α → Finset α) (p : α → Prop) :
    possLax R (flat p) = flat fun x ↦ ∃ y ∈ R x, p y :=
  Set.ext fun _ ↦ mem_possLax_flat

theorem mem_necImage_flat : t ∈ necImage R (flat p) ↔ ∀ x ∈ t, ∀ y ∈ R x, p y := by
  simp only [mem_necImage, mem_flat, Finset.mem_biUnion, forall_exists_index, and_imp]
  exact ⟨fun h x hx y hy ↦ h y x hx hy, fun h y x hx hy ↦ h x hx y hy⟩

theorem necImage_flat (R : α → Finset α) (p : α → Prop) :
    necImage R (flat p) = flat fun x ↦ ∀ y ∈ R x, p y :=
  Set.ext fun _ ↦ mem_necImage_flat

/-! ### The flat modalities and the tensor disjunction -/

theorem nec_union (R : α → Finset α) (P Q : TeamProperty α) :
    nec R (P ∪ Q) = nec R P ⊻ nec R Q := by
  rw [nec, nec, nec, flat_sups_flat]; rfl

/-- The flat possibility modality turns a union into a split disjunction. This is the law
behind `◇(φ ⩔ ψ) ≡ ◇φ ∨ ◇ψ` in [aloni-anttila-yang-2024]. -/
theorem poss_union (R : α → Finset α) (P Q : TeamProperty α) :
    poss R (P ∪ Q) = poss R P ⊻ poss R Q := by
  rw [poss, poss, poss, might_union, nec_union]

/-- Free choice for the flat possibility modality. -/
theorem poss_inter_ne_sups (R : α → Finset α) (P Q : TeamProperty α) :
    poss R ((P ∩ ne) ⊻ (Q ∩ ne)) = poss R P ∩ poss R Q := by
  rw [poss, might_inter_ne_sups, nec_inter]; rfl

end Team
