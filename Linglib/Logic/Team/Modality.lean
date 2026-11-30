module

public import Linglib.Logic.Team.Connectives

/-!
# Modalities of team logics

A relation on the points, given as the finite set `R x` of successors of each point `x`, lifts to
operations on team properties. The flat modalities ask something of the successor set of each
point of a team: `Team.nec R P` that it be in `P`, and `Team.poss R P` that it have a non-empty
part in `P`, so that `poss R P` is `nec R` of the upper closure of the non-empty teams of `P`.

## Main definitions

* `Team.nec`, `Team.poss`: the flat modalities, those of BSML.
* `Team.IsStateBased`, `Team.IsIndisputable`: every point of a team sees exactly the team, or
  all of them see the same points.

## Main results

* `Team.nec_flat`, `Team.poss_flat`: on a flat property each modality is the flat property of the
  classical modality.
* `Team.poss_sups_diff_empty`: free choice for the flat possibility modality.

## References

* [aloni-2022]
* [aloni-anttila-yang-2024]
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
  nec R ↑(upperClosure (P \ {∅}))

@[simp] theorem mem_nec : t ∈ nec R P ↔ ∀ x ∈ t, R x ∈ P := Iff.rfl

@[simp] theorem mem_poss : t ∈ poss R P ↔ ∀ x ∈ t, ∃ s ⊆ R x, s.Nonempty ∧ s ∈ P :=
  forall₂_congr fun _ _ ↦ mem_upperClosure_diff_empty

theorem poss_mono (h : P ⊆ Q) : poss R P ⊆ poss R Q :=
  fun _ ht x hx ↦ upperClosure_min ((Set.sdiff_subset_sdiff_left h).trans subset_upperClosure)
    (upperClosure _).upper (ht x hx)

theorem nec_inter (R : α → Finset α) (P Q : TeamProperty α) :
    nec R (P ∩ Q) = nec R P ∩ nec R Q :=
  Set.ext fun _ ↦ forall₂_and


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
theorem IsStateBased.mem_poss (h : IsStateBased R t) (ht : t ∈ upperClosure (P \ {∅})) :
    t ∈ poss R P :=
  mem_nec.2 fun w hw ↦ (h w hw).symm ▸ ht

/-- Under an indisputable relation, a possibility throughout a non-empty part of a team is a
possibility throughout the team. -/
theorem IsIndisputable.mem_poss {s : Finset α} (h : IsIndisputable R t) (hst : s ⊆ t)
    (hs : s.Nonempty) (hP : s ∈ poss R P) : t ∈ poss R P :=
  let ⟨v, hv⟩ := hs
  mem_nec.2 fun w hw ↦ h w hw v (hst hv) ▸ mem_nec.1 hP v hv

/-! ### Closure properties -/

variable [DecidableEq α]

theorem supClosed_nec (R : α → Finset α) (P : TeamProperty α) : SupClosed (nec R P) :=
  supClosed_flat _

theorem supClosed_poss (R : α → Finset α) (P : TeamProperty α) : SupClosed (poss R P) :=
  supClosed_flat _

/-- The flat necessity modality of any team property is an ideal of teams. -/
theorem isIdeal_nec (R : α → Finset α) (P : TeamProperty α) : Order.IsIdeal (nec R P) :=
  isIdeal_flat _

/-- The flat possibility modality of any team property is an ideal of teams. -/
theorem isIdeal_poss (R : α → Finset α) (P : TeamProperty α) : Order.IsIdeal (poss R P) :=
  isIdeal_flat _

/-! ### Free choice -/

/-- Free choice for the flat possibility modality: each point of a team has a non-empty set of
successors that splits into a non-empty part in `P` and one in `Q` exactly when it has a
non-empty set of successors in each. -/
theorem poss_sups_diff_empty (R : α → Finset α) (P Q : TeamProperty α) :
    poss R ((P \ {∅}) ⊻ (Q \ {∅})) = poss R P ∩ poss R Q := by
  rw [poss, Set.sdiff_singleton_eq_self (empty_notMem_sups_diff_empty P _), upperClosure_sups,
    UpperSet.coe_sup, nec_inter]; rfl

end Team
