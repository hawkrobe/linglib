module

public import Linglib.Semantics.Quantifier.NumberTree.Basic
public import Linglib.Semantics.Quantifier.QuantityInvariant
public import Linglib.Semantics.Quantifier.Invariants
public import Linglib.Core.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Finite.Sum

/-!
# The determiner denotation of a tree of numbers

This file relates the trees of numbers to the determiner denotations on a universe. A tree `q` has
the determiner denotation `q.toDet A B ↔ q |A \ B| |A ∩ B|`, and a determiner denotation `d` has
the tree `ofDet d`, which holds of `(a, b)` if `d` holds of some `A` and `B` with those sizes.

## Main definitions

* `Quantifier.NumberTree.toDet`: the determiner denotation of a tree on a universe.
* `Quantifier.NumberTree.ofDet`: the tree of a determiner denotation.
* `Quantifier.Det.Cardinal`: a determiner denotation is cardinal if it depends only on
  `|A ∩ B|`.

## Main results

* `Quantifier.NumberTree.ofDet_iff`: a conservative, permutation-invariant determiner denotation
  on a finite universe holds of `A` and `B` if and only if its tree holds of `|A \ B|` and
  `|A ∩ B|`.
* `Quantifier.NumberTree.gc_ofDet_toDet`: `ofDet` and `toDet` form a Galois connection.
* `Quantifier.NumberTree.conservative_toDet`: the determiner denotation of a tree is
  conservative.
* `Quantifier.Det.cardinal_iff_intersective_and_quantityInvariant`: on a finite universe the
  cardinal determiner denotations are the intersective, permutation-invariant ones.

## Implementation notes

Sizes are `Set.ncard`, which is `0` on an infinite set, so the theorems that relate a tree to a
determiner denotation assume a finite universe.

## TODO

* Prove that on a universe of `n` individuals `ofDet` is a bijection from the conservative,
  quantity-invariant quantifiers onto the sets of points in rows `0` to `n`, which with
  `card_powerset_points` gives van Benthem's count.

## References

* [keenan-stavi-1986]
* [peters-westerstahl-2006]
* [van-benthem-1984]
-/

@[expose] public section

namespace Quantifier

namespace NumberTree

variable {q : NumberTree} {a b : ℕ}

/-! ### The tree of a determiner denotation

A determiner denotation counts its arguments with `Set.ncard`, which asks for no decidability;
the counts are meaningful when the sets are finite. -/

section OfDet

open Det

variable {α : Type*} {d : Det α} {A B A' B' : Set α}

/-- A determiner denotation has quantity when `d A B` depends only on the sizes of the four cells
of the Venn diagram, `A ∩ B`, `A \ B`, `B \ A` and `(A ∪ B)ᶜ`. -/
def _root_.Quantifier.Det.Quantity (d : Det α) : Prop :=
  ∀ A B A' B' : Set α, (A ∩ B).ncard = (A' ∩ B').ncard → (A \ B).ncard = (A' \ B').ncard →
    (B \ A).ncard = (B' \ A').ncard → (A ∪ B)ᶜ.ncard = (A' ∪ B')ᶜ.ncard → (d A B ↔ d A' B')

open Classical in
private theorem nat_card_fiber (A B : Set α) (p q : Bool) :
    Nat.card {x // (decide (x ∈ A), decide (x ∈ B)) = (p, q)} =
      ((bif p then A else Aᶜ) ∩ (bif q then B else Bᶜ)).ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by cases p <;> cases q <;> simp)

theorem _root_.Quantifier.Det.QuantityInvariant.quantity [Finite α] (h : d.QuantityInvariant) :
    d.Quantity := by
  classical
  intro A B A' B' hTT hTF hFT hFF
  have hFT' : (Aᶜ ∩ B).ncard = (A'ᶜ ∩ B').ncard := by
    rwa [Set.inter_comm, Set.inter_comm A'ᶜ]
  rw [Set.compl_union, Set.compl_union] at hFF
  obtain ⟨e, he⟩ := Equiv.exists_comp_eq_of_card_fiber_eq
    (f := fun x ↦ (decide (x ∈ A'), decide (x ∈ B')))
    (g := fun x ↦ (decide (x ∈ A), decide (x ∈ B)))
    fun ⟨p, q⟩ ↦ by
      rw [nat_card_fiber, nat_card_fiber]
      cases p <;> cases q
      exacts [hFF, hFT', hTF, hTT]
  have hA : e ⁻¹' A' = A := Set.ext fun x ↦ decide_eq_decide.1 (congrArg Prod.fst (congrFun he x))
  have hB : e ⁻¹' B' = B := Set.ext fun x ↦ decide_eq_decide.1 (congrArg Prod.snd (congrFun he x))
  rw [← h e A' B', hA, hB]

private theorem ncard_preimage_perm (σ : Equiv.Perm α) (s : Set α) : (σ ⁻¹' s).ncard = s.ncard :=
  Set.ncard_preimage_of_injective_subset_range σ.injective (by simp)

theorem _root_.Quantifier.Det.Quantity.quantityInvariant (h : d.Quantity) :
    d.QuantityInvariant :=
  fun σ A B ↦ h _ _ A B (ncard_preimage_perm σ (A ∩ B)) (ncard_preimage_perm σ (A \ B))
    (ncard_preimage_perm σ (B \ A)) (ncard_preimage_perm σ (A ∪ B)ᶜ)

/-- A conservative, permutation-invariant determiner denotation on a finite universe depends only
on `|A \ B|` and `|A ∩ B|`. -/
theorem _root_.Quantifier.Det.iff_of_ncard_eq [Finite α] (hC : d.Conservative)
    (hQ : d.QuantityInvariant) (hd : (A \ B).ncard = (A' \ B').ncard)
    (hi : (A ∩ B).ncard = (A' ∩ B').ncard) : d A B ↔ d A' B' := by
  have hA := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
  have hA' := Set.ncard_inter_add_ncard_sdiff_eq_ncard A' B'
  have hc := Set.ncard_add_ncard_compl A
  have hc' := Set.ncard_add_ncard_compl A'
  rw [hC A B, hC A' B']
  refine hQ.quantity _ _ _ _ ?_ ?_ ?_ ?_
  · rwa [Set.inter_eq_right.2 Set.inter_subset_left, Set.inter_eq_right.2 Set.inter_subset_left]
  · rwa [Set.sdiff_self_inter, Set.sdiff_self_inter]
  · rw [Set.sdiff_eq_empty.2 Set.inter_subset_left, Set.sdiff_eq_empty.2 Set.inter_subset_left]
  · rw [Set.union_eq_left.2 Set.inter_subset_left, Set.union_eq_left.2 Set.inter_subset_left]
    omega

/-- A quantity-invariant quantifier on a finite universe holds of sets of the same size alike. -/
theorem _root_.Quantifier.QuantityInvariant.iff_of_ncard_eq [Finite α] {Q : Quantifier α}
    (hQ : Q.QuantityInvariant) {B B' : Set α} (h : B.ncard = B'.ncard) : Q B ↔ Q B' := by
  have hd : Det.QuantityInvariant (fun _ B ↦ Q B : Det α) := fun σ _ B ↦ hQ σ B
  refine hd.quantity Set.univ B Set.univ B' (by simpa) ?_ (by simp) (by simp)
  have := Set.ncard_add_ncard_compl B
  have := Set.ncard_add_ncard_compl B'
  rw [← Set.compl_eq_univ_sdiff, ← Set.compl_eq_univ_sdiff]
  omega

/-- A conservative permutation-invariant determiner denotation that is asymmetric fails of `A` and
`B` when `A \ B` and `B \ A` have the same size. -/
theorem _root_.Quantifier.Det.not_apply_of_asymm [Finite α] (hC : d.Conservative)
    (hQ : d.QuantityInvariant) [Std.Asymm d] (h : (A \ B).ncard = (B \ A).ncard) : ¬ d A B :=
  fun hd ↦ Std.Asymm.asymm A B hd ((Det.iff_of_ncard_eq hC hQ h (by rw [Set.inter_comm])).1 hd)

/-- The tree of a determiner denotation holds of `(a, b)` when the denotation holds of some `A`
and `B` with `|A \ B| = a` and `|A ∩ B| = b`. -/
def ofDet (d : Det α) : NumberTree := fun a b ↦
  ∃ A B : Set α, (A \ B).ncard = a ∧ (A ∩ B).ncard = b ∧ d A B

/-- A conservative, permutation-invariant determiner denotation on a finite universe holds of `A`
and `B` exactly when its tree holds of `|A \ B|` and `|A ∩ B|`. -/
theorem ofDet_iff [Finite α] (hC : d.Conservative) (hQ : d.QuantityInvariant) (A B : Set α) :
    ofDet d (A \ B).ncard (A ∩ B).ncard ↔ d A B :=
  ⟨fun ⟨_, _, hd, hi, h⟩ ↦ (Det.iff_of_ncard_eq hC hQ hd hi).mp h, fun h ↦ ⟨A, B, rfl, rfl, h⟩⟩

/-- The determiner denotation of a tree holds of `A` and `B` when the tree holds of `|A \ B|` and
`|A ∩ B|`. -/
def toDet (q : NumberTree) : Det α := fun A B ↦ q (A \ B).ncard (A ∩ B).ncard

theorem toDet_apply (q : NumberTree) (A B : Set α) :
    q.toDet A B ↔ q (A \ B).ncard (A ∩ B).ncard := Iff.rfl

theorem ofDet_le_iff_le_toDet {q : NumberTree} : ofDet d ≤ q ↔ d ≤ q.toDet :=
  ⟨fun h A B hd ↦ h _ _ ⟨A, B, rfl, rfl, hd⟩, fun h _ _ ⟨A, B, ha, hb, hd⟩ ↦ ha ▸ hb ▸ h A B hd⟩

/-- Reading the tree off a determiner denotation and reading a tree back as a determiner denotation
form a Galois connection. -/
theorem gc_ofDet_toDet : GaloisConnection (ofDet (α := α)) toDet :=
  fun _ _ ↦ ofDet_le_iff_le_toDet

theorem le_toDet_ofDet (d : Det α) : d ≤ (ofDet d).toDet := gc_ofDet_toDet.le_u_l d

/-- A conservative, permutation-invariant determiner denotation on a finite universe is the
determiner denotation of its tree. -/
theorem toDet_ofDet [Finite α] (hC : d.Conservative) (hQ : d.QuantityInvariant) :
    (ofDet d).toDet = d :=
  funext₂ fun A B ↦ propext (ofDet_iff hC hQ A B)

@[simp] theorem toDet_inf (q r : NumberTree) : (q ⊓ r).toDet = (q.toDet ⊓ r.toDet : Det α) := rfl

@[simp] theorem toDet_sup (q r : NumberTree) : (q ⊔ r).toDet = (q.toDet ⊔ r.toDet : Det α) := rfl

@[simp] theorem toDet_top : (⊤ : NumberTree).toDet = (⊤ : Det α) := rfl

@[simp] theorem toDet_bot : (⊥ : NumberTree).toDet = (⊥ : Det α) := rfl

/-- `toDet` as a complete lattice homomorphism from the trees to the determiner denotations. -/
def toDetHom : CompleteLatticeHom NumberTree (Det α) where
  toFun := toDet
  map_sInf' S := by funext A B; simp [toDet, sInf_apply]
  map_sSup' S := by funext A B; simp [toDet, sSup_apply]

@[simp] theorem coe_toDetHom : ⇑(toDetHom (α := α)) = toDet := rfl

@[simp] theorem toDet_compl (q : NumberTree) : qᶜ.toDet = (q.toDetᶜ : Det α) := rfl

@[simp] theorem toDet_innerNeg (q : NumberTree) :
    q.innerNeg.toDet = (q.toDet : Det α).innerNeg := by
  funext A B; simp only [toDet, innerNeg_apply, Det.innerNeg, Set.sdiff_compl]; rfl

/-- On a finite universe the determiner denotation of a decidable tree is decidable at decidable
arguments. -/
instance toDet.decidable [Fintype α] (q : NumberTree) [DecidableRel q] (A B : Set α)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] : Decidable (q.toDet A B) :=
  decidable_of_iff (q (A \ B).toFinset.card (A ∩ B).toFinset.card) <| by
    rw [toDet_apply, Set.ncard_eq_toFinset_card' (A \ B), Set.ncard_eq_toFinset_card' (A ∩ B)]

/-- The determiner denotation of a tree is conservative. -/
theorem conservative_toDet (q : NumberTree) : (q.toDet : Det α).Conservative := fun A B ↦ by
  rw [toDet_apply, toDet_apply, Set.sdiff_self_inter, Set.inter_eq_right.2 Set.inter_subset_left]

theorem quantity_toDet (q : NumberTree) : (q.toDet : Det α).Quantity :=
  fun _ _ _ _ hi hd _ _ ↦ by rw [toDet_apply, toDet_apply, hi, hd]

theorem quantityInvariant_toDet (q : NumberTree) : (q.toDet : Det α).QuantityInvariant :=
  (quantity_toDet q).quantityInvariant

theorem toDet_preimage {β : Type*} {f : α → β} (hf : f.Injective) {A : Set β} (B : Set β)
    (hA : A ⊆ Set.range f) (q : NumberTree) : q.toDet (f ⁻¹' A) (f ⁻¹' B) ↔ q.toDet A B := by
  rw [toDet_apply, toDet_apply, ← Set.preimage_sdiff, ← Set.preimage_inter,
    Set.ncard_preimage_of_injective_subset_range hf (Set.sdiff_subset.trans hA),
    Set.ncard_preimage_of_injective_subset_range hf (Set.inter_subset_left.trans hA)]

/-! ### Cardinal determiner denotations -/

/-- A determiner denotation is cardinal when it depends only on `|A ∩ B|`: `d A B ↔ d A' B'`
whenever `A ∩ B` and `A' ∩ B'` have the same number of members ([keenan-stavi-1986]). -/
def _root_.Quantifier.Det.Cardinal (d : Det α) : Prop :=
  ∀ A B A' B' : Set α, (A ∩ B).ncard = (A' ∩ B').ncard → (d A B ↔ d A' B')

theorem _root_.Quantifier.Det.Cardinal.intersective (h : d.Cardinal) : d.Intersective :=
  fun _ _ _ _ he ↦ h _ _ _ _ (by rw [he])

theorem _root_.Quantifier.Det.Cardinal.quantityInvariant (h : d.Cardinal) :
    d.QuantityInvariant :=
  fun σ A B ↦ h _ _ _ _ (by rw [← Set.preimage_inter]; exact ncard_preimage_perm σ (A ∩ B))

theorem cardinal_toDet_cardinal (s : Set ℕ) : ((cardinal s).toDet : Det α).Cardinal :=
  fun _ _ _ _ h ↦ by rw [toDet_apply, toDet_apply, cardinal_apply, cardinal_apply, h]

/-- A determiner denotation is cardinal if and only if it is the determiner denotation of the
cardinal quantifier of some set of numbers. -/
theorem _root_.Quantifier.Det.cardinal_iff_exists_toDet :
    d.Cardinal ↔ ∃ s : Set ℕ, (cardinal s).toDet = d :=
  ⟨fun h ↦ ⟨{n | ∃ A B : Set α, (A ∩ B).ncard = n ∧ d A B}, funext₂ fun A B ↦ propext
      ⟨fun ⟨_, _, he, hd⟩ ↦ (h _ _ _ _ he).1 hd, fun hd ↦ ⟨A, B, rfl, hd⟩⟩⟩,
    fun ⟨s, hs⟩ ↦ hs ▸ cardinal_toDet_cardinal s⟩

/-- On a finite universe the cardinal determiner denotations are the intersective,
permutation-invariant ones ([keenan-stavi-1986], [peters-westerstahl-2006]). -/
theorem _root_.Quantifier.Det.cardinal_iff_intersective_and_quantityInvariant [Finite α] :
    d.Cardinal ↔ d.Intersective ∧ d.QuantityInvariant :=
  ⟨fun h ↦ ⟨h.intersective, h.quantityInvariant⟩, fun ⟨hi, hq⟩ A B A' B' h ↦
    hi.iff_inter_univ.trans <|
      (Det.iff_of_ncard_eq hi.conservative hq (by simp) (by simpa using h)).trans
        hi.iff_inter_univ.symm⟩

/-- The determiner denotations of the trees of numbers are the determiner denotations that depend
only on `|A \ B|` and `|A ∩ B|`. -/
theorem range_toDet :
    Set.range (toDet : NumberTree → Det α) =
      Det.invariants fun ((A, B) : Set α × Set α) ↦ ((A \ B).ncard, (A ∩ B).ncard) := by
  ext d
  rw [SetLike.mem_coe, Det.mem_invariants_iff_exists]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨fun p ↦ q p.1 p.2, fun A B ↦ hq ▸ Iff.rfl⟩,
    fun ⟨p, hp⟩ ↦ ⟨fun a b ↦ p (a, b), funext₂ fun A B ↦ propext (hp A B).symm⟩⟩

theorem exists_ncard_eq_add_of_subset [Finite α] (A : Set α) {B B' : Set α} (hB : B ⊆ B') :
    ∃ k, (A \ B).ncard = (A \ B').ncard + k ∧ (A ∩ B').ncard = (A ∩ B).ncard + k := by
  refine ⟨((A \ B) ∩ B').ncard, ?_, ?_⟩
  · have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (A \ B) B'
    have e : (A \ B) \ B' = A \ B' := by ext x; have := @hB x; grind
    rw [e] at h
    omega
  · have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (A ∩ B') B
    have e₁ : A ∩ B' ∩ B = A ∩ B := by ext x; have := @hB x; grind
    have e₂ : (A ∩ B') \ B = (A \ B) ∩ B' := by ext; grind
    rw [e₁, e₂] at h
    omega

theorem ScopeMonotone.toDet [Finite α] {q : NumberTree} (h : q.ScopeMonotone) :
    (q.toDet : Det α).ScopeMonotone := by
  intro A B B' hB hq
  obtain ⟨k, h₁, h₂⟩ := exists_ncard_eq_add_of_subset A hB
  rw [toDet_apply, h₁] at hq
  rw [toDet_apply, h₂]
  exact h.shift k hq

theorem ScopeAntitone.toDet [Finite α] {q : NumberTree} (h : q.ScopeAntitone) :
    (q.toDet : Det α).ScopeAntitone :=
  fun A _ _ hB hq ↦ Classical.byContradiction fun hn ↦ h.compl.toDet A hB hn hq

end OfDet

section Corners

variable {α : Type*} [Finite α]

theorem toDet_some_iff {A B : Set α} : NumberTree.some.toDet A B ↔ (A ∩ B).Nonempty := by
  rw [toDet_apply, NumberTree.some, ne_eq, Set.ncard_eq_zero, ← ne_eq,
    ← Set.nonempty_iff_ne_empty]

theorem toDet_no_iff {A B : Set α} : NumberTree.no.toDet A B ↔ ¬ (A ∩ B).Nonempty := by
  rw [← toDet_some_iff, ← compl_no, toDet_compl]; exact not_not.symm

theorem toDet_all_iff {A B : Set α} : NumberTree.all.toDet A B ↔ A ⊆ B := by
  rw [toDet_apply, NumberTree.all, Set.ncard_eq_zero, Set.sdiff_eq_empty]

end Corners

end NumberTree

end Quantifier
