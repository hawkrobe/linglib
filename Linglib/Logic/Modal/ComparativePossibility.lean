module

public import Linglib.Core.Order.Antisymmetrization
public import Linglib.Core.Order.Filter.AtBotOn
public import Mathlib.Basic.Rel
public import Mathlib.Combinatorics.Colex
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.RelClasses

/-!
# Comparative possibility

This file defines comparative possibility, the lifting of a relation on worlds to a relation on
propositions. In Lewis's sense `A` is at least as possible as `B` when every `B`-world is
dominated by some `A`-world. Kratzer's revised notion compares only the worlds in exactly one of
the two propositions: `A` is at least as good a possibility as `B` unless some world of `B \ A`
strictly dominates every world of `A \ B`. Over a total relation the revised notion is Lewis's
notion applied to the two difference sets, and the strict part of Lewis's notion asks for a
single `A`-world strictly dominating every `B`-world.

Over a linear order the revised notion compares two finite propositions by the best world on which
they differ, which is the colexicographic order of the two sets, so on a finite linear order it
orders the propositions linearly. Once two worlds are unranked and a third is not above them it is
no longer transitive, and then no assignment of values in a preorder represents it.

## Main definitions

* `ComparativePossibility.Lewis`: Lewis's comparative possibility.
* `ComparativePossibility.Kratzer`: Kratzer's revised comparative possibility.

## Main statements

* `ComparativePossibility.asymmRel_lewis_iff`: the strict part over a total relation.
* `ComparativePossibility.kratzer_iff_lewis_sdiff`: the revised notion over a total relation.
* `ComparativePossibility.kratzer_sdiff_sdiff_iff`: the revised notion sees only the differences.
* `ComparativePossibility.kratzer_ge_coe_iff`: over a linear order the revised notion on finite
  sets is the colexicographic order.
* `ComparativePossibility.not_isTrans_kratzer`: the revised notion is not transitive once two
  worlds are unranked and a third is not above them.
* `ComparativePossibility.mem_atBotOn_iff_asymmRel_lewis`: over a total ranking, truth toward the
  bottom of a domain is comparative possibility.

## References

* [lewis-1973b]
* [kratzer-1991]
* [kratzer-2012]
-/

@[expose] public section

namespace ComparativePossibility

variable {α : Type*}

/-- `Lewis r A B` says that `A` is at least as possible as `B`: every world of `B` is
`r`-dominated by some world of `A`, that is `B` lies in the image of `A` under `r`. Over the
accessible worlds ranked by an ordering source it is Definition 9 of [kratzer-1991]. -/
def Lewis (r : α → α → Prop) (A B : Set α) : Prop :=
  B ⊆ SetRel.image {p : α × α | r p.1 p.2} A

/-- `Kratzer r A B` says that `A` is at least as good a possibility as `B` in Kratzer's revised
sense: no world of `B \ A` strictly dominates every world of `A \ B` ([kratzer-2012], p. 41). -/
def Kratzer (r : α → α → Prop) (A B : Set α) : Prop :=
  ¬ ∃ b ∈ B \ A, ∀ a ∈ A \ B, AsymmRel r b a

variable {r : α → α → Prop} {A A' B B' C : Set α} {b : α}

/-! ### Lewis's comparative possibility -/

theorem lewis_iff : Lewis r A B ↔ ∀ b ∈ B, ∃ a ∈ A, r a b := Iff.rfl

theorem not_lewis_iff : ¬ Lewis r A B ↔ ∃ b ∈ B, ∀ a ∈ A, ¬ r a b := by
  simp [lewis_iff]

theorem lewis_empty (A : Set α) : Lewis r A ∅ := Set.empty_subset _

theorem lewis_empty_left_iff : Lewis r ∅ B ↔ B = ∅ := by
  rw [Lewis, SetRel.image_empty_right, Set.subset_empty_iff]

theorem lewis_singleton_iff : Lewis r A {b} ↔ ∃ a ∈ A, r a b :=
  Set.singleton_subset_iff

theorem lewis_of_subset [Std.Refl r] (h : B ⊆ A) : Lewis r A B :=
  fun b hb ↦ ⟨b, h hb, refl_of r b⟩

instance [Std.Refl r] : Std.Refl (Lewis r) := ⟨fun _ ↦ lewis_of_subset subset_rfl⟩

theorem Lewis.mono_left (h : Lewis r A B) (hA : A ⊆ A') : Lewis r A' B :=
  h.trans (SetRel.image_mono hA)

theorem Lewis.anti_right (h : Lewis r A B) (hB : B' ⊆ B) : Lewis r A B' :=
  hB.trans h

theorem Lewis.union (hB : Lewis r A B) (hC : Lewis r A C) : Lewis r A (B ∪ C) :=
  Set.union_subset hB hC

theorem Lewis.trans [IsTrans α r] (hAB : Lewis r A B) (hBC : Lewis r B C) : Lewis r A C :=
  fun _ hc ↦
    let ⟨_, hb, hbc⟩ := hBC hc
    let ⟨a, ha, hab⟩ := hAB hb
    ⟨a, ha, _root_.trans hab hbc⟩

instance [IsTrans α r] : IsTrans (Set α) (Lewis r) := ⟨fun _ _ _ ↦ Lewis.trans⟩

/-- Over a total relation any two propositions compare. -/
instance [Std.Total r] : Std.Total (Lewis r) where
  total _ _ := or_iff_not_imp_left.2 fun h a ha ↦
    let ⟨b, hb, hab⟩ := not_lewis_iff.1 h
    ⟨b, hb, (total_of r a b).resolve_left (hab a ha)⟩

/-- Over a total relation, `A` is more possible than `B` exactly when some world of `A` strictly
dominates every world of `B`. -/
theorem asymmRel_lewis_iff [Std.Total r] :
    AsymmRel (Lewis r) A B ↔ ∃ a ∈ A, ∀ b ∈ B, AsymmRel r a b := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨a, ha, h⟩ ↦ ⟨fun b hb ↦ ⟨a, ha, (h b hb).1⟩, fun h' ↦ ?_⟩⟩
  · obtain ⟨a, ha, hab⟩ := not_lewis_iff.1 h
    exact ⟨a, ha, fun b hb ↦ ⟨(total_of r a b).resolve_right (hab b hb), hab b hb⟩⟩
  · obtain ⟨b, hb, hba⟩ := h' ha
    exact (h b hb).2 hba

/-! ### Kratzer's revised comparative possibility -/

theorem kratzer_iff : Kratzer r A B ↔ ∀ b ∈ B \ A, ∃ a ∈ A \ B, ¬ AsymmRel r b a := by
  simp [Kratzer, and_assoc]

/-- The revised notion sees only the worlds in exactly one of the two propositions. -/
theorem kratzer_sdiff_sdiff_iff : Kratzer r (A \ B) (B \ A) ↔ Kratzer r A B := by
  rw [Kratzer, Kratzer, sdiff_eq_left.2 disjoint_sdiff_sdiff, sdiff_eq_left.2 disjoint_sdiff_sdiff]

theorem kratzer_of_subset (h : B ⊆ A) : Kratzer r A B := fun ⟨_, hb, _⟩ ↦ hb.2 (h hb.1)

instance : Std.Refl (Kratzer r) := ⟨fun _ ↦ kratzer_of_subset subset_rfl⟩

theorem not_kratzer_of_ssubset (h : A ⊂ B) : ¬ Kratzer r A B := fun hk ↦
  let ⟨b, hb, hbA⟩ := Set.exists_of_ssubset h
  hk ⟨b, ⟨hb, hbA⟩, fun _ ha ↦ (ha.2 (h.subset ha.1)).elim⟩

theorem kratzer_univ_iff : Kratzer r A Set.univ ↔ A = Set.univ :=
  ⟨fun h ↦ by_contra fun hne ↦ not_kratzer_of_ssubset (Set.ssubset_univ_iff.2 hne) h,
    fun h ↦ h ▸ kratzer_of_subset subset_rfl⟩

theorem Lewis.kratzer (h : Lewis r (A \ B) (B \ A)) : Kratzer r A B :=
  fun ⟨_, hb, hall⟩ ↦ let ⟨a, ha, hab⟩ := h hb; (hall a ha).2 hab

/-- Over a total relation, `A` is at least as good a possibility as `B` exactly when `A \ B` is
at least as possible as `B \ A` in Lewis's sense. -/
theorem kratzer_iff_lewis_sdiff [Std.Total r] : Kratzer r A B ↔ Lewis r (A \ B) (B \ A) := by
  refine ⟨fun h ↦ ?_, Lewis.kratzer⟩
  rw [Kratzer, ← asymmRel_lewis_iff, AsymmRel, not_and_not_right] at h
  exact (total_of (Lewis r) (A \ B) (B \ A)).elim id h

instance [Std.Total r] : Std.Total (Kratzer r) where
  total A B := by
    simp_rw [kratzer_iff_lewis_sdiff]
    exact total_of (Lewis r) _ _

/-- When `A` is disjoint from both alternatives the revised notion is closed under their union,
the disjunction problem it shares with Lewis's notion. -/
theorem kratzer_union_of_disjoint (hB : Disjoint A B) (hC : Disjoint A C) (hAB : Kratzer r A B)
    (hAC : Kratzer r A C) : Kratzer r A (B ∪ C) := by
  rintro ⟨b, ⟨hb | hb, hbA⟩, hall⟩
  · exact hAB ⟨b, ⟨hb, hbA⟩, fun a ha ↦
      hall a ⟨ha.1, fun h ↦ h.elim (Set.disjoint_left.mp hB ha.1) (Set.disjoint_left.mp hC ha.1)⟩⟩
  · exact hAC ⟨b, ⟨hb, hbA⟩, fun a ha ↦
      hall a ⟨ha.1, fun h ↦ h.elim (Set.disjoint_left.mp hB ha.1) (Set.disjoint_left.mp hC ha.1)⟩⟩

/-! ### The revised notion as an order on propositions -/

/-- The revised notion is not transitive once two worlds `a` and `b` are unranked and a third
world `c` is not above `a`: then `{b}` is at least as good a possibility as `{a}`, and `{a}` as
`{b, c}`, but `{b}` is not as good a possibility as `{b, c}`. -/
theorem not_isTrans_kratzer {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : ¬ AsymmRel r a b) (hba : ¬ AsymmRel r b a) (hca : ¬ AsymmRel r c a) :
    ¬ IsTrans (Set α) (Kratzer r) := fun _ ↦ by
  have ha : a ∉ ({b, c} : Set α) := by simp [hab, hac]
  have h₁ : Kratzer r {b} {a} := fun ⟨x, ⟨hxa, _⟩, hall⟩ ↦ hab' (hxa ▸ hall b ⟨rfl, Ne.symm hab⟩)
  have h₂ : Kratzer r {a} {b, c} := fun ⟨x, ⟨hx, _⟩, hall⟩ ↦
    hx.elim (fun hxb ↦ hba (hxb ▸ hall a ⟨rfl, ha⟩)) (fun hxc ↦ hca (hxc ▸ hall a ⟨rfl, ha⟩))
  refine not_kratzer_of_ssubset (Set.ssubset_iff_subset_ne.2 ⟨by simp, fun h ↦ hbc ?_⟩)
    (_root_.trans h₁ h₂)
  simpa [eq_comm] using h.ge (Set.mem_insert_of_mem b rfl)

/-- No assignment of values in a preorder represents the revised notion once two worlds are
unranked and a third is not above the first. -/
theorem not_forall_kratzer_iff_le {β : Type*} [Preorder β] {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hab' : ¬ AsymmRel r a b) (hba : ¬ AsymmRel r b a)
    (hca : ¬ AsymmRel r c a) (f : Set α → β) : ¬ ∀ A B, Kratzer r A B ↔ f B ≤ f A := fun h ↦
  not_isTrans_kratzer hab hac hbc hab' hba hca
    ⟨fun _ _ _ hAB hBC ↦ (h _ _).2 (((h _ _).1 hBC).trans ((h _ _).1 hAB))⟩

section Colex

open Finset

variable {s t : Finset α}

/-- Over a partial order, Lewis's notion applied to the differences of two finite sets is their
colexicographic order. -/
theorem lewis_ge_sdiff_coe_iff [PartialOrder α] :
    Lewis (· ≥ ·) ((s : Set α) \ t) (t \ s) ↔ toColex t ≤ toColex s := by
  simp [Colex.toColex_le_toColex, lewis_iff, and_assoc]

/-- Over a linear order, the revised notion on finite sets is their colexicographic order: `s` is
at least as good a possibility as `t` when the greatest world in exactly one of them is in `s`. -/
theorem kratzer_ge_coe_iff [LinearOrder α] :
    Kratzer (· ≥ ·) (s : Set α) t ↔ toColex t ≤ toColex s := by
  rw [kratzer_iff_lewis_sdiff, lewis_ge_sdiff_coe_iff]

variable [LinearOrder α] [Finite α]

instance : IsTrans (Set α) (Kratzer (α := α) (· ≥ ·)) where
  trans A B C hAB hBC := by
    lift A to Finset α using A.toFinite
    lift B to Finset α using B.toFinite
    lift C to Finset α using C.toFinite
    rw [kratzer_ge_coe_iff] at *
    exact hBC.trans hAB

instance : Std.Antisymm (Kratzer (α := α) (· ≥ ·)) where
  antisymm A B hAB hBA := by
    lift A to Finset α using A.toFinite
    lift B to Finset α using B.toFinite
    rw [kratzer_ge_coe_iff] at *
    exact congrArg _ (toColex_inj.1 (hBA.antisymm hAB))

end Colex

/-! ### Comparative possibility and the bottom of a ranking -/

section Ranking

variable {W β : Type*} [Preorder β] [Std.Total (α := β) (· ≤ ·)] {f : W → β} {s t : Set W}

/-- Over a total ranking, `t` holds at every point of `s` ranked at or below some point of `s`
exactly when the `t`-points of `s` are more possible than its other points. -/
theorem exists_forall_le_iff_asymmRel_lewis :
    (∃ v ∈ s, ∀ w ∈ s, f w ≤ f v → w ∈ t) ↔
      AsymmRel (Lewis fun a b ↦ f a ≤ f b) (s ∩ t) (s \ t) := by
  have : Std.Total fun a b : W ↦ f a ≤ f b := ⟨fun a b ↦ total_of (· ≤ ·) (f a) (f b)⟩
  rw [asymmRel_lewis_iff]
  refine ⟨fun ⟨v, hv, hvt⟩ ↦ ⟨v, ⟨hv, hvt v hv le_rfl⟩, fun b hb ↦ ?_⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨a, ha.1, fun w hw hwa ↦ by_contra fun hwt ↦ (h w ⟨hw, hwt⟩).2 hwa⟩⟩
  have hbv : ¬ f b ≤ f v := fun hbv ↦ hb.2 (hvt b hb.1 hbv)
  exact ⟨(total_of (· ≤ ·) (f v) (f b)).resolve_right hbv, hbv⟩

/-- Over a total ranking, `t` holds toward the bottom of `s` exactly when `s` is empty or the
`t`-points of `s` are more possible than its other points. -/
theorem mem_atBotOn_iff_asymmRel_lewis :
    t ∈ Filter.atBotOn f s ↔ s = ∅ ∨ AsymmRel (Lewis fun a b ↦ f a ≤ f b) (s ∩ t) (s \ t) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact iff_of_true (fun _ hu ↦ hu.elim) (.inl rfl)
  · rw [Filter.mem_atBotOn_iff_exists hs, exists_forall_le_iff_asymmRel_lewis,
      or_iff_right hs.ne_empty]

end Ranking

end ComparativePossibility
