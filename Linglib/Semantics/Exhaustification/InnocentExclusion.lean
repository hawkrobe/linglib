module

public import Linglib.Core.Order.Coloops
public import Linglib.Core.Order.Minimal
public import Linglib.Semantics.Exhaustification.MinimalWorlds
public import Linglib.Semantics.Exhaustification.Basic
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.SupClosed

/-!
# Innocent exclusion

A set of alternatives is a consistent exclusion when denying all of them is consistent with the
prejacent. An alternative is innocently excludable when it belongs to every maximal consistent
exclusion, and `exhIE ALT φ` is the prejacent with the innocently excludable alternatives denied.
The maximal consistent exclusions are the sets of alternatives false at a minimal world of the
prejacent, so the three exhaustifications are nested, `exh ALT φ ⊆ exhᵐʷ ALT φ ⊆ exhᴵᴱ ALT φ`, and
they coincide when the first is consistent.

## Main definitions

* `Exhaustification.IE`: the innocently excludable alternatives, those in every maximal
  consistent exclusion.
* `Exhaustification.exhIE`: the prejacent with every innocently excludable alternative denied.
* `Exhaustification.excludesIE`: the exclusion alone, over a set of relevant alternatives.

## Main results

* `Exhaustification.maximal_sdiff_sep_iff`: the alternatives false at a prejacent
  world are a maximal consistent exclusion iff the world is minimal.
* `Exhaustification.mem_IE_iff_exhMW_subset_compl`: an alternative is innocently
  excludable iff it fails at every minimal world.
* `Exhaustification.exhMW_subset_exhIE`: innocent exclusion keeps the minimal worlds.
* `Exhaustification.exhIE_eq_exh_of_nonempty`: innocent exclusion is exhaustification when that is
  consistent.
* `Exhaustification.exhIE_eq_exhMW_iff`: innocent exclusion keeps exactly the minimal worlds iff
  every other world of the prejacent verifies an alternative false at all of them.
* `Exhaustification.mem_exhIE_iff_subset_sUnion`: innocent exclusion keeps the prejacent worlds
  verifying only alternatives that some minimal verified set contains.

## References

* [fox-2007]
* [spector-2016]
-/

@[expose] public section

namespace Exhaustification

open Set

variable {World : Type*} (ALT : Set (Set World)) (φ : Set World)

/-! ### Consistent exclusions -/

/-- A set of alternatives is a consistent exclusion when denying all of them is consistent with
the prejacent. -/
def IsConsistentExclusion (X : Set (Set World)) : Prop :=
  X ⊆ ALT ∧ (φ \ ⋃₀ X).Nonempty

/-- The innocently excludable alternatives are those in every maximal consistent exclusion. -/
def IE : Set (Set World) :=
  coloops (fun X ↦ (φ \ ⋃₀ X).Nonempty) ALT

/-- The innocent-exclusion exhaustifier asserts the prejacent and denies every innocently
excludable alternative. -/
def exhIE : Set World :=
  {u ∈ φ | ∀ a, a ∈ IE ALT φ → u ∉ a}

@[inherit_doc] scoped notation "exhᴵᴱ" => exhIE

theorem mem_exhIE_iff {u : World} :
    u ∈ exhᴵᴱ ALT φ ↔ u ∈ φ ∧ ∀ a, a ∈ IE ALT φ → u ∉ a :=
  Iff.rfl

theorem exhIE_subset : exhᴵᴱ ALT φ ⊆ φ := fun _ h ↦ h.1

/-- The worlds where every innocently excludable alternative in the relevance set `Rc` is false,
the innocent counterpart of `excludes`. -/
def excludesIE (Rc : Set (Set World)) : Set World :=
  {w | ∀ a, a ∈ IE ALT φ → a ∈ Rc → w ∉ a}

@[simp, grind =] theorem mem_excludesIE {Rc : Set (Set World)} {w : World} :
    w ∈ excludesIE ALT φ Rc ↔ ∀ a, a ∈ IE ALT φ → a ∈ Rc → w ∉ a :=
  Iff.rfl

/-- Innocent exclusion asserts the prejacent and its exclusion over every alternative. -/
theorem exhIE_eq_inter_excludesIE : exhᴵᴱ ALT φ = φ ∩ excludesIE ALT φ univ :=
  Set.ext fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    (imp_iff_right (mem_univ _)).symm

variable {ALT φ}

theorem IsConsistentExclusion.mono {X Y : Set (Set World)} (hY : IsConsistentExclusion ALT φ Y)
    (hXY : X ⊆ Y) : IsConsistentExclusion ALT φ X :=
  ⟨hXY.trans hY.1, hY.2.mono (sdiff_subset_sdiff_right (sUnion_mono hXY))⟩

theorem mem_IE_of_forall_maximal {a : Set World} (ha : a ∈ ALT)
    (h : ∀ X, Maximal (IsConsistentExclusion ALT φ) X → (φ \ ⋃₀ insert a X).Nonempty) :
    a ∈ IE ALT φ :=
  ⟨ha, fun X hX ↦ hX.mem_of_prop_insert ⟨insert_subset ha hX.1.1, h X hX⟩⟩

theorem Maximal.notMem_IE {X : Set (Set World)} {a : Set World}
    (hX : Maximal (IsConsistentExclusion ALT φ) X) (ha : a ∉ X) :
    ¬ a ∈ IE ALT φ :=
  fun h ↦ ha (h.2 X hX)

theorem mem_IE_of_forall_subset_or_notMem {a : Set World} {w : World}
    (ha : a ∈ ALT) (hw : w ∈ φ) (hwa : w ∉ a) (h : ∀ b ∈ ALT, φ ⊆ b ∨ w ∉ b) :
    a ∈ IE ALT φ := by
  refine mem_IE_of_forall_maximal ha fun X hX ↦ ⟨w, hw, ?_⟩
  rintro ⟨b, hb, hwb⟩
  obtain rfl | hbX := hb
  · exact hwa hwb
  · obtain ⟨v, hv, hvX⟩ := hX.1.2
    exact (h b (hX.1.1 hbX)).elim (fun hφb ↦ hvX ⟨b, hbX, hφb hv⟩) (· hwb)

theorem mem_IE_of_full_exclusion_consistent {a : Set World} (ha : a ∈ ALT)
    (h : ∃ w ∈ φ, ∀ b ∈ ALT, w ∉ b) : a ∈ IE ALT φ :=
  let ⟨_, hw, hall⟩ := h
  mem_IE_of_forall_subset_or_notMem ha hw (hall a ha) fun b hb ↦ Or.inr (hall b hb)

theorem exhIE_subset_compl_of_mem_IE {a : Set World}
    (h : a ∈ IE ALT φ) : exhᴵᴱ ALT φ ⊆ aᶜ :=
  fun _ hu ↦ hu.2 a h

theorem exhIE_subset_compl_exhIE_of_mem_IE {a : Set World}
    (h : a ∈ IE ALT φ) : exhᴵᴱ ALT φ ⊆ (exhᴵᴱ ALT a)ᶜ :=
  (exhIE_subset_compl_of_mem_IE h).trans (compl_subset_compl.2 (exhIE_subset ALT a))

/-! ### Maximal consistent exclusions and minimal worlds -/

theorem mem_sdiff_sep {u : World} {b : Set World} :
    b ∈ ALT \ {a ∈ ALT | u ∈ a} ↔ b ∈ ALT ∧ u ∉ b := by
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and]
  exact and_congr_right fun hb ↦ ⟨fun h ↦ h hb, fun h _ ↦ h⟩

theorem isConsistentExclusion_sdiff_sep {u : World} (hu : u ∈ φ) :
    IsConsistentExclusion ALT φ (ALT \ {a ∈ ALT | u ∈ a}) :=
  ⟨Set.sdiff_subset, u, hu, fun ⟨_, hb, hub⟩ ↦ (mem_sdiff_sep.1 hb).2 hub⟩

theorem IsConsistentExclusion.subset_sdiff_sep {X : Set (Set World)}
    (hX : IsConsistentExclusion ALT φ X) {u : World} (hu : u ∉ ⋃₀ X) :
    X ⊆ ALT \ {a ∈ ALT | u ∈ a} :=
  fun b hb ↦ mem_sdiff_sep.2 ⟨hX.1 hb, fun hub ↦ hu ⟨b, hb, hub⟩⟩

private theorem sdiff_altLE_iff {u v : World} :
    ALT \ {a ∈ ALT | u ∈ a} ⊆ ALT \ {a ∈ ALT | v ∈ a} ↔
      (v ≤ₐ[ALT] u) := by
  simp only [Set.subset_def, mem_sdiff_sep, Set.mem_ofPred_eq]
  exact ⟨fun h b ⟨hb, hvb⟩ ↦ ⟨hb, not_not.1 fun hub ↦ (h b ⟨hb, hub⟩).2 hvb⟩,
    fun h b ⟨hb, hub⟩ ↦ ⟨hb, fun hvb ↦ hub (h b ⟨hb, hvb⟩).2⟩⟩

/-- The alternatives false at a prejacent world form a maximal consistent exclusion iff the world
is minimal. -/
theorem maximal_sdiff_sep_iff {u : World} (hu : u ∈ φ) :
    Maximal (IsConsistentExclusion ALT φ) (ALT \ {a ∈ ALT | u ∈ a}) ↔
      u ∈ exhᵐʷ ALT φ := by
  refine ⟨fun hmax ↦ ⟨hu, fun v hv hvu ↦ sdiff_altLE_iff.1
    (hmax.2 (isConsistentExclusion_sdiff_sep hv)
      (sdiff_altLE_iff.2 hvu))⟩,
    fun hmin ↦ ⟨isConsistentExclusion_sdiff_sep hu, fun Y hY hXY ↦ ?_⟩⟩
  obtain ⟨v, hv, hvY⟩ := hY.2
  have hYv := hY.subset_sdiff_sep hvY
  exact hYv.trans (sdiff_altLE_iff.2
    (hmin.2 hv (sdiff_altLE_iff.1 (hXY.trans hYv))))

/-- Every maximal consistent exclusion is the set of alternatives false at a minimal world. -/
theorem Maximal.exists_eq_sdiff_sep {X : Set (Set World)}
    (hX : Maximal (IsConsistentExclusion ALT φ) X) :
    ∃ u, u ∈ exhᵐʷ ALT φ ∧ X = ALT \ {a ∈ ALT | u ∈ a} := by
  obtain ⟨u, hu, huX⟩ := hX.1.2
  have hXu := hX.1.subset_sdiff_sep huX
  have heq := hXu.antisymm (hX.2 (isConsistentExclusion_sdiff_sep hu) hXu)
  exact ⟨u, (maximal_sdiff_sep_iff hu).1 (heq ▸ hX), heq⟩

variable (ALT φ)

/-- An alternative is innocently excludable iff it fails at every minimal world. -/
theorem mem_IE_iff_exhMW_subset_compl (a : Set World) (ha : a ∈ ALT) :
    a ∈ IE ALT φ ↔ exhᵐʷ ALT φ ⊆ aᶜ := by
  refine ⟨fun h u hu ↦
      (mem_sdiff_sep.1 (h.2 _ ((maximal_sdiff_sep_iff hu.1).2 hu))).2,
    fun h ↦ ⟨ha, fun X hX ↦ ?_⟩⟩
  obtain ⟨u, hu, rfl⟩ := Maximal.exists_eq_sdiff_sep hX
  exact mem_sdiff_sep.2 ⟨ha, h hu⟩

theorem exists_maximal_isConsistentExclusion (hfin : ALT.Finite) (hsat : φ.Nonempty) :
    ∃ X, Maximal (IsConsistentExclusion ALT φ) X :=
  let ⟨_, hu⟩ := exhMW_nonempty hfin hsat
  ⟨_, (maximal_sdiff_sep_iff hu.1).2 hu⟩

theorem notMem_IE_of_phi_subset {ALT : Set (Set World)} {φ : Set World}
    (hfin : ALT.Finite) (hsat : φ.Nonempty) {a : Set World} (h : φ ⊆ a) :
    ¬ a ∈ IE ALT φ := fun ha ↦
  let ⟨X, hX⟩ := exists_maximal_isConsistentExclusion ALT φ hfin hsat
  let ⟨_, hu, huX⟩ := hX.1.2
  huX ⟨a, ha.2 X hX, h hu⟩

theorem mem_exhIE_of_forall_subset_or_notMem (hfin : ALT.Finite) {u : World} (hu : u ∈ φ)
    (h : ∀ a ∈ ALT, φ ⊆ a ∨ u ∉ a) : u ∈ exhᴵᴱ ALT φ :=
  ⟨hu, fun a ha ↦ (h a ha.1).resolve_left fun hs ↦
    notMem_IE_of_phi_subset hfin ⟨u, hu⟩ hs ha⟩

theorem exhIE_eq_of_iff {P : Set World → Prop}
    (h : ∀ q ∈ ALT, q ∈ IE ALT φ ↔ P q) :
    exhᴵᴱ ALT φ = {w | w ∈ φ ∧ ∀ q ∈ ALT, P q → w ∉ q} := by
  ext w
  exact and_congr_right fun _ ↦ ⟨fun h' q hq hP ↦ h' q ((h q hq).2 hP),
    fun h' q hq ↦ h' q hq.1 ((h q hq.1).1 hq)⟩

/-- Innocent exclusion is exhaustification over the innocently excludable alternatives. -/
theorem exhIE_eq_exh (hfin : ALT.Finite) :
    exhᴵᴱ ALT φ = exh (IE ALT φ) φ := by
  ext u
  rw [mem_exhIE_iff, mem_exh]
  refine and_congr_right fun hu ↦ ⟨fun h a ha hua ↦ absurd hua (h a ha), fun h a ha hua ↦ ?_⟩
  exact notMem_IE_of_phi_subset hfin ⟨u, hu⟩ (h a ha hua) ha

theorem exhIE_preimage_image {β : Type*} {f : World → β} (hφ : f ⁻¹' (f '' φ) = φ)
    (hALT : ∀ a ∈ ALT, f ⁻¹' (f '' a) = a) : f ⁻¹' (f '' exhᴵᴱ ALT φ) = exhᴵᴱ ALT φ := by
  refine (subset_preimage_image f _).antisymm' ?_
  rintro u ⟨v, hv, hvu⟩
  refine ⟨by rw [← hφ]; exact ⟨v, hv.1, hvu⟩, fun a ha hua ↦ hv.2 a ha ?_⟩
  rw [← hALT a ha.1]
  exact ⟨u, hua, hvu.symm⟩

theorem exhIE_eq_self_iff : exhᴵᴱ ALT φ = φ ↔ ∀ a, a ∈ IE ALT φ → Disjoint φ a :=
  ⟨fun h a ha ↦ disjoint_left.2 fun _ hw ↦ (h.ge hw).2 a ha,
    fun h ↦ (exhIE_subset ALT φ).antisymm fun _ hw ↦ ⟨hw, fun a ha ↦ disjoint_left.1 (h a ha) hw⟩⟩

theorem exhIE_empty : exhᴵᴱ ∅ φ = φ :=
  (exhIE_eq_self_iff ∅ φ).2 fun _ h ↦ h.1.elim

/-- Exhaustification is antitone in the innocently excludable alternatives, more of them giving a
stronger result. -/
theorem exhIE_subset_exhIE {ALT' : Set (Set World)}
    (h : ∀ q, q ∈ IE ALT' φ → q ∈ IE ALT φ) :
    exhᴵᴱ ALT φ ⊆ exhᴵᴱ ALT' φ :=
  fun _ hu ↦ ⟨hu.1, fun q hq ↦ hu.2 q (h q hq)⟩

/-! ### Innocent exclusion and minimal worlds -/

theorem exhMW_subset_exhIE : exhᵐʷ ALT φ ⊆ exhᴵᴱ ALT φ := fun _ hu ↦
  ⟨hu.1, fun a ha ↦ (mem_IE_iff_exhMW_subset_compl ALT φ a ha.1).1 ha hu⟩

theorem exhIE_univ : exhᴵᴱ univ φ = φ :=
  (exhIE_subset _ _).antisymm (exhMW_univ.ge.trans (exhMW_subset_exhIE _ _))

theorem exh_subset_exhIE : exh ALT φ ⊆ exhᴵᴱ ALT φ :=
  (exh_subset_exhMW ALT φ).trans (exhMW_subset_exhIE ALT φ)

variable {ALT φ} in
/-- An alternative is innocently excludable just in case innocent exclusion denies it. -/
theorem mem_IE_iff_exhIE_subset_compl {a : Set World} (ha : a ∈ ALT) :
    a ∈ IE ALT φ ↔ exhᴵᴱ ALT φ ⊆ aᶜ :=
  ⟨exhIE_subset_compl_of_mem_IE, fun h ↦ (mem_IE_iff_exhMW_subset_compl ALT φ a ha).2
    ((exhMW_subset_exhIE ALT φ).trans h)⟩

/-- With a unique maximal consistent exclusion, innocent exclusion denies exactly its members. -/
theorem exhIE_eq_sdiff_of_maximal_unique {X₀ : Set (Set World)}
    (h₀ : Maximal (IsConsistentExclusion ALT φ) X₀)
    (huniq : ∀ X, Maximal (IsConsistentExclusion ALT φ) X → X = X₀) :
    exhᴵᴱ ALT φ = φ \ ⋃₀ X₀ := by
  ext u
  simp only [mem_exhIE_iff, Set.mem_sdiff, Set.mem_sUnion, not_exists, not_and]
  exact and_congr_right fun _ ↦ ⟨fun h a ha ↦ h a ⟨h₀.prop.1 ha, fun X hX ↦ huniq X hX ▸ ha⟩,
    fun h a ha ↦ h a (ha.2 X₀ h₀)⟩

variable {ALT φ} in
/-- When the prejacent is consistent with the denial of every alternative it does not entail, an
alternative is innocently excludable iff the prejacent does not entail it. -/
theorem mem_IE_iff_not_subset (h : (exh ALT φ).Nonempty) {a : Set World}
    (ha : a ∈ ALT) : a ∈ IE ALT φ ↔ ¬ φ ⊆ a := by
  obtain ⟨w, hw, hex⟩ := h
  refine ⟨fun hIE hs ↦ ?_, fun hs ↦ mem_IE_of_forall_subset_or_notMem ha hw
    (fun hwa ↦ hs (hex a ha hwa)) fun b hb ↦ (em (w ∈ b)).imp (hex b hb) id⟩
  have hM : Maximal (IsConsistentExclusion ALT φ) {b ∈ ALT | w ∉ b} :=
    maximal_subset_iff'.2 ⟨⟨fun _ hb ↦ hb.1, w, hw, fun ⟨_, hb, hwb⟩ ↦ hb.2 hwb⟩,
      fun Y hY _ b hb ↦ ⟨hY.1 hb, fun hwb ↦
        let ⟨_, hv, hvY⟩ := hY.2; hvY ⟨b, hb, hex b (hY.1 hb) hwb hv⟩⟩⟩
  exact (hIE.2 _ hM).2 (hs hw)

variable {ALT φ} in
/-- When the prejacent is consistent with the denial of every alternative it does not entail,
innocent exclusion over the relevant alternatives is exclusion over them. -/
theorem excludesIE_eq_excludes (h : (exh ALT φ).Nonempty) (Rc : Set (Set World)) :
    excludesIE ALT φ Rc = excludes (ALT ∩ Rc) φ := by
  ext u
  simp only [mem_excludesIE, mem_excludes, mem_inter_iff, and_imp]
  exact ⟨fun hu q hq hR huq ↦ not_not.1 fun hs ↦
      hu q ((mem_IE_iff_not_subset h hq).2 hs) hR huq,
    fun hu a ha hR hua ↦ (mem_IE_iff_not_subset h ha.1).1 ha (hu a ha.1 hR hua)⟩

variable {ALT φ} in
theorem mem_IE_iff_notMem_of_mem_exh {x : World} (hx : x ∈ exh ALT φ) {a : Set World}
    (ha : a ∈ ALT) : a ∈ IE ALT φ ↔ x ∉ a := by
  rw [mem_IE_iff_not_subset ⟨x, hx⟩ ha, subset_iff_mem_of_mem_exh hx ha]

variable {ALT φ} in
/-- Where the prejacent has a least world `x`, innocent exclusion over the relevant alternatives
holds at the worlds whose true relevant alternatives all hold at `x`. -/
theorem mem_excludesIE_iff_of_mem_exh {x u : World} (hx : x ∈ exh ALT φ)
    (Rc : Set (Set World)) :
    u ∈ excludesIE ALT φ Rc ↔ ∀ a ∈ ALT, a ∈ Rc → u ∈ a → x ∈ a := by
  rw [excludesIE_eq_excludes ⟨x, hx⟩]
  exact ⟨fun h a ha hR hua ↦ h a ⟨ha, hR⟩ hua hx.1, fun h a ha hua ↦ hx.2 a ha.1 (h a ha.1 ha.2 hua)⟩

/-- When the prejacent is consistent with the denial of every alternative it does not entail,
innocent exclusion denies them all ([fox-2007]). -/
theorem exhIE_eq_exh_of_nonempty (h : (exh ALT φ).Nonempty) : exhᴵᴱ ALT φ = exh ALT φ := by
  rw [exhIE_eq_inter_excludesIE, excludesIE_eq_excludes h, inter_univ]
  rfl

theorem exhIE_eq_self_of_forall (h : ∀ a ∈ ALT, (φ ∩ a).Nonempty → φ ⊆ a) : exhᴵᴱ ALT φ = φ :=
  (exhIE_subset ALT φ).antisymm ((exh_eq_self_iff.2 h).ge.trans (exh_subset_exhIE ALT φ))

theorem exhIE_singleton_self : exhᴵᴱ {φ} φ = φ :=
  exhIE_eq_self_of_forall _ _ fun _ ha _ ↦ (mem_singleton_iff.1 ha).ge

theorem exhIE_pair_sdiff {d : Set World} (hne : (φ \ d).Nonempty) : exhᴵᴱ {φ, d} φ = φ \ d := by
  have hexh : exh {φ, d} φ = φ \ d := by
    rw [exh_insert_of_subset subset_rfl,
      exh_singleton_of_not_subset fun h ↦ let ⟨_, hw, hwd⟩ := hne; hwd (h hw)]
  rw [exhIE_eq_exh_of_nonempty _ _ (hexh ▸ hne), hexh]

theorem notMem_IE_of_subset_union (hfin : ALT.Finite) {p q : Set World}
    (hp : p ∈ ALT) (hq : q ∈ ALT) (hcov : φ ⊆ p ∪ q) (hne : (φ \ q).Nonempty) :
    ¬ p ∈ IE ALT φ := by
  obtain ⟨w, hw, hwq⟩ := hne
  obtain ⟨u, hu, huw⟩ := exists_mem_exhMW_le hfin hw
  rw [mem_IE_iff_exhMW_subset_compl ALT φ p hp]
  exact fun h ↦ h hu ((hcov hu.1).resolve_right fun huq ↦
    hwq (altLE_iff.1 huw q hq huq))

variable {φ} in
/-- Alternatives whose union covers the prejacent leave innocent exclusion vacuous, whether or not
they partition it. -/
theorem exhIE_eq_self_of_subset_union {p q : Set World} (hcov : φ ⊆ p ∪ q)
    (hp : (φ \ p).Nonempty) (hq : (φ \ q).Nonempty) : exhᴵᴱ {φ, p, q} φ = φ := by
  refine exhIE_eq_self_iff _ _ |>.2 fun a ha ↦ ?_
  have hfin : ({φ, p, q} : Set (Set World)).Finite := by simp
  rcases ha.1 with rfl | rfl | rfl
  · exact absurd ha
      (notMem_IE_of_phi_subset hfin (hp.mono sdiff_subset) subset_rfl)
  · exact absurd ha
      (notMem_IE_of_subset_union _ _ hfin (by simp) (by simp) hcov hq)
  · exact absurd ha (notMem_IE_of_subset_union _ _ hfin (by simp) (by simp)
      (union_comm a p ▸ hcov) hp)

variable {ALT φ} in
/-- Innocent exclusion is below no alternative strictly stronger than the prejacent: such an
alternative fails at a prejacent world, hence at a minimal world, and minimal worlds survive. -/
theorem exhIE_notMem_lowerClosure (hfin : ALT.Finite) :
    exhᴵᴱ ALT φ ∉ lowerClosure (ALT ∩ Iio φ) := by
  rw [mem_lowerClosure]
  rintro ⟨q, ⟨hq, hqφ⟩, hsq⟩
  obtain ⟨w, hwφ, hwq⟩ := not_subset.1 hqφ.2
  obtain ⟨u, hu, huw⟩ := exists_mem_exhMW_le hfin hwφ
  exact hwq (altLE_iff.1 huw q hq (hsq (exhMW_subset_exhIE ALT φ hu)))

theorem exhIE_eq_setOf_exhMW_subset_compl :
    exhᴵᴱ ALT φ = {u | u ∈ φ ∧ ∀ a ∈ ALT, exhᵐʷ ALT φ ⊆ aᶜ → u ∉ a} :=
  exhIE_eq_of_iff ALT φ (mem_IE_iff_exhMW_subset_compl ALT φ)

/-- Innocent exclusion keeps exactly the minimal worlds iff every other world of the prejacent
verifies an alternative false at all of them. -/
theorem exhIE_eq_exhMW_iff :
    exhᴵᴱ ALT φ = exhᵐʷ ALT φ ↔
      ∀ u ∈ φ, u ∉ exhᵐʷ ALT φ → ∃ a ∈ ALT, u ∈ a ∧ exhᵐʷ ALT φ ⊆ aᶜ := by
  rw [(exhMW_subset_exhIE ALT φ).ge_iff_eq'.symm, exhIE_eq_setOf_exhMW_subset_compl]
  refine ⟨fun h u hu hmin ↦ ?_, fun h u hu ↦ ?_⟩
  · by_contra hn
    exact hmin (h ⟨hu, fun a ha hMW hua ↦ hn ⟨a, ha, hua, hMW⟩⟩)
  · by_contra hmin
    obtain ⟨a, ha, hua, hMW⟩ := h u hu.1 hmin
    exact hu.2 a ha hMW hua

variable {ALT φ} in
/-- When denying every alternative is consistent with the prejacent, every alternative is
innocently excludable. -/
theorem exhIE_eq_sdiff_sUnion (h : (φ \ ⋃₀ ALT).Nonempty) : exhᴵᴱ ALT φ = φ \ ⋃₀ ALT := by
  obtain ⟨w, hw, hwA⟩ := h
  ext u
  refine ⟨fun ⟨hu, hn⟩ ↦ ⟨hu, fun ⟨a, ha, hua⟩ ↦ hn a
    (mem_IE_of_full_exclusion_consistent ha ⟨w, hw, fun b hb hwb ↦
      hwA ⟨b, hb, hwb⟩⟩) hua⟩, fun ⟨hu, hn⟩ ↦ ⟨hu, fun a ha hua ↦ hn ⟨a, ha.1, hua⟩⟩⟩

variable {φ} in
theorem exhIE_singleton {a : Set World} (h : (φ \ a).Nonempty) : exhᴵᴱ {a} φ = φ \ a := by
  simpa using exhIE_eq_sdiff_sUnion (ALT := {a}) (by simpa using h)

variable {ALT φ} in
/-- Adding an alternative the prejacent entails changes no innocent exclusion, given a minimal
world. -/
theorem exhIE_insert_of_subset {a : Set World} (ha : φ ⊆ a) (hne : (exhᵐʷ ALT φ).Nonempty) :
    exhᴵᴱ (insert a ALT) φ = exhᴵᴱ ALT φ := by
  have hsat {u v : World} (hv : v ∈ φ) :
      (u ≤ₐ[insert a ALT] v) ↔
        (u ≤ₐ[ALT] v) :=
    ⟨fun h c ⟨hc, huc⟩ ↦ ⟨hc, (h ⟨Or.inr hc, huc⟩).2⟩, fun h c ⟨hc, huc⟩ ↦
      ⟨hc, hc.elim (fun hca ↦ hca ▸ ha hv) fun hc ↦ (h ⟨hc, huc⟩).2⟩⟩
  have hMW : exhᵐʷ (insert a ALT) φ = exhᵐʷ ALT φ := by
    ext u
    exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun v hv hvu ↦ (hsat hv).1 (h hv ((hsat hu).2 hvu))⟩,
      fun ⟨hu, h⟩ ↦ ⟨hu, fun v hv hvu ↦ (hsat hv).2 (h hv ((hsat hu).1 hvu))⟩⟩
  obtain ⟨m, hm⟩ := hne
  rw [exhIE_eq_setOf_exhMW_subset_compl, exhIE_eq_setOf_exhMW_subset_compl, hMW]
  ext u
  simp only [Set.mem_ofPred_eq, Set.forall_mem_insert]
  exact and_congr_right fun _ ↦ and_iff_right fun h ↦ absurd (ha (exhMW_subset hm)) (h hm)

section MinimalCover

variable {ALT φ} {M : Set World}

theorem IsMinimalCover.mem_IE_iff (hM : IsMinimalCover ALT φ M) {a : Set World}
    (ha : a ∈ ALT) : a ∈ IE ALT φ ↔ ∀ v ∈ M, v ∉ a := by
  rw [mem_IE_iff_exhMW_subset_compl ALT φ a ha, hM.exhMW_eq]
  constructor
  · exact fun h v hv hva ↦ h ⟨hM.mem v hv, v, hv, rfl⟩ hva
  · rintro h u ⟨_, v, hv, hvu⟩ hua
    exact h v hv (hvu.ge ⟨ha, hua⟩).2

theorem IsMinimalCover.exhIE_eq (hM : IsMinimalCover ALT φ M) :
    exhᴵᴱ ALT φ = {u | u ∈ φ ∧ ∀ a ∈ ALT, (∀ v ∈ M, v ∉ a) → u ∉ a} :=
  exhIE_eq_of_iff ALT φ fun _ ha ↦ hM.mem_IE_iff ha

end MinimalCover

/-! ### Verified alternatives

Each operator reads a world only through the alternatives it verifies, and the prejacent only
through the sets of alternatives its worlds verify. `exh` keeps the worlds verifying the least such
set, `exhMW` those verifying a minimal one, and `exhIE` those verifying only alternatives that some
minimal verified set contains. -/

section Verified

variable {ALT φ} {w : World}

/-- Exhaustification is consistent iff the sets of alternatives the prejacent worlds verify have a
least element. -/
theorem exh_nonempty_iff :
    (exh ALT φ).Nonempty ↔ ∃ P, IsLeast ((fun w ↦ {a ∈ ALT | w ∈ a}) '' φ) P := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨_, (mem_exh_iff_isLeast_image.1 hw).2⟩, ?_⟩
  rintro ⟨P, ⟨w, hw, rfl⟩, hP⟩
  exact ⟨w, mem_exh_iff_isLeast_image.2 ⟨hw, ⟨w, hw, rfl⟩, hP⟩⟩

theorem mem_IE_iff_forall_minimal {a : Set World} (ha : a ∈ ALT) :
    a ∈ IE ALT φ ↔
      ∀ P, Minimal (· ∈ (fun w ↦ {a ∈ ALT | w ∈ a}) '' φ) P → a ∉ P := by
  rw [mem_IE_iff_exhMW_subset_compl _ _ _ ha]
  refine ⟨?_, fun h u hu hua ↦ h _ (mem_exhMW_iff_minimal.1 hu).2 ⟨ha, hua⟩⟩
  rintro h _ ⟨⟨u, hu, rfl⟩, hmin⟩ ⟨-, hua⟩
  exact h (mem_exhMW_iff_minimal.2 ⟨hu, ⟨u, hu, rfl⟩, hmin⟩) hua

/-- Innocent exclusion keeps the prejacent worlds verifying only alternatives that some minimal
verified set contains. -/
theorem mem_exhIE_iff_subset_sUnion :
    w ∈ exhᴵᴱ ALT φ ↔ w ∈ φ ∧ {a ∈ ALT | w ∈ a} ⊆
      ⋃₀ {P | Minimal (· ∈ (fun w ↦ {a ∈ ALT | w ∈ a}) '' φ) P} := by
  rw [mem_exhIE_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a ⟨ha, hwa⟩ ↦ ?_, fun h a ha hwa ↦ ?_⟩
  · by_contra hn
    exact h a ((mem_IE_iff_forall_minimal ha).2 fun P hP haP ↦
      hn ⟨P, hP, haP⟩) hwa
  · obtain ⟨P, hP, haP⟩ := h ⟨ha.1, hwa⟩
    exact (mem_IE_iff_forall_minimal ha.1).1 ha P hP haP

end Verified

/-! ### Decidability -/

section Decidable

variable {ALT φ} [Fintype World] {ι : Type*} [Fintype ι] {f : ι → Set World}
  [∀ i, DecidablePred (· ∈ f i)] [DecidablePred (· ∈ φ)]

/-- Over finitely many worlds and alternatives, innocent excludability of an alternative is
decidable. -/
instance (i : ι) : Decidable ((f i) ∈ IE (Set.range f) φ) :=
  decidable_of_iff (∀ v, v ∈ exhᵐʷ (Set.range f) φ → v ∉ f i)
    (mem_IE_iff_exhMW_subset_compl _ φ _ (Set.mem_range_self i)).symm

/-- Over finitely many worlds and alternatives, membership in innocent exclusion is decidable. -/
instance : DecidablePred (· ∈ exhᴵᴱ (Set.range f) φ) := fun u ↦
  decidable_of_iff (u ∈ φ ∧ ∀ i, (∀ v, v ∈ exhᵐʷ (Set.range f) φ → v ∉ f i) → u ∉ f i) <| by
    rw [exhIE_eq_setOf_exhMW_subset_compl]
    simp [Set.subset_def]

instance {A : Set ι} [DecidablePred (· ∈ A)] : DecidablePred (· ∈ exhᴵᴱ (f '' A) φ) := fun u ↦
  decidable_of_iff (u ∈ φ ∧ ∀ i, i ∈ A → (∀ v, v ∈ exhᵐʷ (f '' A) φ → v ∉ f i) → u ∉ f i) <| by
    rw [exhIE_eq_setOf_exhMW_subset_compl]
    simp [Set.subset_def]

end Decidable

end Exhaustification
