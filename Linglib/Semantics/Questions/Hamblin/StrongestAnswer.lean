module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Antichain
public import Linglib.Semantics.Questions.Hamblin.Basic
public import Linglib.Core.Order.OfLowerSets.Lattice

/-!
# The strongest true answer

Let `H` be a Hamblin set. A strongest true answer at a world `w` is a member of `H` that is true at
`w` and entails every member of `H` that is true at `w`. We write `IsStrongestTrueAnswer H w p`,
which unfolds to `IsLeast (karttunen H w) p`.

[dayal-1996] proposes that a question presupposes that it has a strongest true answer. We call this
condition `HasStrongestTrueAnswer H w`.

The main result is that the presupposition holds at `w` if and only if the weak answer at `w` is
itself a member of `H`. See `Question.hasStrongestTrueAnswer_iff`.

A Hamblin set ranks worlds as a premise set does, and in that order the weak answer at `w` is the
set of worlds at or below `w`. The presupposition holds everywhere just in case every such
principal lower set is a member, so a Hamblin set satisfying it everywhere is a preorder on the
worlds with a family of its lower sets containing the principal ones. See
`Question.forall_hasStrongestTrueAnswer_iff_setOf_le_mem`,
`Preorder.ofLowerSets_eq_of_subset_lowerSets` and `Question.eq_range_setOf_le_iff`.

Members of `H` are lower sets of the order `H` induces, and so are their unions and intersections.
The presupposition holds everywhere just in case every lower set is a union of members, and it
holds everywhere of the negated members just in case every lower set is an intersection of members.
Both hold just in case the unions of members are the intersections of members. See
`Question.forall_hasStrongestTrueAnswer_iff_image_sUnion`,
`Question.forall_hasStrongestTrueAnswer_image_compl_iff_image_sInter` and
`Question.forall_hasStrongestTrueAnswer_and_image_compl_iff`.

## TODO

* A strongest true answer is a least element of the true answers under entailment. State beside
  it the weaker condition that every true answer is entailed by a minimal true one, and relate the
  pair to a least and to minimal closest worlds in ordering semantics:
  `Consequence.entails_singleton_iff_ofLowerSets_theories_le` exchanges answers and worlds, and
  `IsLeast.minimalFor` gives the implication on either side.

## References

* [dayal-1996]
* [heim-1994]
* [beck-rullmann-1999]
* [dayal-2016]
* [xiang-2022]
-/

@[expose] public section

open scoped PremiseOrdering

namespace Question

variable {W : Type*} (H : Set (Set W)) (w : W)

/-! ### Dayal's strongest true answer -/

/-- A strongest true answer at `w` is a member of `H` true at `w` that entails every member true
at `w`, [dayal-1996]'s maximally informative true member. -/
abbrev IsStrongestTrueAnswer (p : Set W) : Prop := IsLeast (karttunen H w) p

/-- Dayal's existential presupposition holds at `w` when a strongest true member exists. -/
def HasStrongestTrueAnswer : Prop := ∃ p, IsStrongestTrueAnswer H w p

/-- The worlds where Dayal's existential presupposition holds. -/
def presupposition : Set W := {w | HasStrongestTrueAnswer H w}

@[simp] theorem mem_presupposition : w ∈ presupposition H ↔ HasStrongestTrueAnswer H w := Iff.rfl

theorem isStrongestTrueAnswer_iff {p : Set W} :
    IsStrongestTrueAnswer H w p ↔ p ∈ H ∧ p = weakAnswer H w := by
  constructor
  · intro h
    exact ⟨h.1.1,
      (Set.subset_sInter fun _ hq => h.2 hq).antisymm (Set.sInter_subset_of_mem h.1)⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨⟨hp, self_mem_weakAnswer H w⟩, fun _ hq => Set.sInter_subset_of_mem hq⟩

theorem hasStrongestTrueAnswer_iff : HasStrongestTrueAnswer H w ↔ weakAnswer H w ∈ H :=
  ⟨fun ⟨_, h⟩ =>
    have h' := (isStrongestTrueAnswer_iff H w).1 h
    h'.2 ▸ h'.1,
   fun h => ⟨_, (isStrongestTrueAnswer_iff H w).2 ⟨h, rfl⟩⟩⟩

/-! ### The order a Hamblin set induces

A Hamblin set ranks worlds as a premise set does: `v` lies below `w` when every member true at
`w` is true at `v`. The weak answer at `w` is the set of worlds at or below `w`, every member is a
lower set, and Dayal's presupposition holds everywhere just in case each of these principal
lower sets is a member. A Hamblin set satisfying the presupposition everywhere is thus a preorder
on the worlds together with a family of its lower sets that contains the principal ones. -/

/-- The weak answer at `w` is the set of worlds at or below `w` in the order `H` induces. -/
theorem weakAnswer_eq_setOf_le :
    weakAnswer H w = {v | v ≤[H] w} := by
  ext v
  simp [Preorder.ofLowerSets_le_iff]

/-- Dayal's presupposition holds at every world just in case every principal lower set of the
order `H` induces is a member of `H`. -/
theorem forall_hasStrongestTrueAnswer_iff_setOf_le_mem :
    (∀ w, HasStrongestTrueAnswer H w) ↔
      ∀ w, {v | v ≤[H] w} ∈ H := by
  simp only [hasStrongestTrueAnswer_iff, weakAnswer_eq_setOf_le]

/-- The weak answer of the negated members at `w` is the set of worlds at or above `w` in the order
`H` induces. -/
theorem weakAnswer_image_compl_eq_setOf_le : weakAnswer (compl '' H) w = {v | w ≤[H] v} := by
  ext v
  rw [mem_weakAnswer, Set.forall_mem_image]
  exact (forall₂_congr fun p _ ↦ not_imp_not).trans (Preorder.ofLowerSets_le_iff H w v).symm

/-- Dayal's presupposition holds of the negated members at every world just in case the complement
of every principal upper set of the order `H` induces is a member of `H`. -/
theorem forall_hasStrongestTrueAnswer_image_compl_iff :
    (∀ w, HasStrongestTrueAnswer (compl '' H) w) ↔ ∀ w, {v | w ≤[H] v}ᶜ ∈ H := by
  simp only [hasStrongestTrueAnswer_iff, weakAnswer_image_compl_eq_setOf_le, Set.mem_compl_image]

theorem sUnion_mem_lowerSets {S : Set (Set W)} (hS : S ⊆ H) : ⋃₀ S ∈ (≤[H]).lowerSets :=
  fun _ _ hvu ⟨p, hp, hu⟩ ↦ ⟨p, hp, (Preorder.ofLowerSets_le_iff H _ _).1 hvu p (hS hp) hu⟩

theorem sInter_mem_lowerSets {S : Set (Set W)} (hS : S ⊆ H) : ⋂₀ S ∈ (≤[H]).lowerSets :=
  fun _ _ hvu hu p hp ↦ (Preorder.ofLowerSets_le_iff H _ _).1 hvu p (hS hp) (hu p hp)

theorem setOf_le_mem_of_mem_image_sUnion (h : {v | v ≤[H] w} ∈ Set.sUnion '' 𝒫 H) :
    {v | v ≤[H] w} ∈ H := by
  obtain ⟨S, hS, hSw⟩ := h
  obtain ⟨p, hp, hwp⟩ : w ∈ ⋃₀ S := by
    rw [hSw]
    exact (Preorder.ofLowerSets_le_iff H w w).2 fun _ _ h ↦ h
  have hpw : p = {v | v ≤[H] w} := subset_antisymm
    ((Set.subset_sUnion_of_mem hp).trans hSw.subset)
    fun v hv ↦ (Preorder.ofLowerSets_le_iff H v w).1 hv p (hS hp) hwp
  exact hpw ▸ hS hp

theorem compl_setOf_le_mem_of_mem_image_sInter (h : {v | w ≤[H] v}ᶜ ∈ Set.sInter '' 𝒫 H) :
    {v | w ≤[H] v}ᶜ ∈ H := by
  obtain ⟨S, hS, hSw⟩ := h
  obtain ⟨p, hp, hwp⟩ : ∃ p ∈ S, w ∉ p := by
    by_contra hall
    have hw : w ∈ ⋂₀ S := fun p hp ↦ by_contra fun hwp ↦ hall ⟨p, hp, hwp⟩
    exact hSw.subset hw
      ((Preorder.ofLowerSets_le_iff H w w).2 fun _ _ h ↦ h)
  have hpw : p = {v | w ≤[H] v}ᶜ := subset_antisymm
    (fun v hv hwv ↦ hwp ((Preorder.ofLowerSets_le_iff H w v).1 hwv p (hS hp) hv))
    (hSw.symm.subset.trans (Set.sInter_subset_of_mem hp))
  exact hpw ▸ hS hp

/-- Dayal's presupposition holds at every world just in case the unions of members of `H` are
exactly the lower sets of the order `H` induces. -/
theorem forall_hasStrongestTrueAnswer_iff_image_sUnion :
    (∀ w, HasStrongestTrueAnswer H w) ↔ Set.sUnion '' 𝒫 H = (≤[H]).lowerSets := by
  rw [forall_hasStrongestTrueAnswer_iff_setOf_le_mem]
  refine ⟨fun h ↦ subset_antisymm (Set.image_subset_iff.2 fun S hS ↦ sUnion_mem_lowerSets H hS)
      fun s hs ↦ ⟨(fun w ↦ {v | v ≤[H] w}) '' s, Set.image_subset_iff.2 fun w _ ↦ h w, ?_⟩,
    fun h w ↦ setOf_le_mem_of_mem_image_sUnion H w ?_⟩
  · ext v
    simp only [Set.sUnion_image, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨w, hw, hvw⟩ ↦ hs hvw hw,
      fun hv ↦ ⟨v, hv, (Preorder.ofLowerSets_le_iff H v v).2 fun _ _ h ↦ h⟩⟩
  · rw [h]
    exact fun a b hba hab ↦ (≤[H]).le_trans b a w hba hab

/-- Dayal's presupposition holds of the negated members at every world just in case the
intersections of members of `H` are exactly the lower sets of the order `H` induces. -/
theorem forall_hasStrongestTrueAnswer_image_compl_iff_image_sInter :
    (∀ w, HasStrongestTrueAnswer (compl '' H) w) ↔ Set.sInter '' 𝒫 H = (≤[H]).lowerSets := by
  rw [forall_hasStrongestTrueAnswer_image_compl_iff]
  refine ⟨fun h ↦ subset_antisymm (Set.image_subset_iff.2 fun S hS ↦ sInter_mem_lowerSets H hS)
      fun s hs ↦ ⟨(fun w ↦ {v | (≤[H]).le w v}ᶜ) '' sᶜ, Set.image_subset_iff.2 fun w _ ↦ h w, ?_⟩,
    fun h w ↦ compl_setOf_le_mem_of_mem_image_sInter H w ?_⟩
  · ext v
    simp only [Set.sInter_image, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact ⟨fun hv ↦ by_contra fun hvs ↦
        hv v hvs ((Preorder.ofLowerSets_le_iff H v v).2 fun _ _ h ↦ h),
      fun hv w hw hwv ↦ hw (hs hwv hv)⟩
  · rw [h]
    exact fun a b hba hab hwb ↦ hab ((≤[H]).le_trans w b a hwb hba)

/-- Dayal's presupposition holds everywhere of a Hamblin set and of its negated members just in
case the unions of members are the intersections of members. -/
theorem forall_hasStrongestTrueAnswer_and_image_compl_iff :
    ((∀ w, HasStrongestTrueAnswer H w) ∧ ∀ w, HasStrongestTrueAnswer (compl '' H) w) ↔
      Set.sUnion '' 𝒫 H = Set.sInter '' 𝒫 H := by
  refine ⟨fun h ↦ ((forall_hasStrongestTrueAnswer_iff_image_sUnion H).1 h.1).trans
      ((forall_hasStrongestTrueAnswer_image_compl_iff_image_sInter H).1 h.2).symm, fun h ↦ ⟨?_, ?_⟩⟩
  · rw [forall_hasStrongestTrueAnswer_iff_setOf_le_mem]
    refine fun w ↦ setOf_le_mem_of_mem_image_sUnion H w ?_
    rw [h, ← weakAnswer_eq_setOf_le]
    exact ⟨karttunen H w, karttunen_subset H w, rfl⟩
  · rw [forall_hasStrongestTrueAnswer_image_compl_iff]
    refine fun w ↦ compl_setOf_le_mem_of_mem_image_sInter H w ?_
    rw [← h]
    refine ⟨{p ∈ H | w ∉ p}, Set.sep_subset _ _, ?_⟩
    ext v
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, Preorder.ofLowerSets_le_iff]
    push Not
    exact ⟨fun ⟨p, ⟨hp, hwp⟩, hv⟩ ↦ ⟨p, hp, hv, hwp⟩, fun ⟨p, hp, hv, hwp⟩ ↦ ⟨p, ⟨hp, hwp⟩, hv⟩⟩

/-- A Hamblin set is the family of principal lower sets of the order it induces just in case
Dayal's presupposition holds everywhere and every member is the strongest true answer at some
world. -/
theorem eq_range_setOf_le_iff :
    H = Set.range (fun w ↦ {v | v ≤[H] w}) ↔
      (∀ w, HasStrongestTrueAnswer H w) ∧ ∀ p ∈ H, ∃ w, IsStrongestTrueAnswer H w p := by
  constructor
  · intro h
    have hD : ∀ w, {v | v ≤[H] w} ∈ H :=
      fun w ↦ (Set.ext_iff.1 h _).2 ⟨w, rfl⟩
    refine ⟨(forall_hasStrongestTrueAnswer_iff_setOf_le_mem H).2 hD, fun p hp ↦ ?_⟩
    obtain ⟨w, hw⟩ := (Set.ext_iff.1 h p).1 hp
    exact ⟨w, (isStrongestTrueAnswer_iff H w).2
      ⟨hp, hw.symm.trans (weakAnswer_eq_setOf_le H w).symm⟩⟩
  · rintro ⟨hD, hN⟩
    ext p
    constructor
    · intro hp
      obtain ⟨w, hw⟩ := hN p hp
      exact ⟨w, (weakAnswer_eq_setOf_le H w).symm.trans
        ((isStrongestTrueAnswer_iff H w).1 hw).2.symm⟩
    · rintro ⟨w, rfl⟩
      exact (forall_hasStrongestTrueAnswer_iff_setOf_le_mem H).1 hD w

theorem HasStrongestTrueAnswer.exists_mem {H : Set (Set W)} {w : W}
    (h : HasStrongestTrueAnswer H w) : ∃ p ∈ H, w ∈ p :=
  let ⟨p, hp⟩ := h; ⟨p, hp.1.1, hp.1.2⟩

/-- When the members exclude one another, Dayal's presupposition is that one of them is true. -/
theorem presupposition_eq_sUnion {H : Set (Set W)} (hH : H.PairwiseDisjoint id) :
    presupposition H = ⋃₀ H := by
  refine Set.ext fun w ↦ ⟨fun h ↦ let ⟨p, hp, hw⟩ := h.exists_mem; ⟨p, hp, hw⟩,
    fun ⟨p, hp, hw⟩ ↦ ⟨p, ⟨hp, hw⟩, fun q hq ↦ ?_⟩⟩
  rw [hH.elim hq.1 hp (Set.not_disjoint_iff.2 ⟨w, hq.2, hw⟩)]

/-- A proposition and its negation carry no presupposition as a question. -/
theorem presupposition_pair_compl (p : Set W) : presupposition {p, pᶜ} = Set.univ := by
  rw [presupposition_eq_sUnion, Set.sUnion_pair, Set.union_compl_self]
  rintro a (rfl | rfl) b (rfl | rfl) hab
  exacts [absurd rfl hab, disjoint_compl_right, disjoint_compl_left, absurd rfl hab]

/-! ### Pulling back along a map of worlds

A map `f : V → W` of worlds pulls a Hamblin set over `W` back to one over `V`, with members the
preimages. Its true members at `v` are the preimages of the true members at `f v`, and when `f` is
surjective the preimage keeps the entailments among them, so strongest and minimal true members
correspond. -/

section Preimage

variable {V : Type*} {H : Set (Set W)} {f : V → W} {v : V} {p : Set W}

theorem karttunen_image_preimage (H : Set (Set W)) (f : V → W) (v : V) :
    karttunen ((f ⁻¹' ·) '' H) v = (f ⁻¹' ·) '' karttunen H (f v) := by
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hv⟩
    exact ⟨q, ⟨hq, hv⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hv⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, hv⟩

theorem isStrongestTrueAnswer_image_preimage (hf : Function.Surjective f) :
    IsStrongestTrueAnswer ((f ⁻¹' ·) '' H) v (f ⁻¹' p) ↔ IsStrongestTrueAnswer H (f v) p := by
  constructor
  · rintro ⟨⟨⟨q, hq, hqp⟩, hv⟩, hmin⟩
    obtain rfl := Set.preimage_injective.2 hf hqp
    exact ⟨⟨hq, hv⟩, fun r hr ↦ hf.preimage_subset_preimage_iff.1 (hmin ⟨⟨r, hr.1, rfl⟩, hr.2⟩)⟩
  · rintro ⟨⟨hp, hv⟩, hmin⟩
    refine ⟨⟨⟨p, hp, rfl⟩, hv⟩, ?_⟩
    rintro _ ⟨⟨r, hr, rfl⟩, hvr⟩
    exact Set.preimage_mono (hmin ⟨hr, hvr⟩)

/-- Dayal's presupposition holds of the pulled-back Hamblin set at `v` just in case it holds of
the original at `f v`. -/
theorem hasStrongestTrueAnswer_image_preimage (hf : Function.Surjective f) :
    HasStrongestTrueAnswer ((f ⁻¹' ·) '' H) v ↔ HasStrongestTrueAnswer H (f v) := by
  constructor
  · rintro ⟨_, hp⟩
    obtain ⟨⟨p, -, rfl⟩, -⟩ := id hp.1
    exact ⟨p, (isStrongestTrueAnswer_image_preimage hf).1 hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨_, (isStrongestTrueAnswer_image_preimage hf).2 hp⟩

theorem minimal_mem_karttunen_image_preimage (hf : Function.Surjective f) :
    Minimal (· ∈ karttunen ((f ⁻¹' ·) '' H) v) (f ⁻¹' p) ↔
      Minimal (· ∈ karttunen H (f v)) p := by
  rw [karttunen_image_preimage]
  let e : Set W ↪o Set V :=
    ⟨⟨(f ⁻¹' ·), Set.preimage_injective.2 hf⟩, hf.preimage_subset_preimage_iff⟩
  exact ⟨fun h ↦ (e.minimal_mem_image_iff (e.injective.mem_set_image.1 h.1)).1 h,
    fun h ↦ (e.minimal_mem_image_iff h.1).2 h⟩

end Preimage

/-! ### Topical properties

A question as a topical property `P : α → Set W`, from short answers to propositions
([xiang-2022]), has the Hamblin set `Set.range P`, or `P '' D` over a domain `D` of short answers,
whose true members are the image of the true short answers. -/

section Range

variable {α : Type*}

theorem karttunen_image (P : α → Set W) (D : Set α) (w : W) :
    karttunen (P '' D) w = P '' {a ∈ D | w ∈ P a} := by
  ext p
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hw⟩
    exact ⟨a, ⟨ha, hw⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hw⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hw⟩

theorem karttunen_range (P : α → Set W) (w : W) :
    karttunen (Set.range P) w = P '' {a | w ∈ P a} := by
  rw [← Set.image_univ, karttunen_image, Set.sep_univ]

theorem hasStrongestTrueAnswer_range_iff (P : α → Set W) (w : W) :
    HasStrongestTrueAnswer (Set.range P) w ↔
      ∃ a, w ∈ P a ∧ ∀ b, w ∈ P b → P a ⊆ P b := by
  constructor
  · rintro ⟨p, ⟨⟨a, rfl⟩, hw⟩, hmin⟩
    exact ⟨a, hw, fun b hb => hmin ⟨⟨b, rfl⟩, hb⟩⟩
  · rintro ⟨a, hw, hmin⟩
    exact ⟨P a, ⟨⟨a, rfl⟩, hw⟩, by rintro q ⟨⟨b, rfl⟩, hb⟩; exact hmin b hb⟩

theorem isStrongestTrueAnswer_range_iff {P : α → Set W} {a : α} {w : W} :
    IsStrongestTrueAnswer (Set.range P) w (P a) ↔ w ∈ P a ∧ ∀ b, w ∈ P b → P a ⊆ P b := by
  rw [IsStrongestTrueAnswer, karttunen_range]
  exact and_congr ⟨fun ⟨_, hb, h⟩ => h ▸ hb, fun h => ⟨a, h, rfl⟩⟩ Set.forall_mem_image

theorem hasStrongestTrueAnswer_range_iff_exists {P : α → Set W} {w : W} :
    HasStrongestTrueAnswer (Set.range P) w ↔
      ∃ a, IsStrongestTrueAnswer (Set.range P) w (P a) := by
  refine ⟨fun ⟨p, hp⟩ => ?_, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
  obtain ⟨⟨a, rfl⟩, -⟩ := hp.1
  exact ⟨a, hp⟩

section LinearOrder

variable [LinearOrder α] {φ : α → Set W} {w : W}

theorem hasStrongestTrueAnswer_range_iff_isGreatest (hφ : StrictAnti φ) :
    HasStrongestTrueAnswer (Set.range φ) w ↔ ∃ m, IsGreatest {d | w ∈ φ d} m := by
  rw [hasStrongestTrueAnswer_range_iff]
  exact ⟨fun ⟨x, hxw, hent⟩ => ⟨x, hxw, fun y hy => not_lt.1 fun hxy => (hφ hxy).2 (hent y hy)⟩,
    fun ⟨m, hm⟩ => ⟨m, hm.1, fun _ hb => hφ.antitone (hm.2 hb)⟩⟩

theorem hasStrongestTrueAnswer_range_iff_isLeast (hφ : StrictMono φ) :
    HasStrongestTrueAnswer (Set.range φ) w ↔ ∃ m, IsLeast {d | w ∈ φ d} m :=
  hasStrongestTrueAnswer_range_iff_isGreatest (φ := fun d : αᵒᵈ => φ (OrderDual.ofDual d))
    fun _ _ h => hφ h

end LinearOrder

end Range

theorem isLeast_singleton (p : Set W) : IsLeast {p} p :=
  ⟨Set.mem_singleton p, fun _ hq => le_of_eq (Set.mem_singleton_iff.1 hq).symm⟩

theorem isStrongestTrueAnswer_iff_of_antichain (hH : IsAntichain (· ⊆ ·) H) {p : Set W} :
    IsStrongestTrueAnswer H w p ↔ karttunen H w = {p} := by
  constructor
  · intro h
    refine Set.eq_singleton_iff_unique_mem.2 ⟨h.1, fun q hq => ?_⟩
    by_contra hne
    exact hH h.1.1 hq.1 (Ne.symm hne) (h.2 hq)
  · intro h
    rw [IsStrongestTrueAnswer, h]
    exact isLeast_singleton p

theorem hasStrongestTrueAnswer_iff_of_antichain (hH : IsAntichain (· ⊆ ·) H) :
    HasStrongestTrueAnswer H w ↔ ∃ p, karttunen H w = {p} :=
  exists_congr fun _ => isStrongestTrueAnswer_iff_of_antichain H w hH

open Classical in
/-- Dayal's answerhood operator Ans-D returns the strongest true member when the presupposition
holds. -/
noncomputable def dayalAns : Option (Set W) :=
  if weakAnswer H w ∈ H then some (weakAnswer H w) else none

theorem dayalAns_eq_some_iff {p : Set W} :
    dayalAns H w = some p ↔ IsStrongestTrueAnswer H w p := by
  rw [isStrongestTrueAnswer_iff, dayalAns]
  split_ifs with h
  · constructor
    · intro e
      rw [Option.some.injEq] at e
      exact ⟨e ▸ h, e.symm⟩
    · rintro ⟨_, e⟩
      rw [e]
  · exact ⟨fun e => (by simp at e), fun ⟨hp, e⟩ => (h (e ▸ hp)).elim⟩

theorem dayalAns_isSome_iff : (dayalAns H w).isSome ↔ HasStrongestTrueAnswer H w := by
  rw [hasStrongestTrueAnswer_iff, dayalAns]
  split_ifs with h <;> simp [h]

theorem dayalAns_eq_none_iff : dayalAns H w = none ↔ ¬ HasStrongestTrueAnswer H w := by
  rw [hasStrongestTrueAnswer_iff, dayalAns]
  split_ifs with h <;> simp [h]

/-! ### Resolvability on an information state -/

/-- The members of `H` an information state `s` supports. -/
def supported (s : Set W) : Set (Set W) := {p ∈ H | s ⊆ p}

@[simp] theorem mem_supported {s p : Set W} : p ∈ supported H s ↔ p ∈ H ∧ s ⊆ p := Iff.rfl

@[simp] theorem supported_singleton : supported H {w} = karttunen H w := by
  ext p
  simp [supported, karttunen]

/-- Dayal's presupposition holds on an information state when the state supports a least member.
On the singleton state `{w}` it is the presupposition at `w`. -/
def HasStrongestAnswerOn (s : Set W) : Prop := ∃ p, IsLeast (supported H s) p

theorem hasStrongestAnswerOn_singleton :
    HasStrongestAnswerOn H {w} ↔ HasStrongestTrueAnswer H w := by
  rw [HasStrongestAnswerOn, supported_singleton]
  rfl

end Question
