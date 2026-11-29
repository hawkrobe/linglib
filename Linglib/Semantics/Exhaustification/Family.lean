module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Hom.Basic
public import Linglib.Core.Order.SupClosed

/-!
# Finite families of propositions

For a finite set `I` of indices and a family `p : ι → Set World` of propositions, the disjuncts,
this file collects what holds of the disjunctions `⋃ i ∈ S, p i` over subsets `S ⊆ I` before any
exhaustification operator is applied to them. The closure of the disjuncts under disjunction,
`supClosure (p '' I)`, consists of the disjunctions over the nonempty subsets of `I`. The minterm
of `T ⊆ I` holds at the worlds where the disjuncts that hold are exactly those of `T`; the
minterms are the cells of the partition the disjuncts induce.

## Main definitions

* `Exhaustification.Separating`: each disjunct holds alone at some world, and all hold together at
  some world.
* `Exhaustification.biUnionOrderEmbedding`: for separated disjuncts, the disjunction over a
  subset as an order embedding.
* `Exhaustification.minterm`: the worlds where exactly the disjuncts of a given subset hold.
* `Exhaustification.IsIndependentFamily`: every minterm is nonempty.
* `Exhaustification.subDisjsOfCard`: the disjunction over `I` with the disjunctions over its
  subsets of a given size.
* `Exhaustification.trueCount`, `Exhaustification.atLeastTrue`: the number of disjuncts true at a
  world, and the proposition that at least `k` are.

## Main results

* `Exhaustification.biUnion_subset_biUnion_iff`: for separated disjuncts, one disjunction entails
  another exactly when its disjuncts are among the other's.
* `Exhaustification.eq_of_mem_minterm`: a world lies in one minterm only.
* `Exhaustification.IsIndependentFamily.separating`: an independent family is separated.
* `Exhaustification.forall_card_eq_exists_mem_iff`: every subset of size `m` meets `T` exactly
  when `|I| < m + |T|`.

## References

* [bar-lev-2021]
* [bar-lev-fox-2020]
-/

@[expose] public section

namespace Exhaustification

variable {World ι : Type*} (I : Finset ι) (p : ι → Set World)

/-- `subDisjsOfCard I p m` collects the disjunction over `I` and the disjunctions over its
subsets of size `m`. -/
def subDisjsOfCard (m : ℕ) : Set (Set World) :=
  insert (⋃ i ∈ I, p i) {q | ∃ S ⊆ I, S.card = m ∧ q = ⋃ i ∈ S, p i}

variable {I p}

theorem subDisjsOfCard_subset_supClosure (hI : I.Nonempty) {m : ℕ} (hm : 0 < m) :
    subDisjsOfCard I p m ⊆ supClosure (p '' I) := by
  rintro q (rfl | ⟨S, hS, hcard, rfl⟩)
  · exact Set.mem_supClosure_image.2 ⟨I, hI, subset_rfl, rfl⟩
  · exact Set.mem_supClosure_image.2 ⟨S, Finset.card_pos.1 (hcard ▸ hm), hS, rfl⟩

variable (I p) in
/-- The disjuncts are separated: each holds alone at some world, and all hold together at some
world. -/
structure Separating : Prop where
  /-- Each disjunct holds alone at some world. -/
  single : ∀ i ∈ I, ∃ w, ∀ j ∈ I, w ∈ p j ↔ j = i
  /-- All the disjuncts hold together at some world. -/
  all : ∃ w, ∀ i ∈ I, w ∈ p i

/-- Independent disjuncts, any nonempty combination of which is realized at some world, are
separated. -/
theorem Separating.of_forall_subset [DecidableEq ι]
    (h : ∀ T ⊆ I, T.Nonempty → ∃ w, ∀ i ∈ I, w ∈ p i ↔ i ∈ T) (hI : I.Nonempty) :
    Separating I p where
  single i hi :=
    let ⟨w, hw⟩ := h {i} (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i)
    ⟨w, fun j hj ↦ (hw j hj).trans Finset.mem_singleton⟩
  all := let ⟨w, hw⟩ := h I subset_rfl hI; ⟨w, fun i hi ↦ (hw i hi).2 hi⟩

/-- For separated disjuncts, one disjunction entails another exactly when its disjuncts are
among the other's. -/
theorem biUnion_subset_biUnion_iff (hsep : ∀ i ∈ I, ∃ w, ∀ j ∈ I, w ∈ p j ↔ j = i)
    {S T : Finset ι} (hS : S ⊆ I) (hT : T ⊆ I) :
    ⋃ i ∈ S, p i ⊆ ⋃ i ∈ T, p i ↔ S ⊆ T := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ Set.biUnion_subset_biUnion_left (Finset.coe_subset.2 h)⟩
  obtain ⟨w, hw⟩ := hsep i (hS hi)
  obtain ⟨k, hk, hwk⟩ := Set.mem_iUnion₂.1 (h (Set.mem_biUnion hi ((hw i (hS hi)).2 rfl)))
  exact (hw k (hT hk)).1 hwk ▸ hk

/-- For separated disjuncts, taking the disjunction over a subset of them is an order
embedding. -/
def biUnionOrderEmbedding (hsep : ∀ i ∈ I, ∃ w, ∀ j ∈ I, w ∈ p j ↔ j = i) :
    {S : Finset ι // S ⊆ I} ↪o Set World :=
  OrderEmbedding.ofMapLEIff (fun S ↦ ⋃ i ∈ S.1, p i) fun S T ↦
    biUnion_subset_biUnion_iff hsep S.2 T.2

@[simp] theorem biUnionOrderEmbedding_apply (hsep : ∀ i ∈ I, ∃ w, ∀ j ∈ I, w ∈ p j ↔ j = i)
    (S : {S : Finset ι // S ⊆ I}) : biUnionOrderEmbedding hsep S = ⋃ i ∈ S.1, p i :=
  rfl

theorem Separating.biUnion_nonempty (h : Separating I p) (hI : I.Nonempty) :
    (⋃ i ∈ I, p i).Nonempty :=
  let ⟨w, hw⟩ := h.all
  let ⟨i, hi⟩ := hI
  ⟨w, Set.mem_biUnion hi (hw i hi)⟩

theorem biUnion_mem_supClosure (hI : I.Nonempty) : (⋃ i ∈ I, p i) ∈ supClosure (p '' I) :=
  Set.mem_supClosure_image.2 ⟨I, hI, subset_rfl, rfl⟩

theorem subset_biUnion_of_mem_supClosure {q : Set World} (hq : q ∈ supClosure (p '' I)) :
    q ⊆ ⋃ i ∈ I, p i := by
  obtain ⟨S, -, hS, rfl⟩ := Set.mem_supClosure_image.1 hq
  exact Set.biUnion_subset_biUnion_left hS

theorem mem_of_mem_supClosure_image {w : World} (hw : ∀ i ∈ I, w ∈ p i) {q : Set World}
    (hq : q ∈ supClosure (p '' I)) : w ∈ q :=
  let ⟨_, ⟨j, hj⟩, hS, h⟩ := Set.mem_supClosure_image.1 hq
  h ▸ Set.mem_biUnion hj (hw j (hS hj))

theorem hsplit_supClosure :
    ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ∃ S ⊆ I, (⋃ k ∈ S, p k) ∈ supClosure (p '' I) ∧ j ∈ S ∧ i ∉ S :=
  fun _ _ j hj hji ↦ ⟨{j}, by simpa, Set.mem_supClosure_image.2 ⟨{j}, by simp, by simpa, rfl⟩,
    by simp, by simpa using hji.symm⟩

/-! ### Minterms

The minterm of a set `T` of disjuncts holds where the disjuncts that hold are exactly those of
`T`. The minterms of the subsets of `I` are the cells of the partition the disjuncts induce, and
every Boolean combination of the disjuncts is a union of them. -/

section Minterm

variable {S T : Finset ι} {w : World}

variable (I p) in
/-- The worlds where the disjuncts of `I` that hold are exactly those of `T`. -/
def minterm (T : Finset ι) : Set World := {w | ∀ i ∈ I, w ∈ p i ↔ i ∈ T}

@[simp] theorem mem_minterm : w ∈ minterm I p T ↔ ∀ i ∈ I, w ∈ p i ↔ i ∈ T := Iff.rfl

theorem minterm_self : minterm I p I = ⋂ i ∈ I, p i := by
  ext w; simp +contextual

theorem minterm_empty : minterm I p ∅ = (⋃ i ∈ I, p i)ᶜ := by
  ext w; simp

/-- A world lies in the minterm of one subset of the disjuncts only. -/
theorem eq_of_mem_minterm (hS : S ⊆ I) (hT : T ⊆ I) (hwS : w ∈ minterm I p S)
    (hwT : w ∈ minterm I p T) : S = T :=
  Finset.Subset.antisymm (fun i hi ↦ (hwT i (hS hi)).1 ((hwS i (hS hi)).2 hi))
    fun i hi ↦ (hwS i (hT hi)).1 ((hwT i (hT hi)).2 hi)

theorem minterm_subset_biUnion (hT : T ⊆ I) (hne : T.Nonempty) :
    minterm I p T ⊆ ⋃ i ∈ I, p i :=
  fun _ hw ↦ let ⟨i, hi⟩ := hne; Set.mem_biUnion (hT hi) ((hw i (hT hi)).2 hi)

/-- A disjunction is the disjunction of the minterms of the nonempty sets of its disjuncts. -/
theorem biUnion_mem_supClosure_minterm (hI : I.Nonempty) :
    (⋃ i ∈ I, p i) ∈ supClosure (minterm I p '' {T | T ⊆ I ∧ T.Nonempty}) := by
  classical
  refine Set.mem_supClosure_image.2 ⟨I.powerset.erase ∅, ⟨I, by simp [hI.ne_empty]⟩,
    fun T hT ↦ by simpa [Finset.nonempty_iff_ne_empty, and_comm] using hT,
    Set.Subset.antisymm (Set.iUnion₂_subset fun T hT ↦ ?_) fun w hw ↦ ?_⟩
  · obtain ⟨hne, hTI⟩ := Finset.mem_erase.1 hT
    exact minterm_subset_biUnion (Finset.mem_powerset.1 hTI) (Finset.nonempty_iff_ne_empty.2 hne)
  · obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 hw
    exact Set.mem_biUnion (x := I.filter (w ∈ p ·)) (Finset.mem_erase.2
      ⟨Finset.ne_empty_of_mem (Finset.mem_filter.2 ⟨hi, hwi⟩),
        Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩) fun j hj ↦ by simp [hj]

variable (I p) in
/-- The disjuncts form an independent family: every set of them is the set of those that hold at
some world. -/
def IsIndependentFamily : Prop := ∀ T ⊆ I, (minterm I p T).Nonempty

namespace IsIndependentFamily

variable (h : IsIndependentFamily I p)
include h

theorem separating (hI : I.Nonempty) : Separating I p := by
  classical exact .of_forall_subset (fun T hT _ ↦ h T hT) hI

theorem minterm_subset_minterm_iff (hS : S ⊆ I) (hT : T ⊆ I) :
    minterm I p S ⊆ minterm I p T ↔ S = T :=
  ⟨fun hsub ↦ let ⟨_, hw⟩ := h S hS; eq_of_mem_minterm hS hT hw (hsub hw), fun h ↦ h ▸ subset_rfl⟩

theorem minterm_subset_biUnion_iff (hT : T ⊆ I) :
    minterm I p T ⊆ ⋃ i ∈ I, p i ↔ T.Nonempty := by
  refine ⟨fun hsub ↦ ?_, minterm_subset_biUnion hT⟩
  obtain ⟨w, hw⟩ := h T hT
  obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 (hsub hw)
  exact ⟨i, (hw i hi).1 hwi⟩

theorem not_minterm_subset_compl_minterm (hT : T ⊆ I) :
    ¬ minterm I p T ⊆ (minterm I p T)ᶜ :=
  fun hsub ↦ let ⟨_, hw⟩ := h T hT; hsub hw hw

end IsIndependentFamily

end Minterm

theorem hsplit_image :
    ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ∃ S ⊆ I, (⋃ k ∈ S, p k) ∈ p '' ↑I ∧ j ∈ S ∧ i ∉ S :=
  fun _ _ j hj hji ↦ ⟨{j}, by simpa, ⟨j, hj, by simp⟩, by simp, by simpa using hji.symm⟩

theorem hsplit_subDisjsOfCard [DecidableEq ι] {m : ℕ} (hm : 0 < m) (hmI : m < I.card) :
    ∀ i ∈ I, ∀ j ∈ I, j ≠ i →
      ∃ S ⊆ I, (⋃ k ∈ S, p k) ∈ subDisjsOfCard I p m ∧ j ∈ S ∧ i ∉ S := by
  intro i hi j hj hji
  obtain ⟨S', hS', hcard⟩ := Finset.exists_subset_card_eq (s := (I.erase i).erase j) (n := m - 1)
    (by rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hji, hj⟩), Finset.card_erase_of_mem hi]
        omega)
  refine ⟨insert j S', ?_, Or.inr ⟨insert j S', ?_, ?_, rfl⟩, Finset.mem_insert_self _ _, ?_⟩
  · exact Finset.insert_subset hj
      ((hS'.trans (Finset.erase_subset _ _)).trans (Finset.erase_subset _ _))
  · exact Finset.insert_subset hj
      ((hS'.trans (Finset.erase_subset _ _)).trans (Finset.erase_subset _ _))
  · rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.1 (hS' h)).1 rfl), hcard]; omega
  · intro h
    rcases Finset.mem_insert.1 h with rfl | h
    · exact hji rfl
    · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (hS' h)).2).1 rfl

theorem forall_card_eq_exists_mem_iff [DecidableEq ι] {T : Finset ι} (hT : T ⊆ I) {m : ℕ} :
    (∀ S ⊆ I, S.card = m → ∃ i ∈ S, i ∈ T) ↔ I.card < m + T.card := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (s := I \ T) (n := m)
      (by rw [Finset.card_sdiff_of_subset hT]; omega)
    obtain ⟨i, hi, hiT⟩ := h S (hS.trans Finset.sdiff_subset) hcard
    exact (Finset.mem_sdiff.1 (hS hi)).2 hiT
  · intro h S hS hcard
    by_contra hnone
    push Not at hnone
    have : S ⊆ I \ T := fun i hi ↦ Finset.mem_sdiff.2 ⟨hS hi, hnone i hi⟩
    have h₁ := Finset.card_le_card this
    have h₂ := Finset.card_le_card hT
    rw [Finset.card_sdiff_of_subset hT, hcard] at h₁
    omega

theorem subDisjsOfCard_card : subDisjsOfCard I p I.card = {⋃ i ∈ I, p i} := by
  ext q
  simp only [subDisjsOfCard, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    or_iff_left_iff_imp]
  rintro ⟨S, hS, hcard, rfl⟩
  rw [Finset.eq_of_subset_of_card_le hS hcard.ge]

section Count

variable [∀ w i, Decidable (w ∈ p i)]

variable (I p) in
/-- The number of disjuncts true at `w`. -/
def trueCount (w : World) : ℕ := (I.filter fun i ↦ w ∈ p i).card

variable (I p) in
/-- At least `k` of the disjuncts are true. -/
def atLeastTrue (k : ℕ) : Set World := {w | k ≤ trueCount I p w}

@[simp] theorem mem_atLeastTrue {k : ℕ} {w : World} :
    w ∈ atLeastTrue I p k ↔ k ≤ trueCount I p w := Iff.rfl

theorem trueCount_le_card (w : World) : trueCount I p w ≤ I.card := Finset.card_filter_le _ _

theorem trueCount_pos {w : World} : 0 < trueCount I p w ↔ w ∈ ⋃ i ∈ I, p i := by
  simp [trueCount, Finset.card_pos, Finset.filter_nonempty_iff]

theorem trueCount_eq_card {w : World} : trueCount I p w = I.card ↔ w ∈ ⋂ i ∈ I, p i := by
  simp [trueCount, Finset.card_filter_eq_iff]

theorem atLeastTrue_antitone : Antitone (atLeastTrue I p) := fun _ _ hkl _ hw ↦ hkl.trans hw

theorem atLeastTrue_one : atLeastTrue I p 1 = ⋃ i ∈ I, p i :=
  Set.ext fun _ ↦ trueCount_pos

theorem atLeastTrue_card : atLeastTrue I p I.card = ⋂ i ∈ I, p i :=
  Set.ext fun w ↦ ⟨fun h ↦ trueCount_eq_card.1 (le_antisymm (trueCount_le_card w) h),
    fun h ↦ (trueCount_eq_card.2 h).ge⟩

end Count

end Exhaustification
