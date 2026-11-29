module

public import Linglib.Semantics.Exhaustification.InnocentInclusion
public import Linglib.Semantics.Exhaustification.Family

/-!
# Exhaustifying a disjunction against its closure under disjunction

For a finite family of propositions, the disjuncts, this file computes the exhaustification of a
disjunction of some of them against alternatives drawn from the closure of the disjuncts under
disjunction, which holds the disjunctions over nonempty sets of disjuncts and no conjunctions.
When the disjuncts are separated, nothing is innocently excludable, since a world verifying a
single disjunct is minimal, and every alternative is innocently includable. The disjunction over
all the disjuncts then strengthens to their conjunction, and against the disjunctions of a fixed
size `m` to the proposition that at least `|I| + 1 - m` disjuncts hold. A disjunction over some of
the disjuncts strengthens to its minterm, affirming its own disjuncts and denying the others.

## Main results

* `Exhaustification.exhII_supClosure`, `Exhaustification.exhII_image`: against the closure under
  disjunction, or against the disjuncts alone, a disjunction of separated disjuncts strengthens
  to their conjunction.
* `Exhaustification.exhII_subDisjsOfCard`: against the disjunctions of `m` disjuncts it
  strengthens to at least `|I| + 1 - m` of them holding.
* `Exhaustification.exhII_supClosure_biUnion`: a disjunction over some of the disjuncts
  strengthens to its minterm.
* `Exhaustification.mem_IE_supClosure_biUnion_iff`: a disjunction is innocently excludable
  against another exactly when the two share no disjunct.
* `Exhaustification.iInter_subset_exhII_iff`: for alternatives within the closure, the
  conjunction of the disjuncts entails the exhaustification exactly when nothing is innocently
  excludable.
* `Exhaustification.exhIE_image_biInter`: the conjunction of some members of a family,
  exhaustified against the family, is their minterm.
* `Exhaustification.mem_IE_iInter_of_insert`: once the conjunction of the disjuncts is added to
  the alternatives, it is innocently excludable.

## References

* [bar-lev-2021]
* [bar-lev-fox-2020]
-/

@[expose] public section

namespace Exhaustification

variable {World ι : Type*} {I : Finset ι} {p : ι → Set World}

/-- Under negation every negated disjunction is entailed by the negated prejacent, so
exhaustification over any of them is vacuous. -/
theorem exhII_compl_biUnion {C : Set (Set World)} (hC : C ⊆ compl '' supClosure (p '' I))
    (hsat : (⋃ i ∈ I, p i)ᶜ.Nonempty) : exhᴵᴱ⁺ᴵᴵ C (⋃ i ∈ I, p i)ᶜ = (⋃ i ∈ I, p i)ᶜ := by
  refine exhII_eq_self_of_forall_subset (fun q hq ↦ ?_) hsat
  obtain ⟨_, hq', rfl⟩ := hC hq
  exact Set.compl_subset_compl.2 (subset_biUnion_of_mem_supClosure hq')

section Family

variable {A : Set (Set World)}

theorem isMinimal_of_single {i : ι} (hi : i ∈ I) {w : World}
    (hA : ∀ q ∈ A, w ∈ q → ∃ S ⊆ I, q = ⋃ j ∈ S, p j)
    (hsplit : ∀ j ∈ I, j ≠ i → ∃ S ⊆ I, (⋃ k ∈ S, p k) ∈ A ∧ j ∈ S ∧ i ∉ S)
    (hw : ∀ j ∈ I, w ∈ p j ↔ j = i) : w ∈ exhᵐʷ A (⋃ j ∈ I, p j) := by
  refine ⟨Set.mem_biUnion hi ((hw i hi).2 rfl), fun v hv hle ↦ ?_⟩
  obtain ⟨j, hj, hvj⟩ := Set.mem_iUnion₂.1 hv
  by_cases hji : j = i
  · subst hji
    refine fun q ⟨hq, hwq⟩ ↦ ⟨hq, ?_⟩
    obtain ⟨S, hS, rfl⟩ := hA q hq hwq
    obtain ⟨k, hk, hwk⟩ := Set.mem_iUnion₂.1 hwq
    exact Set.mem_biUnion hk (((hw k (hS hk)).1 hwk) ▸ hvj)
  · obtain ⟨S, hS, hSA, hjS, hiS⟩ := hsplit j hj hji
    obtain ⟨k, hk, hwk⟩ := Set.mem_iUnion₂.1 (hle ⟨hSA, Set.mem_biUnion hjS hvj⟩).2
    exact (hiS (((hw k (hS hk)).1 hwk) ▸ hk)).elim

section NoExclusion

variable (hA : A ⊆ supClosure (p '' I)) (hI : I.Nonempty) (hall : ∃ w, ∀ i ∈ I, w ∈ p i)
include hA hI hall

theorem cell_nonempty_of_forall_notMem_IE
    (hIE : ∀ q, ¬ q ∈ IE A (⋃ i ∈ I, p i)) : (cell A (⋃ i ∈ I, p i)).Nonempty :=
  let ⟨w, hw⟩ := hall
  let ⟨i, hi⟩ := hI
  ⟨w, Set.mem_biUnion hi (hw i hi), fun q hq ↦ absurd hq (hIE q),
    fun _ hr _ ↦ mem_of_mem_supClosure_image hw (hA hr)⟩

/-- When no alternative among the disjunctions is innocently excludable, exhaustification
asserts them all. -/
theorem exhII_eq_inter_sInter (hIE : ∀ q, ¬ q ∈ IE A (⋃ i ∈ I, p i)) :
    exhᴵᴱ⁺ᴵᴵ A (⋃ i ∈ I, p i) = (⋃ i ∈ I, p i) ∩ ⋂₀ A := by
  rw [exhII_eq_cell_of_cell_nonempty _ _
    (cell_nonempty_of_forall_notMem_IE hA hI hall hIE)]
  ext w
  exact and_congr_right fun _ ↦ ⟨fun h ↦ Set.mem_sInter.2 fun r hr ↦ h.2 r hr (hIE r),
    fun h ↦ ⟨fun q hq ↦ absurd hq (hIE q), fun r hr _ ↦ Set.mem_sInter.1 h r hr⟩⟩

/-- Exhaustifying over some of the disjunctions is entailed by the conjunction of the disjuncts
exactly when none of them is innocently excludable. -/
theorem iInter_subset_exhII_iff :
    ⋂ i ∈ I, p i ⊆ exhᴵᴱ⁺ᴵᴵ A (⋃ i ∈ I, p i) ↔
      ∀ q, ¬ q ∈ IE A (⋃ i ∈ I, p i) := by
  refine ⟨fun h q hq ↦ ?_, fun hIE ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hall
    exact (h (Set.mem_iInter₂.2 hw)).2.1 q hq (mem_of_mem_supClosure_image hw (hA hq.1))
  · rw [exhII_eq_inter_sInter hA hI hall hIE]
    obtain ⟨i, hi⟩ := hI
    exact fun w hw ↦ ⟨Set.mem_biUnion hi (Set.mem_iInter₂.1 hw i hi), Set.mem_sInter.2 fun r hr ↦
      mem_of_mem_supClosure_image (fun i hi ↦ Set.mem_iInter₂.1 hw i hi) (hA hr)⟩

end NoExclusion

variable (hA : A ⊆ supClosure (p '' I))
  (hsplit : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → ∃ S ⊆ I, (⋃ k ∈ S, p k) ∈ A ∧ j ∈ S ∧ i ∉ S)
  (hsep : ∀ i ∈ I, ∃ w, ∀ j ∈ I, w ∈ p j ↔ j = i)
include hA hsplit hsep

theorem notMem_IE_of_subset_supClosure (q : Set World) :
    ¬ q ∈ IE A (⋃ i ∈ I, p i) := by
  intro hq
  obtain ⟨S, ⟨i, hi⟩, hS, rfl⟩ := Set.mem_supClosure_image.1 (hA hq.1)
  obtain ⟨w, hw⟩ := hsep i (hS hi)
  exact (mem_IE_iff_exhMW_subset_compl A _ _ hq.1).1 hq
    (isMinimal_of_single (hS hi) (fun q hq _ ↦
      let ⟨S, _, hS, h⟩ := Set.mem_supClosure_image.1 (hA hq); ⟨S, hS, h.symm⟩)
      (hsplit i (hS hi)) hw)
    (Set.mem_biUnion hi ((hw i (hS hi)).2 rfl))

theorem cell_nonempty_of_subset_supClosure (hI : I.Nonempty) (hall : ∃ w, ∀ i ∈ I, w ∈ p i) :
    (cell A (⋃ i ∈ I, p i)).Nonempty :=
  cell_nonempty_of_forall_notMem_IE hA hI hall
    (notMem_IE_of_subset_supClosure hA hsplit hsep)

theorem mem_II_iff_of_subset_supClosure (hI : I.Nonempty)
    (hall : ∃ w, ∀ i ∈ I, w ∈ p i) {q : Set World} :
    q ∈ II A (⋃ i ∈ I, p i) ↔ q ∈ A := by
  rw [mem_II_iff_of_cell_nonempty
    (cell_nonempty_of_subset_supClosure hA hsplit hsep hI hall)]
  exact and_iff_left (notMem_IE_of_subset_supClosure hA hsplit hsep q)

end Family

/-- Two sets of sub-disjunctions that each make nothing innocently excludable make nothing
innocently excludable together. -/
theorem notMem_IE_union {A B : Set (Set World)}
    (hsep : ∀ i ∈ I, ∃ w, ∀ j ∈ I, w ∈ p j ↔ j = i) (hA : A ⊆ supClosure (p '' I))
    (hB : B ⊆ supClosure (p '' I)) (hIEA : ∀ q, ¬ q ∈ IE A (⋃ i ∈ I, p i))
    (hIEB : ∀ q, ¬ q ∈ IE B (⋃ i ∈ I, p i)) (q : Set World) :
    ¬ q ∈ IE (A ∪ B) (⋃ i ∈ I, p i) := by
  have key : ∀ {A B : Set (Set World)}, A ⊆ supClosure (p '' I) → B ⊆ supClosure (p '' I) →
      (∀ q, ¬ q ∈ IE A (⋃ i ∈ I, p i)) → q ∈ A →
      ¬ q ∈ IE (A ∪ B) (⋃ i ∈ I, p i) := by
    intro A B hA hB hIEA hqA hq
    have hfin : (A ∪ B).Finite :=
      (I.finite_toSet.image p).supClosure.subset (Set.union_subset hA hB)
    have hmw := (mem_IE_iff_exhMW_subset_compl (A ∪ B) _ q hq.1).1 hq
    have hnot := hIEA q
    rw [mem_IE_iff_exhMW_subset_compl A _ q hqA, Set.not_subset] at hnot
    obtain ⟨u₁, hu₁, hu₁q⟩ := hnot
    obtain ⟨S, -, hS, rfl⟩ := Set.mem_supClosure_image.1 (hA hqA)
    obtain ⟨i, hi, hu₁i⟩ := Set.mem_iUnion₂.1 (not_not.1 hu₁q)
    obtain ⟨w, hw⟩ := hsep i (hS hi)
    obtain ⟨u, hu, huw⟩ := exists_mem_exhMW_le hfin
      (Set.mem_biUnion (hS hi) ((hw i (hS hi)).2 rfl) : w ∈ ⋃ i ∈ I, p i)
    refine hmw hu (hu₁.2 hu.1 (fun r ⟨hr, hur⟩ ↦ ⟨hr, ?_⟩) ⟨hqA, not_not.1 hu₁q⟩).2
    obtain ⟨T, -, hT, rfl⟩ := Set.mem_supClosure_image.1 (hA hr)
    obtain ⟨k, hk, hwk⟩ := Set.mem_iUnion₂.1 (trueAlternatives_subset_iff.1 huw _ (Or.inl hr) hur)
    exact Set.mem_biUnion hk ((hw k (hT hk)).1 hwk ▸ hu₁i)
  intro hq
  rcases hq.1 with hqA | hqB
  · exact key hA hB hIEA hqA hq
  · exact key hB hA hIEB hqB (Set.union_comm A B ▸ hq)

section Minterm

variable {S T : Finset ι} {w : World}

/-- Exhaustified against the family, the conjunction of the members of `T` holds where exactly
they do, its minterm, when some world is in it. -/
theorem exh_image_biInter (hT : T ⊆ I) (h : (minterm I p T).Nonempty) :
    exh (p '' I) (⋂ i ∈ T, p i) = minterm I p T := by
  obtain ⟨v, hv⟩ := h
  ext w
  rw [mem_exh_image_iff, mem_minterm, Set.mem_iInter₂]
  refine ⟨fun ⟨hw, hex⟩ i hi ↦ ⟨fun hwi ↦ (hv i hi).1 (hex i hi hwi
      (Set.mem_iInter₂.2 fun j hj ↦ (hv j (hT hj)).2 hj)), hw i⟩,
    fun hw ↦ ⟨fun i hi ↦ (hw i (hT hi)).2 hi,
      fun i hi hwi _ hu ↦ Set.mem_iInter₂.1 hu i ((hw i hi).1 hwi)⟩⟩

/-- Innocent exclusion gives the minterm too, since plain exhaustification is consistent. -/
theorem exhIE_image_biInter (hT : T ⊆ I) (h : (minterm I p T).Nonempty) :
    exhᴵᴱ (p '' I) (⋂ i ∈ T, p i) = minterm I p T := by
  have he := exh_image_biInter hT h
  rw [exhIE_eq_exh_of_nonempty _ _ (he ▸ h), he]

theorem IsIndependentFamily.exhIE_image_biInter (h : IsIndependentFamily I p) (hT : T ⊆ I) :
    exhᴵᴱ (p '' I) (⋂ i ∈ T, p i) = minterm I p T :=
  Exhaustification.exhIE_image_biInter hT (h T hT)

end Minterm

/-- A disjunction is innocently excludable against a sub-disjunction of separated disjuncts
exactly when the two share no disjunct. -/
theorem mem_IE_supClosure_biUnion_iff {T : Finset ι} (hTI : T ⊆ I)
    (hsingle : ∀ i ∈ T, ∃ w, ∀ j ∈ I, w ∈ p j ↔ j = i) {S : Finset ι} (hS : S ⊆ I)
    (hSne : S.Nonempty) :
    (⋃ i ∈ S, p i) ∈ IE (supClosure (p '' I)) (⋃ i ∈ T, p i) ↔ Disjoint S T := by
  have hmem (R : Finset ι) (hR : R ⊆ I) (hne : R.Nonempty) : ⋃ i ∈ R, p i ∈ supClosure (p '' I) :=
    Set.mem_supClosure_image.2 ⟨R, hne, hR, rfl⟩
  rw [mem_IE_iff_exhMW_subset_compl _ _ _ (hmem S hS hSne), Finset.disjoint_left]
  refine ⟨fun h i hiS hiT ↦ ?_, fun h u hu huq ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hsingle i hiT
    refine h ⟨Set.mem_biUnion hiT ((hw i (hTI hiT)).2 rfl), fun v hv hle q ⟨hq, hwq⟩ ↦ ⟨hq, ?_⟩⟩
      (Set.mem_biUnion hiS ((hw i (hTI hiT)).2 rfl))
    obtain ⟨k, hk, hvk⟩ := Set.mem_iUnion₂.1 hv
    have hki : k = i := (hw k (hTI hk)).1 <| by
      simpa using (hle ⟨hmem {k} (by simpa using hTI hk) (by simp), by simpa using hvk⟩).2
    obtain ⟨R, -, hR, rfl⟩ := Set.mem_supClosure_image.1 hq
    obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.1 hwq
    exact Set.mem_biUnion hj ((hw j (hR hj)).1 hwj ▸ hki ▸ hvk)
  · obtain ⟨j, hj, huj⟩ := Set.mem_iUnion₂.1 huq
    obtain ⟨i, hi, hui⟩ := Set.mem_iUnion₂.1 hu.1
    obtain ⟨w, hw⟩ := hsingle i hi
    have hle := hu.2 (Set.mem_biUnion hi ((hw i (hTI hi)).2 rfl) : w ∈ ⋃ i ∈ T, p i)
      fun q ⟨hq, hwq⟩ ↦ ⟨hq, by
        obtain ⟨R, -, hR, rfl⟩ := Set.mem_supClosure_image.1 hq
        obtain ⟨k, hk, hwk⟩ := Set.mem_iUnion₂.1 hwq
        exact Set.mem_biUnion hk ((hw k (hR hk)).1 hwk ▸ hui)⟩
    have : w ∈ p j := by
      simpa using (hle ⟨hmem {j} (by simpa using hS hj) (by simp), by simpa using huj⟩).2
    exact h hj ((hw j (hS hj)).1 this ▸ hi)

/-- Exhaustifying a sub-disjunction over the closure of all the disjuncts under disjunction
affirms its disjuncts and denies the others. -/
theorem exhII_supClosure_biUnion {T : Finset ι} (hTI : T ⊆ I) (hne : T.Nonempty)
    (hsingle : ∀ i ∈ T, ∃ w, ∀ j ∈ I, w ∈ p j ↔ j = i) (hT : (minterm I p T).Nonempty) :
    exhᴵᴱ⁺ᴵᴵ (supClosure (p '' I)) (⋃ i ∈ T, p i) = minterm I p T := by
  have hcell : cell (supClosure (p '' I)) (⋃ i ∈ T, p i) = minterm I p T := by
    ext w
    refine ⟨fun ⟨_, hIE, hII⟩ i hi ↦ ⟨fun hwi ↦ ?_, fun hiT ↦ ?_⟩, fun hw ↦ ⟨?_, ?_, ?_⟩⟩
    · by_contra hiT
      refine hIE _ ((mem_IE_supClosure_biUnion_iff hTI hsingle (S := {i})
        (by simpa using hi) (by simp)).2 (by simpa using hiT)) (by simpa using hwi)
    · have := hII (⋃ j ∈ ({i} : Finset ι), p j)
        (Set.mem_supClosure_image.2 ⟨{i}, by simp, by simpa using hi, rfl⟩) fun h ↦ by
          have := (mem_IE_supClosure_biUnion_iff hTI hsingle (S := {i})
            (by simpa using hi) (by simp)).1 h
          simp_all
      simpa using this
    · obtain ⟨i, hi⟩ := hne
      exact Set.mem_biUnion hi ((hw i (hTI hi)).2 hi)
    · intro q hq hwq
      obtain ⟨S, hSne, hS, rfl⟩ := Set.mem_supClosure_image.1 hq.1
      obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.1 hwq
      exact Finset.disjoint_left.1
        ((mem_IE_supClosure_biUnion_iff hTI hsingle hS hSne).1 hq) hj
        ((hw j (hS hj)).1 hwj)
    · intro r hr hnr
      obtain ⟨S, hSne, hS, rfl⟩ := Set.mem_supClosure_image.1 hr
      rw [mem_IE_supClosure_biUnion_iff hTI hsingle hS hSne,
        Finset.not_disjoint_iff] at hnr
      obtain ⟨j, hjS, hjT⟩ := hnr
      exact Set.mem_biUnion hjS ((hw j (hS hjS)).2 hjT)
  rw [exhII_eq_cell_of_cell_nonempty _ _ (hcell ▸ hT), hcell]

/-- In an independent family, exhaustifying a sub-disjunction over the closure of all the disjuncts
under disjunction gives its minterm. -/
theorem IsIndependentFamily.exhII_supClosure_biUnion (h : IsIndependentFamily I p)
    {T : Finset ι} (hTI : T ⊆ I) (hne : T.Nonempty) :
    exhᴵᴱ⁺ᴵᴵ (supClosure (p '' I)) (⋃ i ∈ T, p i) = minterm I p T :=
  Exhaustification.exhII_supClosure_biUnion hTI hne
    (fun i hi ↦ (h {i} (by simpa using hTI hi)).imp fun _ hw j hj ↦ (hw j hj).trans (by simp))
    (h T hTI)

/-- Exhaustifying a disjunction of separated disjuncts over its closure under disjunction gives
their conjunction. -/
theorem exhII_supClosure (h : Separating I p) (hI : I.Nonempty) :
    exhᴵᴱ⁺ᴵᴵ (supClosure (p '' I)) (⋃ i ∈ I, p i) = ⋂ i ∈ I, p i := by
  obtain ⟨w, hw⟩ := h.all
  rw [exhII_supClosure_biUnion subset_rfl hI h.single ⟨w, fun i hi ↦ iff_of_true (hw i hi) hi⟩,
    minterm_self]

/-- Against its disjuncts alone, a disjunction of separated disjuncts has nothing innocently
excludable. -/
theorem exhIE_image (hsep : ∀ i ∈ I, ∃ w, ∀ j ∈ I, w ∈ p j ↔ j = i) :
    exhᴵᴱ (p '' ↑I) (⋃ i ∈ I, p i) = ⋃ i ∈ I, p i :=
  Set.Subset.antisymm (exhIE_subset _ _) fun _ hw ↦ ⟨hw, fun q hq ↦ absurd hq
    (notMem_IE_of_subset_supClosure subset_supClosure hsplit_image hsep q)⟩

/-- Exhaustifying a disjunction of separated disjuncts against the disjuncts alone gives their
conjunction. -/
theorem exhII_image (h : Separating I p) (hI : I.Nonempty) :
    exhᴵᴱ⁺ᴵᴵ (p '' ↑I) (⋃ i ∈ I, p i) = ⋂ i ∈ I, p i := by
  obtain ⟨i, hi⟩ := hI
  rw [exhII_eq_inter_sInter subset_supClosure ⟨i, hi⟩ h.all
      (notMem_IE_of_subset_supClosure subset_supClosure hsplit_image h.single),
    Set.sInter_image]
  simp only [Finset.mem_coe]
  exact Set.inter_eq_right.2 fun w hw ↦ Set.mem_biUnion hi (Set.mem_iInter₂.1 hw i hi)

section Count

variable [∀ w i, Decidable (w ∈ p i)]

/-- Exhaustifying over the disjunctions of `m` disjuncts gives "at least `|I| + 1 - m` of them
hold". -/
theorem exhII_subDisjsOfCard [DecidableEq ι] (h : Separating I p) {m : ℕ} (hm : 0 < m)
    (hmI : m ≤ I.card) :
    exhᴵᴱ⁺ᴵᴵ (subDisjsOfCard I p m) (⋃ i ∈ I, p i) = atLeastTrue I p (I.card + 1 - m) := by
  obtain ⟨hsep, hall⟩ := h
  suffices key : exhᴵᴱ⁺ᴵᴵ (subDisjsOfCard I p m) (⋃ i ∈ I, p i) =
      {w | I.card < m + (I.filter fun i ↦ w ∈ p i).card} by
    rw [key]
    ext w
    change I.card < m + trueCount I p w ↔ I.card + 1 - m ≤ trueCount I p w
    omega
  have hI : I.Nonempty := Finset.card_pos.1 (by omega)
  rcases hmI.lt_or_eq with hmI | rfl
  swap
  · have hsat : (⋃ i ∈ I, p i).Nonempty :=
      let ⟨w, hw⟩ := hall; let ⟨i, hi⟩ := hI; ⟨w, Set.mem_biUnion hi (hw i hi)⟩
    rw [subDisjsOfCard_card, exhII_singleton hsat]
    ext w
    constructor
    · intro h
      obtain ⟨i, hi, hw⟩ := Set.mem_iUnion₂.1 h
      have := Finset.card_pos.2
        (⟨i, Finset.mem_filter.2 ⟨hi, hw⟩⟩ : (I.filter fun i ↦ w ∈ p i).Nonempty)
      show I.card < I.card + _
      omega
    · intro h
      have h' : I.card < I.card + (I.filter fun i ↦ w ∈ p i).card := h
      have hpos : 0 < (I.filter fun i ↦ w ∈ p i).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
      exact Set.mem_biUnion (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
  rw [exhII_eq_inter_sInter (subDisjsOfCard_subset_supClosure hI hm) hI hall
    (notMem_IE_of_subset_supClosure (subDisjsOfCard_subset_supClosure hI hm)
      (hsplit_subDisjsOfCard hm hmI) hsep)]
  ext w
  simp only [Set.mem_inter_iff, Set.mem_sInter, Set.mem_ofPred_eq]
  rw [← forall_card_eq_exists_mem_iff (Finset.filter_subset _ _)]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩ S hS hcard
    obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 (h _ (Or.inr ⟨S, hS, hcard, rfl⟩))
    exact ⟨i, hi, hS hi, hwi⟩
  · intro h
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (s := I) (n := m) hmI.le
    obtain ⟨i, hi, hiI, hwi⟩ := h S hS hcard
    refine ⟨Set.mem_biUnion hiI hwi, ?_⟩
    rintro r (rfl | ⟨S', hS', hcard', rfl⟩)
    · exact Set.mem_biUnion hiI hwi
    · obtain ⟨j, hj, _, hwj⟩ := h S' hS' hcard'
      exact Set.mem_biUnion hj hwj

end Count

/-- Once the conjunction of the disjuncts joins their closure under disjunction, it is innocently
excludable. -/
theorem mem_IE_iInter_of_insert (hsep : ∀ i ∈ I, ∃ w, ∀ j ∈ I, w ∈ p j ↔ j = i)
    (h2 : 2 ≤ I.card) :
    (⋂ i ∈ I, p i) ∈ IE (insert (⋂ i ∈ I, p i) (supClosure (p '' I))) (⋃ i ∈ I, p i) := by
  refine (mem_IE_iff_exhMW_subset_compl _ _ _ (Set.mem_insert _ _)).2 ?_
  intro w ⟨hw, hmin⟩
  obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 hw
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) i
  intro hall
  simp only [Set.mem_iInter] at hall
  obtain ⟨v, hv⟩ := hsep i hi
  have hle := hmin (Set.mem_biUnion hi ((hv i hi).2 rfl)) fun q ⟨hq, hvq⟩ ↦ ⟨hq, ?_⟩
  · exact hji ((hv j hj).1
      (hle ⟨Or.inr (subset_supClosure (Set.mem_image_of_mem p hj)), hall j hj⟩).2)
  rcases hq with rfl | hq
  · exact absurd (Set.mem_iInter₂.1 hvq j hj) (by rw [hv j hj]; exact hji)
  · obtain ⟨S, -, hS, rfl⟩ := Set.mem_supClosure_image.1 hq
    obtain ⟨k, hk, hvk⟩ := Set.mem_iUnion₂.1 hvq
    exact Set.mem_biUnion hk (((hv k (hS hk)).1 hvk) ▸ hwi)

end Exhaustification
