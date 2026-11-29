module

public import Linglib.Semantics.Exhaustification.Basic
public import Linglib.Core.Order.SupClosed
public import Mathlib.Basic.Rel
public import Studies.Haspelmath1997
public import Linglib.Data.Examples.Chierchia2006
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FinCases

/-!
# Chierchia (2006): Broaden your views

Chierchia treats every polarity-sensitive item as an existential over domain alternatives,
Kadmon and Landman's domain widening, enriched by an operation that factors the alternatives into
meaning and frozen by an operator σ. Large alternatives trigger the even-like `evenEnrich`, which
[contradicts a positive existential](##evenEnrich_disj_eq_empty) and so confines the pure
negative-polarity items to negative contexts. Alternatives of every size trigger the antiexhaustive
`antiExh`. Those items differ in whether σ presupposes proper strengthening and in
a uniqueness implicature from indefinite morphology, after Kratzer and Shimoyama, which [clashes
with free choice](##antiExh_exactlyOne_eq_empty) in an episodic sentence but under a necessity
modal [makes every member an option](##antiExh_core_exactlyOne_inter_dom). Over the paper's
environments the lexicon [predicts every judged reading](##judgedReadings_predicted) and [every
sentence judged as a whole](##judgedSentences_predicted).

## Implementation notes

* Propositions are sets of worlds, and "stronger relative to the common ground" is entailment. A
  domain is a finite set of possible witnesses, the alternatives are the existentials over its
  nonempty subdomains, and the large ones are taken to be the proper ones. A formula is a function
  from domains to propositions.
* A scalar item's uniqueness implicature is added where it strengthens, by the paper's selection of
  the strongest enriched meaning, which yields its `some_D` reading under negation.
* σ and the recursion of the appendix are not represented: a reading is a logical form placing σ
  among the environment's operators. The future and the imperative are treated as necessity modals
  and the generic as a positive context without an actuality condition, since the paper computes
  none of them in detail. Subtrigging enters as a domain anchored to the actual individuals.
* Under a necessity modal the enrichment of a universal item is computed exactly: besides a
  witness at every accessible world it requires either that every member be a witness at every
  accessible world or that each member be the only witness at some accessible world, where the
  paper's paraphrase (93d) has each member a witness at some accessible world.
* A reading the paper marks `??` or worse is predicted excluded and one marked at most `?`
  available, so its milder dispreferences are not derived. Rows rescued by a covert modal or
  explained by intervention carry a `device` feature and are set aside.

## TODO

* The intervention effect, a DP between σ and the item, is a syntactic stipulation in the paper
  and is not formalized.
* The paper excludes the scoped-out logical form without subtrigging only "by whatever rules out
  *I read any book*"; an actualistic scope that presupposes rather than entails actuality would
  derive it.

## References

* [chierchia-2006]
* [kadmon-landman-1993]
* [kratzer-shimoyama-2002]
* [haspelmath-1997]
-/

@[expose] public section

namespace Chierchia2006

open Exhaustification Indefinite Examples

/-! ### The lexicon of polarity-sensitive items, (94) -/

/-- An item activates as alternatives either the large subdomains, (46), or every subdomain that
stands a chance, (56) and (61b). -/
inductive DomainAlternatives where
  | max
  | min
  deriving DecidableEq, Repr

/-- The implicature-freezing operator σ comes plain or strong; the strong one presupposes that
the enrichment properly strengthens what it freezes, (72). -/
inductive Freezer where
  | plain
  | strong
  deriving DecidableEq, Repr

/-- A polarity-sensitive item in (94) is fixed by the size of its domain alternatives, whether
indefinite morphology adds scalar alternatives, (78), and the freezing operator it selects. -/
structure Profile where
  alternatives : DomainAlternatives
  scalar : Bool
  freezer : Freezer
  deriving DecidableEq, Repr

/-- The pure negative-polarity items *mai*, *ever* and *alcuno* are σ[D-MAX]. -/
def pureNPI : Profile := ⟨.max, false, .plain⟩

/-- *Any* is σ[D-MIN], a negative-polarity item under negation and a universal free-choice item
elsewhere. -/
def npiFci : Profile := ⟨.min, false, .plain⟩

/-- The pure universal free-choice items *qualsiasi* and *qualunque* select the strong σ over MIN
alternatives. -/
def pureFci : Profile := ⟨.min, false, .strong⟩

/-- German *irgendein* is σ[MIN, SCAL], an existential free-choice item with negative-polarity
uses. -/
def existentialNpiFci : Profile := ⟨.min, true, .plain⟩

/-- Italian *uno N qualsiasi* selects the strong σ over MIN alternatives and carries scalar
alternatives. -/
def existentialPureFci : Profile := ⟨.min, true, .strong⟩

variable {W E : Type*}

/-! ### Even-like enrichment of large alternatives, §4 -/

section Even

/-- Even-like enrichment `E`, (50a) and (108b), keeps the prejacent where it is at least as strong
as every alternative. -/
def evenEnrich (C : Set (Set W)) (p : Set W) : Set W := {w | w ∈ p ∧ ∀ q ∈ C, p ⊆ q}

theorem evenEnrich_subset (C : Set (Set W)) (p : Set W) : evenEnrich C p ⊆ p := fun _ h ↦ h.1

theorem evenEnrich_eq_or_eq_empty (C : Set (Set W)) (p : Set W) :
    evenEnrich C p = p ∨ evenEnrich C p = ∅ := by
  by_cases h : ∀ q ∈ C, p ⊆ q
  · exact .inl (Set.ext fun w ↦ ⟨fun hw ↦ hw.1, fun hw ↦ ⟨hw, h⟩⟩)
  · exact .inr (Set.eq_empty_of_forall_notMem fun _ hw ↦ h hw.2)

theorem evenEnrich_eq_empty_of_not_subset {C : Set (Set W)} {p q : Set W} (hq : q ∈ C)
    (h : ¬ p ⊆ q) : evenEnrich C p = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hw ↦ h (hw.2 q hq)

-- (47), (48)
theorem evenEnrich_disj_eq_empty {D S : Finset E} {P : E → Set W} {C : Set (Set W)}
    (hS : (⋃ x ∈ S, P x) ∈ C) {a : E} {w : W} (ha : a ∈ D) (hPa : w ∈ P a)
    (hSw : ∀ x ∈ S, w ∉ P x) : evenEnrich C (⋃ x ∈ D, P x) = ∅ :=
  evenEnrich_eq_empty_of_not_subset hS fun h ↦
    let ⟨x, hx, hPx⟩ := Set.mem_iUnion₂.1 (h (Set.mem_biUnion ha hPa))
    hSw x hx hPx

-- (49), (53)
theorem evenEnrich_image_antitone_eq {C : Set W → Set W} (hC : Antitone C) {A : Set (Set W)}
    {p : Set W} (hA : ∀ q ∈ A, q ⊆ p) : evenEnrich (C '' A) (C p) = C p :=
  Set.Subset.antisymm (evenEnrich_subset _ _)
    fun _ hw ↦ ⟨hw, by rintro _ ⟨q, hq, rfl⟩; exact hC (hA q hq)⟩

-- footnote 33
theorem eq_empty_of_evenEnrich_ssubset {C : Set (Set W)} {p : Set W}
    (h : evenEnrich C p ⊂ p) : evenEnrich C p = ∅ :=
  (evenEnrich_eq_or_eq_empty C p).resolve_left fun heq ↦ ssubset_irrefl p (by rwa [heq] at h)

end Even

/-! ### Antiexhaustive enrichment, §5 and (108c) -/

section Antiexhaustive

variable {F : Finset E → Set W} {D S T : Finset E} {w : W}

/-- The antiexhaustive enrichment `O⁻` of the domain-dependent proposition `F` over the domain
`D`, (108c), holds where `F D` holds and `F` holds of no nonempty subdomain without holding of
every nonempty subdomain disjoint from it. -/
def antiExh (F : Finset E → Set W) (D : Finset E) : Set W :=
  F D ∩ {w | ∀ S ⊆ D, ∀ T ⊆ D, S.Nonempty → T.Nonempty → Disjoint S T → w ∈ F S → w ∈ F T}

theorem antiExh_subset : antiExh F D ⊆ F D := Set.inter_subset_left

-- (57d), (58), footnote 27: the statement with each strengthened alternative denied
theorem antiExh_eq_inter_forall_notMem_exh
    (hne : ∀ S ⊆ D, ∀ T ⊆ D, S.Nonempty → T.Nonempty → Disjoint S T → ¬ F S ⊆ F T) :
    antiExh F D = F D ∩ {w | ∀ S ⊆ D, ∀ T ⊆ D, S.Nonempty → T.Nonempty → Disjoint S T →
      w ∉ exh {F T} (F S)} := by
  ext w
  refine and_congr_right fun _ ↦ forall₂_congr fun S hS ↦ forall₂_congr fun T hT ↦
    forall₃_congr fun hS' hT' hST ↦ ?_
  rw [exh_singleton_of_not_subset (hne S hS T hT hS' hT' hST), Set.mem_sdiff, not_and, not_not]

theorem mem_sdiff_of_mem_antiExh [DecidableEq E] (h : w ∈ antiExh F D) (hS : S ⊂ D)
    (hS' : S.Nonempty) (hw : w ∈ F S) : w ∈ F (D \ S) :=
  h.2 S hS.subset _ Finset.sdiff_subset hS' (Finset.sdiff_nonempty.2 hS.not_subset)
    Finset.disjoint_sdiff hw

theorem mem_iff_mem_of_mem_antiExh (h : w ∈ antiExh F D) {i j : E} (hi : i ∈ D) (hj : j ∈ D) :
    w ∈ F {i} ↔ w ∈ F {j} := by
  obtain rfl | hij := eq_or_ne i j
  · rfl
  exact ⟨h.2 {i} (by simpa) {j} (by simpa) (by simp) (by simp) (Finset.disjoint_singleton.2 hij),
    h.2 {j} (by simpa) {i} (by simpa) (by simp) (by simp) (Finset.disjoint_singleton.2 hij.symm)⟩

theorem notMem_antiExh_of_singleton {i j : E} (hi : i ∈ D) (hj : j ∈ D) (hwi : w ∈ F {i})
    (hwj : w ∉ F {j}) : w ∉ antiExh F D :=
  fun h ↦ hwj ((mem_iff_mem_of_mem_antiExh h hi hj).1 hwi)

private theorem ssubset_of_disjoint (hS : S ⊆ D) (hS' : S.Nonempty) (hT : T ⊆ D)
    (hST : Disjoint S T) : T ⊂ D :=
  hT.ssubset_of_not_subset fun h ↦
    let ⟨_, hx⟩ := hS'; Finset.disjoint_left.1 hST hx (h (hS hx))

theorem mem_antiExh_iff : w ∈ antiExh F D ↔ w ∈ F D ∧
    ((∀ S ⊂ D, S.Nonempty → w ∈ F S) ∨ ∀ S ⊂ D, S.Nonempty → w ∉ F S) := by
  refine ⟨fun h ↦ ⟨h.1, or_iff_not_imp_right.2 fun hn T hT hT' ↦ ?_⟩, ?_⟩
  · obtain ⟨S, hS, hS', hwS⟩ : ∃ S ⊂ D, S.Nonempty ∧ w ∈ F S := by simpa using hn
    obtain ⟨b, hb, hbS⟩ := Finset.exists_of_ssubset hS
    obtain ⟨c, hc, hcT⟩ := Finset.exists_of_ssubset hT
    refine h.2 {c} (by simpa) T hT.subset (by simp) hT' (Finset.disjoint_singleton_left.2 hcT)
      ((mem_iff_mem_of_mem_antiExh h hb hc).1 ?_)
    exact h.2 S hS.subset {b} (by simpa) hS' (by simp) (Finset.disjoint_singleton_right.2 hbS) hwS
  · rintro ⟨hD, h | h⟩
    · exact ⟨hD, fun S hS T hT hS' hT' hST _ ↦ h T (ssubset_of_disjoint hS hS' hT hST) hT'⟩
    · exact ⟨hD, fun S hS T hT hS' hT' hST hwS ↦
        absurd hwS (h S (ssubset_of_disjoint hT hT' hS hST.symm) hS')⟩

-- (66)
theorem antiExh_eq_self (h : ∀ T ⊆ D, T.Nonempty → F D ⊆ F T) : antiExh F D = F D :=
  Set.inter_eq_left.2 fun _ hw _ _ T hT _ hT' _ _ ↦ h T hT hT' hw

variable (P : E → Set W)

/-- Antiexhaustive enrichment gives an existential universal force over its domain, (63c)–(63d),
which negation over σ denies, (64). -/
theorem antiExh_biUnion (hD : D.Nonempty) :
    antiExh (fun S ↦ ⋃ a ∈ S, P a) D = ⋂ a ∈ D, P a := by
  refine Set.Subset.antisymm (fun w h ↦ Set.mem_iInter₂.2 fun a ha ↦ ?_) fun w hw ↦ ?_
  · obtain ⟨x, hx, hPx⟩ := Set.mem_iUnion₂.1 h.1
    simpa using (mem_iff_mem_of_mem_antiExh h hx ha).1 (by simpa)
  · obtain ⟨a, ha⟩ := hD
    have h := Set.mem_iInter₂.1 hw
    exact ⟨Set.mem_biUnion ha (h a ha), fun _ _ T hT _ ⟨b, hb⟩ _ _ ↦
      Set.mem_biUnion hb (h b (hT hb))⟩

-- footnote 29
theorem mem_antiExh_biUnion_iff [DecidableEq E] {w : W} :
    w ∈ antiExh (fun S ↦ ⋃ a ∈ S, P a) D ↔ w ∈ ⋃ a ∈ D, P a ∧
      ∀ S ⊂ D, S.Nonempty → w ∈ ⋃ a ∈ S, P a → w ∈ ⋃ a ∈ D \ S, P a := by
  refine ⟨fun h ↦ ⟨h.1, fun S hS hS' ↦ h.2 S hS.subset _ Finset.sdiff_subset hS'
    (Finset.sdiff_nonempty.2 hS.not_subset) Finset.disjoint_sdiff⟩, fun ⟨hw, h⟩ ↦ ?_⟩
  obtain ⟨x, hx, hPx⟩ := Set.mem_iUnion₂.1 hw
  rw [antiExh_biUnion P ⟨x, hx⟩]
  refine Set.mem_iInter₂.2 fun a ha ↦ ?_
  obtain rfl | hxa := eq_or_ne x a
  · exact hPx
  have hxS : x ∈ D.erase a := Finset.mem_erase.2 ⟨hxa, hx⟩
  simpa [Finset.sdiff_erase_self ha] using
    h _ (Finset.erase_ssubset ha) ⟨x, hxS⟩ (Set.mem_biUnion hxS hPx)

-- (63c)
theorem antiExh_biUnion_eq_inter_sInter (hD : D.Nonempty) :
    antiExh (fun S ↦ ⋃ a ∈ S, P a) D = (⋃ a ∈ D, P a) ∩ ⋂₀ supClosure (P '' D) := by
  obtain ⟨a, ha⟩ := hD
  rw [antiExh_biUnion P ⟨a, ha⟩, Set.sInter_supClosure, Set.sInter_image]
  simp only [Finset.mem_coe]
  exact (Set.inter_eq_right.2 fun w hw ↦ Set.mem_biUnion ha (Set.mem_iInter₂.1 hw a ha)).symm

-- (65), (66)
theorem antiExh_eq_of_antitone {C : Set W → Set W} (hC : Antitone C) :
    antiExh (fun S ↦ C (⋃ a ∈ S, P a)) D = C (⋃ a ∈ D, P a) :=
  antiExh_eq_self fun _ hT _ ↦ hC (Set.biUnion_subset_biUnion_left (Finset.coe_subset.2 hT))

-- (72), (70)
theorem not_antiExh_ssubset_of_antitone {C : Set W → Set W} (hC : Antitone C) :
    ¬ antiExh (fun S ↦ C (⋃ a ∈ S, P a)) D ⊂ C (⋃ a ∈ D, P a) := by
  rw [antiExh_eq_of_antitone P hC]
  exact ssubset_irrefl _

-- (71)
theorem antiExh_ssubset {a b : E} {w : W} (ha : a ∈ D) (hb : b ∈ D) (hPa : w ∈ P a)
    (hPb : w ∉ P b) : antiExh (fun S ↦ ⋃ a ∈ S, P a) D ⊂ ⋃ a ∈ D, P a :=
  (Set.ssubset_iff_of_subset antiExh_subset).2 ⟨w, Set.mem_biUnion ha hPa, fun h ↦
    hPb (Set.mem_iInter₂.1 (antiExh_biUnion P ⟨a, ha⟩ ▸ h) b hb)⟩

-- (83), (85)
theorem antiExh_preimage_biUnion (R : SetRel W W) (hD : D.Nonempty) :
    antiExh (fun S ↦ R.preimage (⋃ a ∈ S, P a)) D = ⋂ a ∈ D, R.preimage (P a) := by
  simp only [SetRel.preimage_iUnion]
  exact antiExh_biUnion _ hD

end Antiexhaustive

/-! ### Existential free-choice items, §6 and appendix A4 -/

section Existential

variable (P : E → Set W) {D S : Finset E}

/-- The exhaustified indefinite `exactlyOne P S` of (81b) holds where exactly one member of `S` is
a witness. -/
def exactlyOne (S : Finset E) : Set W := {w | ∃! x, x ∈ S ∧ w ∈ P x}

/-- `atLeastTwo P S` holds where two members of `S` are witnesses, the next row of the scale
in (79c). -/
def atLeastTwo (S : Finset E) : Set W := {w | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ w ∈ P x ∧ w ∈ P y}

-- (81a), (81b)
theorem exh_atLeastTwo_eq_exactlyOne (h : ¬ (⋃ x ∈ S, P x) ⊆ atLeastTwo P S) :
    exh {atLeastTwo P S} (⋃ x ∈ S, P x) = exactlyOne P S := by
  rw [exh_singleton_of_not_subset h]
  ext w
  simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, exactlyOne, atLeastTwo, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, hx, hPx⟩, h2⟩
    exact ⟨x, ⟨hx, hPx⟩, fun y ⟨hy, hPy⟩ ↦ by_contra fun hyx ↦ h2 ⟨y, hy, x, hx, hyx, hPy, hPx⟩⟩
  · rintro ⟨x, ⟨hx, hPx⟩, hu⟩
    exact ⟨⟨x, hx, hPx⟩, fun ⟨y, hy, z, hz, hyz, hPy, hPz⟩ ↦
      hyz ((hu y ⟨hy, hPy⟩).trans (hu z ⟨hz, hPz⟩).symm)⟩

/-- With two possible witnesses, the uniqueness and free-choice implicatures clash, so an episodic
existential free-choice item is contradictory (82). -/
theorem antiExh_exactlyOne_eq_empty (hD : 1 < D.card) : antiExh (exactlyOne P) D = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun w h ↦ ?_
  obtain ⟨x, ⟨hx, hPx⟩, hu⟩ := h.1
  obtain ⟨b, hb, hbx⟩ := Finset.exists_mem_ne hD x
  obtain ⟨y, ⟨hy, hPy⟩, -⟩ := (mem_iff_mem_of_mem_antiExh h hx hb).1
    ⟨x, ⟨Finset.mem_singleton_self x, hPx⟩, fun _ hz ↦ Finset.mem_singleton.1 hz.1⟩
  obtain rfl := Finset.mem_singleton.1 hy
  exact hbx (hu y ⟨hb, hPy⟩)

section Necessity

variable {R : SetRel W W} {w : W}

-- (117c)
theorem notMem_core_exactlyOne (hw : w ∈ R.dom)
    (h : w ∈ antiExh (fun S ↦ R.core (exactlyOne P S)) D) (hS : S ⊂ D) (hS' : S.Nonempty) :
    w ∉ R.core (exactlyOne P S) := by
  classical
  intro hcore
  have hT := h.2 S hS.subset (D \ S) Finset.sdiff_subset hS'
    (Finset.sdiff_nonempty.2 hS.not_subset) Finset.disjoint_sdiff hcore
  obtain ⟨v, hv⟩ := hw
  obtain ⟨x, ⟨hx, hPx⟩, -⟩ := hcore hv
  obtain ⟨y, ⟨hy, hPy⟩, -⟩ := hT hv
  obtain ⟨_, -, hz⟩ := h.1 hv
  obtain ⟨hyD, hyS⟩ := Finset.mem_sdiff.1 hy
  exact hyS ((hz x ⟨hS.subset hx, hPx⟩).trans (hz y ⟨hyD, hPy⟩).symm ▸ hx)

-- (116b), (117d)
theorem antiExh_core_exactlyOne_inter_dom (hD : 1 < D.card) :
    antiExh (fun S ↦ R.core (exactlyOne P S)) D ∩ R.dom =
      R.core (exactlyOne P D) ∩ (⋂ a ∈ D, R.preimage (P a)) ∩ R.dom := by
  classical
  refine Set.Subset.antisymm (fun w ⟨h, hw⟩ ↦ ⟨⟨h.1, Set.mem_iInter₂.2 fun a ha ↦ ?_⟩, hw⟩) ?_
  · have hne : (D.erase a).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega)
    have hnot := notMem_core_exactlyOne P hw h (Finset.erase_ssubset ha) hne
    simp only [SetRel.mem_core, not_forall] at hnot
    obtain ⟨v, hv, hnot⟩ := hnot
    obtain ⟨z, ⟨hz, hPz⟩, hu⟩ := h.1 hv
    by_cases hza : z = a
    · exact ⟨v, hza ▸ hPz, hv⟩
    · exact absurd ⟨z, ⟨Finset.mem_erase.2 ⟨hza, hz⟩, hPz⟩,
        fun y hy ↦ hu y ⟨Finset.mem_of_mem_erase hy.1, hy.2⟩⟩ hnot
  · refine fun w ⟨⟨hall, hposs⟩, hw⟩ ↦ ⟨mem_antiExh_iff.2 ⟨hall, .inr fun S hS _ h ↦ ?_⟩, hw⟩
    obtain ⟨a, ha, haS⟩ := Finset.exists_of_ssubset hS
    obtain ⟨u, hPa, hu⟩ := Set.mem_iInter₂.1 hposs a ha
    obtain ⟨x, ⟨hx, hPx⟩, -⟩ := h hu
    obtain ⟨_, -, huniq⟩ := hall hu
    exact haS ((huniq x ⟨hS.subset hx, hPx⟩).trans (huniq a ⟨ha, hPa⟩).symm ▸ hx)

-- (118)
theorem card_le_one_of_forall_mem_core_exactlyOne (hw : w ∈ R.dom)
    (h : ∀ T ⊆ D, T.Nonempty → w ∈ R.core (exactlyOne P T)) : D.card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
  obtain ⟨v, hv⟩ := hw
  obtain ⟨x, ⟨hx, hPa⟩, -⟩ := h {a} (by simpa) (by simp) hv
  obtain ⟨y, ⟨hy, hPb⟩, -⟩ := h {b} (by simpa) (by simp) hv
  obtain ⟨_, -, hz⟩ := h D le_rfl ⟨a, ha⟩ hv
  rw [Finset.mem_singleton] at hx hy
  subst hx hy
  exact (hz x ⟨ha, hPa⟩).trans (hz y ⟨hb, hPb⟩).symm

end Necessity

-- (84b)
theorem antiExh_preimage_exactlyOne {R : SetRel W W} (hD : 1 < D.card) :
    antiExh (fun S ↦ R.preimage (exactlyOne P S)) D =
      {w | ∀ S ⊆ D, S.Nonempty → w ∈ R.preimage (exactlyOne P S)} := by
  ext w
  rw [mem_antiExh_iff]
  refine ⟨fun ⟨hDw, h⟩ S hS hS' ↦ ?_, fun h ↦ ⟨h D le_rfl (Finset.card_pos.1 (by omega)),
    .inl fun S hS hS' ↦ h S hS.subset hS'⟩⟩
  obtain rfl | hne := eq_or_ne S D
  · exact hDw
  refine h.elim (fun h ↦ h S (hS.ssubset_of_ne hne) hS') fun h ↦ ?_
  obtain ⟨v, ⟨x, ⟨hx, hPx⟩, -⟩, hv⟩ := hDw
  refine absurd
    ⟨v, ⟨x, ⟨Finset.mem_singleton_self x, hPx⟩, fun y hy ↦ Finset.mem_singleton.1 hy.1⟩, hv⟩
    (h {x} ?_ (Finset.singleton_nonempty x))
  refine (Finset.singleton_subset_iff.2 hx).ssubset_of_ne fun e ↦ ?_
  rw [← e, Finset.card_singleton] at hD
  exact lt_irrefl _ hD

/-- In the model of (85) the evaluation world `0` accesses the two other worlds. -/
def accessible : SetRel (Fin 3) (Fin 3) := {p | p.1 = 0 ∧ p.2 ≠ 0}

/-- Doctor `d` is married exactly in world `d + 1`, the distribution of (85). -/
def married (d : Fin 2) : Set (Fin 3) := {d.succ}

-- (84), (85)
theorem zero_mem_antiExh_preimage_exactlyOne_married :
    0 ∈ antiExh (fun S ↦ accessible.preimage (exactlyOne married S)) .univ := by
  have key (T : Finset (Fin 2)) (hT : T.Nonempty) :
      0 ∈ accessible.preimage (exactlyOne married T) :=
    let ⟨d, hd⟩ := hT
    ⟨d.succ, ⟨d, ⟨hd, rfl⟩, fun _ hy ↦ (Fin.succ_injective _ hy.2).symm⟩, rfl, d.succ_ne_zero⟩
  exact ⟨key _ Finset.univ_nonempty, fun _ _ T _ _ hT _ _ ↦ key T hT⟩

-- (115), (117)
theorem zero_mem_antiExh_core_exactlyOne_married :
    0 ∈ antiExh (fun S ↦ accessible.core (exactlyOne married S)) .univ := by
  refine ⟨fun v hv ↦ ?_, fun S _ T _ _ ⟨d, hd⟩ hST h ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Fin.exists_succ_eq.2 hv.2
    exact ⟨x, ⟨Finset.mem_univ x, rfl⟩, fun _ hy ↦ (Fin.succ_injective _ hy.2).symm⟩
  · obtain ⟨x, ⟨hx, hdx⟩, -⟩ := h (b := d.succ) ⟨rfl, d.succ_ne_zero⟩
    obtain rfl := Fin.succ_injective _ hdx
    exact absurd hd (Finset.disjoint_left.1 hST hx)

-- (118)
theorem not_forall_zero_mem_core_exactlyOne_married :
    ¬ ∀ T ⊆ .univ, T.Nonempty → 0 ∈ accessible.core (exactlyOne married T) := fun h ↦
  absurd (card_le_one_of_forall_mem_core_exactlyOne married
    (show 0 ∈ accessible.dom from ⟨1, rfl, by decide⟩) h) (by decide)

end Existential

/-! ### Subtrigging, §5.2 -/

section Subtrigging

variable (P : E → Set W) {D : Finset E}

/-- An episodic scope is actualistic: it holds of an individual at a world only if the individual
exists there. -/
def IsActualistic (actual : W → Set E) (P : E → Set W) : Prop := ∀ a w, w ∈ P a → a ∈ actual w

-- (67)
theorem antiExh_biUnion_eq_empty_of_isActualistic {actual : W → Set E}
    (hP : IsActualistic actual P) (hD : D.Nonempty) (hwide : ∀ w, ∃ a ∈ D, a ∉ actual w) :
    antiExh (fun S ↦ ⋃ a ∈ S, P a) D = ∅ :=
  (antiExh_biUnion P hD).trans <| Set.eq_empty_of_forall_notMem fun w hw ↦
    let ⟨a, ha, hna⟩ := hwide w; hna (hP a w (Set.mem_iInter₂.1 hw a ha))

end Subtrigging

/-! ### Universal free-choice items under a necessity modal, (93) -/

/-- Under a necessity modal, a universal free-choice item over a domain of two or more says that
every accessible world has a witness and that either every member is a witness at every
accessible world or each member is the only witness at some accessible world, (93c). -/
theorem antiExh_core_biUnion [DecidableEq E] (P : E → Set W) {D : Finset E} {R : SetRel W W}
    (hD : 1 < D.card) :
    antiExh (fun S ↦ R.core (⋃ a ∈ S, P a)) D =
      R.core (⋃ a ∈ D, P a) ∩ ((⋂ a ∈ D, R.core (P a)) ∪
        ⋂ a ∈ D, R.preimage (P a \ ⋃ b ∈ D.erase a, P b)) := by
  ext w
  rw [mem_antiExh_iff]
  refine and_congr_right fun hDw ↦ or_congr ⟨fun h ↦ Set.mem_iInter₂.2 fun a ha ↦ ?_,
    fun h S hS ⟨a, ha⟩ v hv ↦
      Set.mem_biUnion ha (Set.mem_iInter₂.1 h a (hS.subset ha) hv)⟩
    ⟨fun h ↦ Set.mem_iInter₂.2 fun a ha ↦ ?_, fun h S hS hS' hSw ↦ ?_⟩
  · have := h {a} ((Finset.singleton_subset_iff.2 ha).ssubset_of_ne fun e ↦ by
      rw [← e, Finset.card_singleton] at hD; exact lt_irrefl _ hD) (Finset.singleton_nonempty a)
    simpa using this
  · have hne : (D.erase a).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega)
    have hn := h _ (Finset.erase_ssubset ha) hne
    simp only [SetRel.mem_core, not_forall] at hn
    obtain ⟨v, hv, hn⟩ := hn
    obtain ⟨x, hx, hPx⟩ := Set.mem_iUnion₂.1 (hDw hv)
    have hxa : x = a := by_contra fun hxa ↦
      hn (Set.mem_biUnion (Finset.mem_erase.2 ⟨hxa, hx⟩) hPx)
    exact ⟨v, ⟨hxa ▸ hPx, hn⟩, hv⟩
  · obtain ⟨a, ha, haS⟩ := Finset.exists_of_ssubset hS
    obtain ⟨v, ⟨-, hnot⟩, hv⟩ := Set.mem_iInter₂.1 h a ha
    obtain ⟨x, hx, hPx⟩ := Set.mem_iUnion₂.1 (hSw hv)
    exact hnot (Set.mem_biUnion (Finset.mem_erase.2 ⟨fun e ↦ haS (e ▸ hx), hS.subset hx⟩) hPx)

-- footnote 28: under necessity too the implicature is that each subdomain gives the rest
theorem mem_antiExh_core_biUnion_iff [DecidableEq E] (P : E → Set W) {D : Finset E}
    {R : SetRel W W} {w : W} (hD : 1 < D.card) :
    w ∈ antiExh (fun S ↦ R.core (⋃ a ∈ S, P a)) D ↔ w ∈ R.core (⋃ a ∈ D, P a) ∧
      ∀ S ⊂ D, S.Nonempty → w ∈ R.core (⋃ a ∈ S, P a) → w ∈ R.core (⋃ a ∈ D \ S, P a) := by
  refine ⟨fun h ↦ ⟨h.1, fun S hS hS' ↦ mem_sdiff_of_mem_antiExh h hS hS'⟩, fun ⟨hDw, h⟩ ↦ ?_⟩
  rw [antiExh_core_biUnion P hD]
  have key (a : E) (ha : a ∈ D) (hS : w ∈ R.core (⋃ b ∈ D.erase a, P b)) : w ∈ R.core (P a) := by
    have := h _ (Finset.erase_ssubset ha)
      (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega)) hS
    simpa [Finset.sdiff_erase_self ha] using this
  refine ⟨hDw, ?_⟩
  by_cases hx : ∃ x ∈ D, w ∈ R.core (P x)
  · obtain ⟨x, hx, hPx⟩ := hx
    refine .inl (Set.mem_iInter₂.2 fun a ha ↦ ?_)
    obtain rfl | hax := eq_or_ne a x
    · exact hPx
    · exact key a ha fun v hv ↦ Set.mem_biUnion (Finset.mem_erase.2 ⟨hax.symm, hx⟩) (hPx hv)
  · refine .inr (Set.mem_iInter₂.2 fun a ha ↦ ?_)
    have hn : w ∉ R.core (⋃ b ∈ D.erase a, P b) := fun hS ↦ hx ⟨a, ha, key a ha hS⟩
    simp only [SetRel.mem_core, not_forall] at hn
    obtain ⟨v, hv, hn⟩ := hn
    obtain ⟨y, hy, hPy⟩ := Set.mem_iUnion₂.1 (hDw hv)
    have hya : y = a := by_contra fun hya ↦
      hn (Set.mem_biUnion (Finset.mem_erase.2 ⟨hya, hy⟩) hPy)
    exact ⟨v, ⟨hya ▸ hPy, hn⟩, hv⟩

/-- Doughnut `d` is tasted in world `1`, and doughnut `1` in world `2` as well. -/
def tasted (d : Fin 2) : Set (Fin 3) := {w | w = 1 ∨ d = 1 ∧ w = 2}

-- (91b), (93d)
theorem notMem_antiExh_core_tasted :
    (0 ∈ accessible.core (⋃ d ∈ Finset.univ, tasted d) ∧
      ∀ d, 0 ∈ accessible.preimage (tasted d)) ∧
    0 ∉ antiExh (fun S ↦ accessible.core (⋃ d ∈ S, tasted d)) .univ := by
  refine ⟨?_, notMem_antiExh_of_singleton (Finset.mem_univ 1) (Finset.mem_univ 0) ?_ ?_⟩ <;>
    simp only [accessible, tasted, SetRel.mem_core, SetRel.mem_preimage, Set.mem_iUnion,
      Set.mem_ofPred_eq, Finset.mem_univ, Finset.mem_singleton, exists_prop, exists_eq_left] <;>
    decide

/-! ### The distribution of the items, (94) -/

section Distribution

variable {p : Profile} {P : E → Set W} {D : Finset E}

/-- The plain σ admits every enrichment, and the strong σ one that properly strengthens the
statement it freezes, (72). -/
def Freezer.Admits : Freezer → Set W → Set W → Prop
  | .plain, _, _ => True
  | .strong, s, q => s ⊂ q

theorem Freezer.admits_of_strong (f : Freezer) {s q : Set W} (h : Freezer.strong.Admits s q) :
    f.Admits s q := by
  cases f
  · trivial
  · exact h

/-- Large alternatives trigger even-like enrichment, (108b), and alternatives that stand a chance
trigger antiexhaustive enrichment, (108c). -/
def DomainAlternatives.enrich : DomainAlternatives → (Finset E → Set W) → Finset E → Set W
  | .max, F, D => evenEnrich (F '' {S | S ⊂ D ∧ S.Nonempty}) (F D)
  | .min, F, D => antiExh F D

theorem exactlyOne_subset_biUnion (S : Finset E) : exactlyOne P S ⊆ ⋃ x ∈ S, P x :=
  fun _ ⟨_, ⟨hx, hPx⟩, _⟩ ↦ Set.mem_biUnion hx hPx

open Classical in
/-- Under the operator `C` an item says that some member of the domain is a witness, and a
scalar item adds the uniqueness implicature, (81b), where that makes its statement under `C`
stronger, since (110) selects the strongest enriched meaning. -/
noncomputable def Profile.statement (p : Profile) (C : Set W → Set W) (P : E → Set W) :
    Finset E → Set W :=
  if p.scalar ∧ ∀ S, C (exactlyOne P S) ⊆ C (⋃ x ∈ S, P x) then exactlyOne P
  else fun S ↦ ⋃ x ∈ S, P x

theorem Profile.statement_of_scalar {C : Set W → Set W} (hs : p.scalar) (hC : Monotone C) :
    p.statement C P = exactlyOne P := by
  unfold Profile.statement
  split_ifs with h
  · rfl
  · exact absurd ⟨hs, fun S ↦ hC (exactlyOne_subset_biUnion S)⟩ h

theorem Profile.statement_of_not_scalar {C : Set W → Set W} (hs : p.scalar = false) :
    p.statement C P = fun S ↦ ⋃ x ∈ S, P x := by
  unfold Profile.statement
  split_ifs with h
  · simp [hs] at h
  · rfl

-- (91)
theorem Profile.statement_antitone {C : Set W → Set W} (hC : Antitone C) (S : Finset E) :
    C (p.statement C P S) = C (⋃ x ∈ S, P x) := by
  unfold Profile.statement
  split_ifs with h
  · exact (h.2 S).antisymm (hC (exactlyOne_subset_biUnion S))
  · rfl

/-- A logical form places σ among the operators of an item's environment. `freeze outer inner`
freezes the implicature between the operator `outer` above σ and `inner` below it, and
`scopedOut C` freezes it over the item scoped out of `C`, (74b). -/
inductive LF (W : Type*) where
  | freeze (outer inner : Set W → Set W)
  | scopedOut (C : Set W → Set W)

/-- `p.prejacent P lf` is the proposition σ freezes in `lf`, as a function of the domain. -/
noncomputable def Profile.prejacent (p : Profile) (P : E → Set W) : LF W → Finset E → Set W
  | .freeze _ inner, S => inner (p.statement inner P S)
  | .scopedOut C, S => p.statement id (fun a ↦ C (P a)) S

@[simp] theorem Profile.prejacent_freeze (outer inner : Set W → Set W) :
    p.prejacent P (.freeze outer inner) = fun S ↦ inner (p.statement inner P S) := rfl

@[simp] theorem Profile.prejacent_scopedOut (C : Set W → Set W) :
    p.prejacent P (.scopedOut C) = p.statement id (fun a ↦ C (P a)) := rfl

/-- σ's output enriches the prejacent with the item's domain alternatives. -/
noncomputable def Profile.frozen (p : Profile) (P : E → Set W) (D : Finset E) (lf : LF W) :
    Set W :=
  p.alternatives.enrich (p.prejacent P lf) D

/-- The sentence applies the operator above σ to its output. -/
noncomputable def Profile.sentence (p : Profile) (P : E → Set W) (D : Finset E) :
    LF W → Set W
  | .freeze outer inner => outer (p.frozen P D (.freeze outer inner))
  | .scopedOut C => p.frozen P D (.scopedOut C)

/-- A logical form is felicitous when σ admits its output and the sentence is consistent. -/
def Profile.Felicitous (p : Profile) (P : E → Set W) (D : Finset E) (lf : LF W) : Prop :=
  p.freezer.Admits (p.frozen P D lf) (p.prejacent P lf D) ∧ (p.sentence P D lf).Nonempty

-- (70), (72), (90b)
theorem not_felicitous_freeze_of_antitone {outer inner : Set W → Set W}
    (hmin : p.alternatives = .min) (hstrong : p.freezer = .strong) (hC : Antitone inner) :
    ¬ p.Felicitous P D (.freeze outer inner) := by
  rintro ⟨h, -⟩
  have hpre : p.prejacent P (.freeze outer inner) = fun S ↦ inner (⋃ x ∈ S, P x) :=
    funext (Profile.statement_antitone hC)
  simp only [Profile.frozen, hmin, hstrong, hpre, DomainAlternatives.enrich,
    Freezer.Admits] at h
  exact not_antiExh_ssubset_of_antitone P hC h

-- (82), footnote 42
theorem not_felicitous_freeze_id_of_scalar {outer : Set W → Set W}
    (hmin : p.alternatives = .min) (hs : p.scalar) (hD : 1 < D.card) (hout : outer ∅ = ∅) :
    ¬ p.Felicitous P D (.freeze outer id) := by
  rintro ⟨-, h⟩
  simp only [Profile.sentence, Profile.frozen, Profile.prejacent_freeze, hmin,
    DomainAlternatives.enrich, Profile.statement_of_scalar hs monotone_id, id_eq,
    antiExh_exactlyOne_eq_empty P hD, hout] at h
  exact Set.not_nonempty_empty h

-- (67)
theorem not_felicitous_freeze_id_id_of_isActualist {actual : W → Set E}
    (hmin : p.alternatives = .min) (hs : p.scalar = false) (hP : IsActualistic actual P)
    (hD : D.Nonempty) (hwide : ∀ w, ∃ a ∈ D, a ∉ actual w) :
    ¬ p.Felicitous P D (.freeze id id) := by
  rintro ⟨-, h⟩
  simp only [Profile.sentence, Profile.frozen, Profile.prejacent_freeze, hmin,
    DomainAlternatives.enrich, Profile.statement_of_not_scalar hs, id_eq,
    antiExh_biUnion_eq_empty_of_isActualistic P hP hD hwide] at h
  exact Set.not_nonempty_empty h

/-- A model of an item's context supplies an accessibility relation, the scope, the domain of
possible witnesses, and the individuals that exist at each world. -/
structure Model (W E : Type*) where
  R : SetRel W W
  P : E → Set W
  D : Finset E
  actual : W → Set E

/-- `env.lfs m r` lists the logical forms that yield the reading `r`. Negation over σ is the
rhetorical reading, (64b),
(69b), (91a), and σ over negation the negative-polarity one, (65a), (70a), (91c), as is σ over
an item scoped out of negation, (75b). A modal over σ gives the universal reading, (93a), and σ
over the modal the existential one, (84a), (93c). In a positive context σ gives the universal,
(63) and (71). -/
def _root_.Chierchia2006.Examples.Environment.lfs (m : Model W E) :
    Environment → Reading → List (LF W)
  | .episodic, .universal | .episodicSubtrigged, .universal | .generic, .universal =>
    [.freeze id id]
  | .negation, .rhetorical | .negationSubtrigged, .rhetorical => [.freeze (·ᶜ) id]
  | .negation, .negativePolarity => [.freeze id (·ᶜ)]
  | .negationSubtrigged, .negativePolarity => [.freeze id (·ᶜ), .scopedOut (·ᶜ)]
  | .possibility, .universal => [.freeze m.R.preimage id]
  | .possibility, .existential => [.freeze id m.R.preimage]
  | .future, .universal | .imperative, .universal | .necessity, .universal =>
    [.freeze m.R.core id]
  | .future, .existential | .imperative, .existential | .necessity, .existential =>
    [.freeze id m.R.core]
  | .negationNecessity, .rhetorical => [.freeze (·ᶜ) m.R.core]
  | .negationNecessity, .negativePolarity => [.freeze id fun q ↦ (m.R.core q)ᶜ]
  | _, _ => []

/-- A model is admissible for an environment when it meets the paper's standing assumptions: two
possible witnesses, (82); a serial accessibility relation under a modal; and in an episodic
sentence an actualist scope over a domain widened beyond the actual individuals, (67b), unless
subtrigging anchors it to them, (68c). -/
def _root_.Chierchia2006.Examples.Environment.Admissible (m : Model W E) : Environment → Prop
  | .episodic | .negation =>
    1 < m.D.card ∧ IsActualistic m.actual m.P ∧ ∀ w, ∃ a ∈ m.D, a ∉ m.actual w
  | .episodicSubtrigged | .negationSubtrigged =>
    1 < m.D.card ∧ IsActualistic m.actual m.P ∧ ∃ w, ∀ a ∈ m.D, a ∈ m.actual w
  | .generic => 1 < m.D.card
  | _ => 1 < m.D.card ∧ ∀ w, w ∈ m.R.dom

/-- A reading is available to an item when some admissible model makes one of its logical forms
felicitous. -/
def Available (p : Profile) (env : Environment) (r : Reading) : Prop :=
  ∃ (W E : Type) (m : Model W E), env.Admissible m ∧
    ∃ lf ∈ env.lfs m r, p.Felicitous m.P m.D lf

/-- A reading is excluded for an item when no admissible model makes any of its logical forms
felicitous. -/
def Excluded (p : Profile) (env : Environment) (r : Reading) : Prop :=
  ∀ (W E : Type) (m : Model W E), env.Admissible m → ∀ lf ∈ env.lfs m r,
    ¬ p.Felicitous m.P m.D lf

theorem excluded_negation_negativePolarity (hmin : p.alternatives = .min)
    (hstrong : p.freezer = .strong) : Excluded p .negation .negativePolarity := by
  rintro W E m - lf hlf
  simp only [Environment.lfs, List.mem_singleton] at hlf
  exact hlf ▸ not_felicitous_freeze_of_antitone hmin hstrong
    fun _ _ h ↦ Set.compl_subset_compl.2 h

theorem excluded_negationNecessity_negativePolarity (hmin : p.alternatives = .min)
    (hstrong : p.freezer = .strong) : Excluded p .negationNecessity .negativePolarity := by
  rintro W E m - lf hlf
  simp only [Environment.lfs, List.mem_singleton] at hlf
  exact hlf ▸ not_felicitous_freeze_of_antitone hmin hstrong
    fun _ _ h ↦ Set.compl_subset_compl.2 (SetRel.core_subset_core h)

theorem excluded_possibility_universal (hmin : p.alternatives = .min) (hs : p.scalar) :
    Excluded p .possibility .universal := by
  rintro W E m ⟨hD, -⟩ lf hlf
  simp only [Environment.lfs, List.mem_singleton] at hlf
  exact hlf ▸ not_felicitous_freeze_id_of_scalar hmin hs hD SetRel.preimage_empty_right

theorem excluded_episodic_of_scalar (hmin : p.alternatives = .min) (hs : p.scalar)
    (r : Reading) : Excluded p .episodic r := by
  rintro W E m ⟨hD, -⟩ lf hlf
  cases r <;> simp only [Environment.lfs, List.mem_singleton, List.not_mem_nil] at hlf
  exact hlf ▸ not_felicitous_freeze_id_of_scalar hmin hs hD rfl

theorem excluded_episodicSubtrigged_of_scalar (hmin : p.alternatives = .min) (hs : p.scalar)
    (r : Reading) : Excluded p .episodicSubtrigged r := by
  rintro W E m ⟨hD, -⟩ lf hlf
  cases r <;> simp only [Environment.lfs, List.mem_singleton, List.not_mem_nil] at hlf
  exact hlf ▸ not_felicitous_freeze_id_of_scalar hmin hs hD rfl

theorem excluded_episodic_of_not_scalar (hmin : p.alternatives = .min) (hs : p.scalar = false)
    (r : Reading) : Excluded p .episodic r := by
  rintro W E m ⟨hD, hP, hwide⟩ lf hlf
  cases r <;> simp only [Environment.lfs, List.mem_singleton, List.not_mem_nil] at hlf
  exact hlf ▸ not_felicitous_freeze_id_id_of_isActualist hmin hs hP
    (Finset.card_pos.1 (by omega)) hwide

end Distribution

/-! ### Models of the available readings -/

section Witnesses

/-- `modalModel` is a serial frame for the modal environments. From world `0` the two doctors are
married in different accessible worlds, the distribution of (85); world `3` sees only a world
where doctor `0` is married, world `5` only world `4`, where both are, and world `6` only
itself, where neither is. -/
def modalModel : Model (Fin 7) (Fin 2) where
  R := {p | p ∈ ({(0, 1), (0, 2), (1, 1), (2, 2), (3, 1), (4, 4), (5, 4), (6, 6)} : Finset _)}
  P d := {w | (d, w) ∈ ({(0, 1), (0, 4), (1, 2), (1, 4)} : Finset _)}
  D := .univ
  actual _ := .univ

/-- `widenedModel` is an episodic model with a widened domain: doctor `1` exists at no world, and
doctor `0` is a witness at world `true` only. -/
def widenedModel : Model Bool (Fin 2) where
  R := ∅
  P d := {w | d = 0 ∧ w = true}
  D := .univ
  actual _ := {0}

/-- `anchoredModel` is an episodic model anchored by subtrigging: both doctors exist at every
world, both are witnesses at world `0`, only doctor `0` at world `1`, and neither at world
`2`. -/
def anchoredModel : Model (Fin 3) (Fin 2) where
  R := ∅
  P d := {w | (d, w) ∈ ({(0, 0), (0, 1), (1, 0)} : Finset _)}
  D := .univ
  actual _ := .univ

variable {W E : Type*} {p : Profile} {P : E → Set W}

theorem Profile.statement_id (hs : p.scalar) : p.statement id P = exactlyOne P :=
  p.statement_of_scalar hs monotone_id

theorem Profile.statement_core {R : SetRel W W} (hs : p.scalar) :
    p.statement R.core P = exactlyOne P :=
  p.statement_of_scalar hs fun _ _ ↦ SetRel.core_subset_core

theorem Profile.statement_preimage {R : SetRel W W} (hs : p.scalar) :
    p.statement R.preimage P = exactlyOne P :=
  p.statement_of_scalar hs SetRel.preimage_mono

theorem Profile.compl_statement_compl (S : Finset E) :
    (p.statement (·ᶜ) P S)ᶜ = (⋃ x ∈ S, P x)ᶜ :=
  p.statement_antitone (fun _ _ h ↦ Set.compl_subset_compl.2 h) S

theorem Profile.compl_core_statement {R : SetRel W W} (S : Finset E) :
    (R.core (p.statement (fun q ↦ (R.core q)ᶜ) P S))ᶜ = (R.core (⋃ x ∈ S, P x))ᶜ :=
  p.statement_antitone (C := fun q ↦ (R.core q)ᶜ)
    (fun _ _ h ↦ Set.compl_subset_compl.2 (SetRel.core_subset_core h)) S

theorem Profile.felicitous_freeze {D : Finset E} {outer inner : Set W → Set W} {v w : W}
    (hmin : p.alternatives = .min)
    (hv : v ∈ inner (p.statement inner P D))
    (hv' : v ∉ antiExh (fun S ↦ inner (p.statement inner P S)) D)
    (hw : w ∈ outer (antiExh (fun S ↦ inner (p.statement inner P S)) D)) :
    p.Felicitous P D (.freeze outer inner) := by
  refine ⟨p.freezer.admits_of_strong ?_, w, ?_⟩ <;>
    simp only [Profile.frozen, Profile.sentence, Profile.prejacent_freeze, hmin,
      DomainAlternatives.enrich]
  · exact ⟨fun _ h ↦ h.1, fun h ↦ hv' (h hv)⟩
  · exact hw

theorem Profile.felicitous_scopedOut {D : Finset E} {C : Set W → Set W} {v w : W}
    (hmin : p.alternatives = .min)
    (hv : v ∈ p.statement id (fun a ↦ C (P a)) D)
    (hv' : v ∉ antiExh (p.statement id fun a ↦ C (P a)) D)
    (hw : w ∈ antiExh (p.statement id fun a ↦ C (P a)) D) :
    p.Felicitous P D (.scopedOut C) := by
  refine ⟨p.freezer.admits_of_strong ?_, w, ?_⟩ <;>
    simp only [Profile.frozen, Profile.sentence, Profile.prejacent_scopedOut, hmin,
      DomainAlternatives.enrich]
  · exact ⟨fun _ h ↦ h.1, fun h ↦ hv' (h hv)⟩
  · exact hw

private theorem forall_ssubset_univ {q : Finset (Fin 2) → Prop} :
    (∀ S ⊂ (Finset.univ : Finset (Fin 2)), q S) ↔ q ∅ ∧ q {0} ∧ q {1} := by
  refine ⟨fun h ↦ ⟨h _ (by decide), h _ (by decide), h _ (by decide)⟩, fun ⟨h₀, h₁, h₂⟩ S hS ↦ ?_⟩
  have : S ∈ ({∅, {0}, {1}} : Finset (Finset (Fin 2))) := by revert S; decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl <;> assumption

/-- Decides a fact about one of the finite models. -/
local macro "model_fact" : tactic => `(tactic| (
  simp only [Profile.statement_of_not_scalar, Profile.statement_id, Profile.statement_core,
    Profile.statement_preimage, Profile.compl_statement_compl, Profile.compl_core_statement,
    SetRel.mem_core, SetRel.mem_preimage, SetRel.mem_dom, Set.mem_iUnion, exists_prop, exactlyOne,
    forall_ssubset_univ, IsActualistic,
    ExistsUnique, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, id_eq, Finset.mem_univ,
    modalModel, widenedModel, anchoredModel]
  and_intros <;> decide))

theorem available_possibility_existential (hmin : p.alternatives = .min) :
    Available p .possibility .existential := by
  refine ⟨Fin 7, Fin 2, modalModel, ⟨by decide, by model_fact⟩, _, List.mem_singleton_self _,
    Profile.felicitous_freeze (v := 3) (w := 0) hmin ?_
      (notMem_antiExh_of_singleton (Finset.mem_univ 0) (Finset.mem_univ 1) ?_ ?_)
      (mem_antiExh_iff.2 ⟨?_, .inl ?_⟩)⟩
  all_goals obtain ⟨_, _ | _, _⟩ := p <;> model_fact

theorem available_possibility_universal (hmin : p.alternatives = .min)
    (hs : p.scalar = false) : Available p .possibility .universal := by
  obtain ⟨_, _, _⟩ := p
  obtain rfl := hs
  refine ⟨Fin 7, Fin 2, modalModel, ⟨by decide, by model_fact⟩, _, List.mem_singleton_self _,
    Profile.felicitous_freeze (v := 1) (w := 5) hmin (by model_fact)
      (notMem_antiExh_of_singleton (Finset.mem_univ 0) (Finset.mem_univ 1)
        (by model_fact) (by model_fact))
      ⟨4, mem_antiExh_iff.2 ⟨by model_fact, .inl (by model_fact)⟩, by model_fact⟩⟩

theorem felicitous_core_existential (hmin : p.alternatives = .min) :
    p.Felicitous modalModel.P modalModel.D (.freeze id modalModel.R.core) := by
  refine Profile.felicitous_freeze (v := 3) (w := 0) hmin ?_
    (notMem_antiExh_of_singleton (Finset.mem_univ 0) (Finset.mem_univ 1) ?_ ?_)
    (mem_antiExh_iff.2 ⟨?_, .inr ?_⟩)
  all_goals obtain ⟨_, _ | _, _⟩ := p <;> model_fact

theorem felicitous_core_universal (hmin : p.alternatives = .min) (hs : p.scalar = false) :
    p.Felicitous modalModel.P modalModel.D (.freeze modalModel.R.core id) := by
  obtain ⟨a, _, f⟩ := p
  obtain rfl := hs
  have h4 : (4 : Fin 7) ∈ antiExh (fun S ↦ id (Profile.statement ⟨a, false, f⟩ id modalModel.P S))
      modalModel.D := mem_antiExh_iff.2 ⟨by model_fact, .inl (by model_fact)⟩
  refine Profile.felicitous_freeze (v := 1) (w := 5) hmin (by model_fact)
    (notMem_antiExh_of_singleton (Finset.mem_univ 0) (Finset.mem_univ 1)
      (by model_fact) (by model_fact)) fun b hb ↦ ?_
  obtain rfl : b = 4 := by revert b; model_fact
  exact h4

theorem available_future_existential (hmin : p.alternatives = .min) :
    Available p .future .existential :=
  ⟨Fin 7, Fin 2, modalModel, ⟨by decide, by model_fact⟩, _, List.mem_singleton_self _,
    felicitous_core_existential hmin⟩

theorem available_imperative_existential (hmin : p.alternatives = .min) :
    Available p .imperative .existential :=
  ⟨Fin 7, Fin 2, modalModel, ⟨by decide, by model_fact⟩, _, List.mem_singleton_self _,
    felicitous_core_existential hmin⟩

theorem available_necessity_existential (hmin : p.alternatives = .min) :
    Available p .necessity .existential :=
  ⟨Fin 7, Fin 2, modalModel, ⟨by decide, by model_fact⟩, _, List.mem_singleton_self _,
    felicitous_core_existential hmin⟩

theorem available_future_universal (hmin : p.alternatives = .min) (hs : p.scalar = false) :
    Available p .future .universal :=
  ⟨Fin 7, Fin 2, modalModel, ⟨by decide, by model_fact⟩, _, List.mem_singleton_self _,
    felicitous_core_universal hmin hs⟩

theorem available_imperative_universal (hmin : p.alternatives = .min) (hs : p.scalar = false) :
    Available p .imperative .universal :=
  ⟨Fin 7, Fin 2, modalModel, ⟨by decide, by model_fact⟩, _, List.mem_singleton_self _,
    felicitous_core_universal hmin hs⟩

theorem available_necessity_universal (hmin : p.alternatives = .min) (hs : p.scalar = false) :
    Available p .necessity .universal :=
  ⟨Fin 7, Fin 2, modalModel, ⟨by decide, by model_fact⟩, _, List.mem_singleton_self _,
    felicitous_core_universal hmin hs⟩

theorem available_negation_rhetorical (hmin : p.alternatives = .min) :
    Available p .negation .rhetorical := by
  refine ⟨Bool, Fin 2, widenedModel, ⟨by decide, by model_fact, by model_fact⟩,
    _, List.mem_singleton_self _, Profile.felicitous_freeze (v := true) (w := true) hmin ?_
      (notMem_antiExh_of_singleton (Finset.mem_univ 0) (Finset.mem_univ 1) ?_ ?_)
      (notMem_antiExh_of_singleton (Finset.mem_univ 0) (Finset.mem_univ 1) ?_ ?_)⟩
  all_goals obtain ⟨_, _ | _, _⟩ := p <;> model_fact

theorem available_negation_negativePolarity (hmin : p.alternatives = .min)
    (hplain : p.freezer = .plain) : Available p .negation .negativePolarity := by
  refine ⟨Bool, Fin 2, widenedModel, ⟨by decide, by model_fact, by model_fact⟩,
    _, List.mem_singleton_self _, by simp [Freezer.Admits, hplain], false, ?_⟩
  simp only [Profile.sentence, Profile.frozen, Profile.prejacent_freeze, hmin,
    DomainAlternatives.enrich]
  exact mem_antiExh_iff.2 ⟨by model_fact, .inl (by model_fact)⟩

theorem available_negationNecessity_rhetorical (hmin : p.alternatives = .min) :
    Available p .negationNecessity .rhetorical := by
  refine ⟨Fin 7, Fin 2, modalModel, ⟨by decide, by model_fact⟩, _, List.mem_singleton_self _,
    Profile.felicitous_freeze (v := 3) (w := 3) hmin ?_
      (notMem_antiExh_of_singleton (Finset.mem_univ 0) (Finset.mem_univ 1) ?_ ?_)
      (notMem_antiExh_of_singleton (Finset.mem_univ 0) (Finset.mem_univ 1) ?_ ?_)⟩
  all_goals obtain ⟨_, _ | _, _⟩ := p <;> model_fact

theorem available_negationNecessity_negativePolarity (hmin : p.alternatives = .min)
    (hplain : p.freezer = .plain) : Available p .negationNecessity .negativePolarity := by
  refine ⟨Fin 7, Fin 2, modalModel, ⟨by decide, by model_fact⟩, _, List.mem_singleton_self _,
    by simp [Freezer.Admits, hplain], 6, ?_⟩
  simp only [Profile.sentence, Profile.frozen, Profile.prejacent_freeze, hmin,
    DomainAlternatives.enrich]
  exact mem_antiExh_iff.2 ⟨by model_fact, .inl (by model_fact)⟩

theorem available_negationSubtrigged_rhetorical (hmin : p.alternatives = .min)
    (hs : p.scalar = false) : Available p .negationSubtrigged .rhetorical := by
  obtain ⟨_, _, _⟩ := p
  obtain rfl := hs
  exact ⟨Fin 3, Fin 2, anchoredModel, ⟨by decide, by model_fact,
    by model_fact⟩, _, List.mem_singleton_self _,
    Profile.felicitous_freeze (v := 1) (w := 1) hmin (by model_fact)
      (notMem_antiExh_of_singleton (Finset.mem_univ 0) (Finset.mem_univ 1)
        (by model_fact) (by model_fact))
      (notMem_antiExh_of_singleton (Finset.mem_univ 0) (Finset.mem_univ 1)
        (by model_fact) (by model_fact))⟩

theorem available_negationSubtrigged_negativePolarity (hmin : p.alternatives = .min)
    (hs : p.scalar = false) : Available p .negationSubtrigged .negativePolarity := by
  obtain ⟨_, _, _⟩ := p
  obtain rfl := hs
  exact ⟨Fin 3, Fin 2, anchoredModel, ⟨by decide, by model_fact,
    by model_fact⟩, _, List.mem_cons_of_mem _ (List.mem_singleton_self _),
    Profile.felicitous_scopedOut (v := 1) (w := 2) hmin (by model_fact)
      (notMem_antiExh_of_singleton (Finset.mem_univ 1) (Finset.mem_univ 0)
        (by model_fact) (by model_fact))
      (mem_antiExh_iff.2 ⟨by model_fact, .inl (by model_fact)⟩)⟩

theorem felicitous_anchored_universal (hmin : p.alternatives = .min) (hs : p.scalar = false) :
    p.Felicitous anchoredModel.P anchoredModel.D (.freeze id id) := by
  obtain ⟨_, _, _⟩ := p
  obtain rfl := hs
  exact Profile.felicitous_freeze (v := 1) (w := 0) hmin (by model_fact)
    (notMem_antiExh_of_singleton (Finset.mem_univ 0) (Finset.mem_univ 1)
      (by model_fact) (by model_fact))
    (mem_antiExh_iff.2 ⟨by model_fact, .inl (by model_fact)⟩)

theorem available_episodicSubtrigged_universal (hmin : p.alternatives = .min)
    (hs : p.scalar = false) : Available p .episodicSubtrigged .universal :=
  ⟨Fin 3, Fin 2, anchoredModel, ⟨by decide, by model_fact, by model_fact⟩,
    _, List.mem_singleton_self _, felicitous_anchored_universal hmin hs⟩

theorem available_generic_universal (hmin : p.alternatives = .min) (hs : p.scalar = false) :
    Available p .generic .universal :=
  ⟨Fin 3, Fin 2, anchoredModel, show 1 < anchoredModel.D.card by decide, _,
    List.mem_singleton_self _, felicitous_anchored_universal hmin hs⟩

end Witnesses

/-! ### The rows -/

/-- The profile of an item of the chart (94). -/
def _root_.Chierchia2006.Examples.Item.profile : Item → Profile
  | .npiFci => npiFci
  | .pureFci => pureFci
  | .existentialNpiFci => existentialNpiFci
  | .existentialPureFci => existentialPureFci

/-- The paper accepts a reading or a sentence it leaves unmarked or marks `?`. -/
def Accepted (j : Judgment) : Prop := j = .acceptable ∨ j = .marginal

instance (j : Judgment) : Decidable (Accepted j) := inferInstanceAs (Decidable (_ ∨ _))

/-- The paper rejects a reading or a sentence it marks `??`, `#` or `*`. -/
def Rejected (j : Judgment) : Prop := j = .questionable ∨ j = .unacceptable ∨ j = .ungrammatical

instance (j : Judgment) : Decidable (Rejected j) := inferInstanceAs (Decidable (_ ∨ _))

/-- `judgedReadings` lists, for each judged reading of an example that needs no covert device,
the item's profile, the environment, the reading and its judgment. -/
def judgedReadings : List (Profile × Environment × Reading × Judgment) :=
  Example.all.flatMap fun x ↦
    if x.device = none then
      x.item.toList.flatMap fun i ↦
        x.environment.toList.flatMap fun env ↦ x.readings.map fun rj ↦ (i.profile, env, rj.1, rj.2)
    else []

/-- `judgedSentences` lists the profile, the environment and the judgment of each example that
needs no covert device and is judged as a whole. -/
def judgedSentences : List (Profile × Environment × Judgment) :=
  Example.all.flatMap fun x ↦
    if x.device = none ∧ x.readings = [] then
      x.item.toList.flatMap fun i ↦
        x.environment.toList.map fun env ↦ (i.profile, env, x.datum.judgment)
    else []

/-- Proves that a reading is available from the lemmas above. -/
local macro "available" : tactic => `(tactic| first
  | exact available_possibility_existential rfl
  | exact available_possibility_universal rfl rfl
  | exact available_future_existential rfl
  | exact available_imperative_existential rfl
  | exact available_necessity_existential rfl
  | exact available_future_universal rfl rfl
  | exact available_imperative_universal rfl rfl
  | exact available_necessity_universal rfl rfl
  | exact available_negation_rhetorical rfl
  | exact available_negation_negativePolarity rfl rfl
  | exact available_negationNecessity_rhetorical rfl
  | exact available_negationNecessity_negativePolarity rfl rfl
  | exact available_negationSubtrigged_rhetorical rfl rfl
  | exact available_negationSubtrigged_negativePolarity rfl rfl
  | exact available_episodicSubtrigged_universal rfl rfl
  | exact available_generic_universal rfl rfl)

/-- Proves that a reading is excluded from the lemmas above. -/
local macro "excluded" : tactic => `(tactic| first
  | exact excluded_negation_negativePolarity rfl rfl
  | exact excluded_negationNecessity_negativePolarity rfl rfl
  | exact excluded_possibility_universal rfl rfl
  | exact excluded_episodic_of_scalar rfl rfl _
  | exact excluded_episodicSubtrigged_of_scalar rfl rfl _
  | exact excluded_episodic_of_not_scalar rfl rfl _)

/-- Every judged reading is predicted: a reading the paper marks `??` or worse is excluded, and
one it marks at most `?` is available. -/
theorem judgedReadings_predicted : ∀ x ∈ judgedReadings,
    (Rejected x.2.2.2 → Excluded x.1 x.2.1 x.2.2.1) ∧
      (Accepted x.2.2.2 → Available x.1 x.2.1 x.2.2.1) := by
  intro x hx
  fin_cases hx <;> dsimp only <;>
    first
    | exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by available⟩
    | exact ⟨fun _ ↦ by excluded, fun h ↦ absurd h (by decide)⟩

/-- Every sentence judged as a whole is predicted: one the paper marks `??` or worse has every
reading excluded, and one it marks at most `?` has a reading available. -/
theorem judgedSentences_predicted : ∀ x ∈ judgedSentences,
    (Rejected x.2.2 → ∀ r, Excluded x.1 x.2.1 r) ∧
      (Accepted x.2.2 → ∃ r, Available x.1 x.2.1 r) := by
  intro x hx
  fin_cases hx <;> dsimp only <;>
    first
    | exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ ⟨.rhetorical, by available⟩⟩
    | exact ⟨fun _ r ↦ by excluded, fun h ↦ absurd h (by decide)⟩

-- (4), (8a), (89)
theorem covertModal_available (x : Example) (_ : x.device = some .covertModal) :
    ∀ i ∈ x.item, Available i.profile .necessity .existential :=
  fun i _ ↦ available_necessity_existential (by cases i <;> rfl)

/-! ### Double duty on the implicational map -/

theorem any_double_duty :
    ∃ e ∈ Haspelmath1997.english,
      .directNeg ∈ e.functions ∧ .freeChoice ∈ e.functions := by
  decide

theorem italian_separates_uses :
    ∀ e ∈ Haspelmath1997.italian,
      (.directNeg ∈ e.functions → .freeChoice ∉ e.functions) ∧
        (.freeChoice ∈ e.functions →
          .directNeg ∉ e.functions ∧ .indirectNeg ∉ e.functions) := by
  decide

end Chierchia2006
