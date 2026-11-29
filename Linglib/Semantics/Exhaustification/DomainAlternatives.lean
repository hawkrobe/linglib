module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Linglib.Logic.Modal.Basic
public import Linglib.Semantics.Exhaustification.Disjunctive
public import Linglib.Semantics.Exhaustification.Antiexhaustive

/-!
# Domain alternatives of a modalized existential

This file defines the modal profile of an existential claim `∃ x ∈ D, Q x` evaluated under
an accessibility relation from an index, a world or an event, to worlds, and the subdomain
alternatives whose exhaustification strengthens it. `FreeChoice` holds when every member of the
domain is a witness in some accessible world and `ModalVariation` when the witnesses vary across
the accessible worlds; `subdomainAlternatives` lists the subdomains an item competes with — every
nonempty proper subdomain for a domain widener, the singletons for an anti-singleton item — and
`AntiExhaustivity S` is the negation of the pre-exhaustified alternative for `S`: if `S` is
possible, so is the rest of the domain. Negating the pre-exhaustified singleton alternatives
yields Modal Variation, and negating all proper ones is Free Choice, Chierchia's antiexhaustive
enrichment of the possibility of the claim.

## Main definitions

* `claim`, `witnesses` — the existential over a subdomain and its
  witnesses at a world.
* `FreeChoice`, `ModalVariation`, `Uniqueness` — the modal
  components.
* `subdomainAlternatives` — the singleton or proper subdomain alternatives.
* `AntiExhaustivity` — the negated pre-exhaustified alternative, for a singleton the negated
  exhaustification against the other members (`antiExhaustivity_singleton_iff`).

## Main results

* `freeChoice_of_diamond_claim`, `freeChoice_of_box_claim` — over any set, Free Choice holds where
  the claim is possible, or necessary with some world accessible, and the claim over each proper
  subdomain gives the claim over the rest.
* `freeChoice_iff_of_isGreatest` — over a domain with a greatest member and a scope closed under
  parts, Free Choice is the possibility of the greatest member.
* `notMem_exhIE_subdomain_iff` — anti-exhaustivity is the negated innocent pre-exhaustification
  against every subdomain alternative, when the possibilities of the members are separated.
* `exh_subdomain_eq_empty` — without innocent exclusion that pre-exhaustification is
  contradictory.
* `freeChoice_iff_forall_antiExhaustivity` — where the claim is possible, Free Choice is
  anti-exhaustivity for every proper subdomain.
* `mem_exhIE_biUnion_subdomain_iff` — for any separated family of sets, innocently exhaustifying
  the union of a subfamily against the unions of the proper subfamilies denies the rest.
* `exhII_singletons_eq_freeChoice` — innocent exclusion and inclusion yields free choice.

## References

* [kratzer-shimoyama-2002]
* [chierchia-2006]
* [alonso-ovalle-menendez-benito-2010]
* [chierchia-2013]
* [fox-2007]
* [bar-lev-fox-2020]
-/

@[expose] public section

namespace Exhaustification

open ModalLogic SetRel

variable {W' W E : Type*} (R : SetRel W' W) (w : W')

/-- The existential claim over the subdomain `S` says that some member of `S` is a witness. -/
def claim (Q : W → E → Prop) (S : Set E) (v : W) : Prop := ∃ x ∈ S, Q v x

/-- Free Choice holds when every member of the domain is a witness in some accessible world. -/
def FreeChoice (D : Set E) (Q : W → E → Prop) : Prop := ∀ x ∈ D, ◇[R] (Q · x) w

/-- Over a domain with a greatest member, such as the sums of a number-neutral noun, Free Choice
for a scope closed under parts says only that the greatest member is a witness in some accessible
world. -/
theorem freeChoice_iff_of_isGreatest (D : Set E) (Q : W → E → Prop) [Preorder E] {m : E}
    (hm : IsGreatest D m)
    (hQ : ∀ v, IsLowerSet {x | Q v x}) : FreeChoice R w D Q ↔ ◇[R] (Q · m) w :=
  ⟨fun h ↦ h m hm.1, fun ⟨v, hv, hmv⟩ _ hx ↦ ⟨v, hv, hQ v (hm.2 hx) hmv⟩⟩

section Set

variable {R w} {D : Set E} {Q : W → E → Prop}

theorem claim_mono : Monotone (claim Q) := fun _ _ h _ ⟨x, hx, hq⟩ ↦ ⟨x, h hx, hq⟩

/-- Free Choice holds where the claim is possible and the possibility of the claim over a proper
subdomain gives its possibility over the rest of the domain. -/
theorem freeChoice_of_diamond_claim (h : ◇[R] (claim Q D) w)
    (hI : ∀ S ⊂ D, ◇[R] (claim Q S) w → ◇[R] (claim Q (D \ S)) w) : FreeChoice R w D Q := by
  intro x hx
  by_cases hs : ◇[R] (claim Q (D \ {x})) w
  · obtain ⟨v, hv, y, hy, hq⟩ := hI _ (Set.sdiff_singleton_ssubset.2 hx) hs
    rw [sdiff_sdiff_eq_self (Set.singleton_subset_iff.2 hx)] at hy
    exact ⟨v, hv, Set.mem_singleton_iff.1 hy ▸ hq⟩
  · obtain ⟨v, hv, y, hy, hq⟩ := h
    by_cases e : y = x
    · exact ⟨v, hv, e ▸ hq⟩
    · exact (hs ⟨v, hv, y, ⟨hy, e⟩, hq⟩).elim

/-- Free Choice holds where the claim is necessary, some world is accessible, and the necessity
of the claim over a proper subdomain gives its necessity over the rest of the domain. -/
theorem freeChoice_of_box_claim (h : □[R] (claim Q D) w)
    (hI : ∀ S ⊂ D, □[R] (claim Q S) w → □[R] (claim Q (D \ S)) w) (hw : ∃ v, w ~[R] v) :
    FreeChoice R w D Q := by
  intro x hx
  by_cases hs : □[R] (claim Q (D \ {x})) w
  · obtain ⟨v, hv⟩ := hw
    obtain ⟨y, hy, hq⟩ := hI _ (Set.sdiff_singleton_ssubset.2 hx) hs v hv
    rw [sdiff_sdiff_eq_self (Set.singleton_subset_iff.2 hx)] at hy
    exact ⟨v, hv, Set.mem_singleton_iff.1 hy ▸ hq⟩
  · simp only [Box, not_forall] at hs
    obtain ⟨v, hv, hn⟩ := hs
    obtain ⟨y, hy, hq⟩ := h v hv
    by_cases e : y = x
    · exact ⟨v, hv, e ▸ hq⟩
    · exact (hn ⟨y, ⟨hy, e⟩, hq⟩).elim

end Set

variable (D : Finset E) (Q : W → E → Prop)

section Witnesses

variable [∀ v, DecidablePred (Q v)]

/-- The witnesses of the existential claim at `v`. -/
def witnesses (v : W) : Finset E := D.filter (Q v ·)

/-- Modal Variation holds when the witnesses vary across the accessible worlds. -/
def ModalVariation : Prop :=
  ∃ v, w ~[R] v ∧ ∃ v', w ~[R] v' ∧ witnesses D Q v ≠ witnesses D Q v'

/-- Uniqueness holds when each accessible world has at most one witness. -/
def Uniqueness : Prop := □[R] (fun v => (witnesses D Q v).card ≤ 1) w

theorem claim_iff_witnesses_nonempty (v : W) :
    claim Q D v ↔ (witnesses D Q v).Nonempty := by
  simp [claim, witnesses, Finset.Nonempty]

theorem modalVariation_of_two (hU : Uniqueness R w D Q) {a b : E} (ha : a ∈ D) (hb : b ∈ D)
    (hab : a ≠ b) (pa : ◇[R] (Q · a) w) (pb : ◇[R] (Q · b) w) : ModalVariation R w D Q := by
  obtain ⟨v, hv, hqa⟩ := pa
  obtain ⟨v', hv', hqb⟩ := pb
  refine ⟨v, hv, v', hv', fun h => ?_⟩
  have hb' : b ∈ witnesses D Q v := h ▸ Finset.mem_filter.2 ⟨hb, hqb⟩
  exact hab (Finset.card_le_one.1 (hU v hv) a (Finset.mem_filter.2 ⟨ha, hqa⟩) b hb')

theorem modalVariation_of_freeChoice (hU : Uniqueness R w D Q) (hD : 1 < D.card)
    (h : FreeChoice R w D Q) : ModalVariation R w D Q :=
  let ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hD
  modalVariation_of_two R w D Q hU ha hb hab (h a ha) (h b hb)

theorem not_modalVariation_of_box_empty (h : □[R] (fun v => witnesses D Q v = ∅) w) :
    ¬ ModalVariation R w D Q :=
  fun ⟨v, hv, v', hv', hne⟩ => hne ((h v hv).trans (h v' hv').symm)

end Witnesses

/-! ### Exhaustification against the possibility of each member

The possibility of the claim is the disjunction of the possibilities of the members of the domain,
so when those are separated, each possible alone at some world and all together at some world,
the theorems on exhaustifying a disjunction against its disjuncts apply: innocent exclusion is
vacuous (`exhIE_singletons_eq`) and innocent inclusion yields free choice without
pre-exhaustification (`exhII_singletons_eq_freeChoice`). -/

section Witnessing

variable {R D Q}

theorem setOf_claim (S : Finset E) : {u | claim Q S u} = ⋃ x ∈ S, {u | Q u x} := by
  ext; simp [claim]

/-- The possibility of the claim is the union of the possibilities of the members, since
possibility is a preimage and preimages preserve unions. -/
theorem setOf_diamond_claim (S : Finset E) :
    {v | ◇[R] (claim Q S) v} = ⋃ x ∈ S, {v | ◇[R] (Q · x) v} := by
  ext v
  simp only [diamond_iff_mem_preimage, setOf_claim, preimage_iUnion, Set.mem_iUnion, Set.mem_ofPred_eq]

theorem diamond_claim_iff {S : Finset E} {v : W'} :
    ◇[R] (claim Q S) v ↔ ∃ x ∈ S, ◇[R] (Q · x) v := by
  simpa only [Set.mem_iUnion₂, Set.mem_ofPred_eq, exists_prop] using
    Set.ext_iff.1 (setOf_diamond_claim S) v

theorem exhIE_singletons_eq (h : Separating D fun x ↦ {v | ◇[R] (Q · x) v}) :
    exhᴵᴱ ((fun x ↦ {v | ◇[R] (Q · x) v}) '' ↑D) {v | ◇[R] (claim Q D) v} =
      {v | ◇[R] (claim Q D) v} := by
  rw [setOf_diamond_claim]
  exact exhIE_image h.single

/-- Against the possibility of each member, innocent exclusion and inclusion strengthens the
possibility of the claim exactly to free choice, without pre-exhaustification. -/
theorem exhII_singletons_eq_freeChoice (h : Separating D fun x ↦ {v | ◇[R] (Q · x) v})
    (hD : D.Nonempty) :
    exhᴵᴱ⁺ᴵᴵ ((fun x ↦ {v | ◇[R] (Q · x) v}) '' ↑D) {v | ◇[R] (claim Q D) v} =
      {w | FreeChoice R w D Q} := by
  rw [setOf_diamond_claim, exhII_image h hD]
  ext w
  simp [FreeChoice]

end Witnessing

/-! ### Subdomain alternatives -/

/-- Which subdomains of the domain an item competes with. -/
inductive Subdomains
  /-- Every nonempty proper subdomain, for a domain widener. -/
  | proper
  /-- The singleton subdomains, for an anti-singleton item. -/
  | singletons
  deriving DecidableEq

variable [DecidableEq E]

/-- The subdomain alternatives of `D`. -/
def subdomainAlternatives : Subdomains → Finset E → Finset (Finset E)
  | .singletons, D => D.image ({·})
  | .proper, D => Finset.Ioo ∅ D

theorem subdomainAlternatives_singletons_subset (hD : 1 < D.card) :
    subdomainAlternatives .singletons D ⊆ subdomainAlternatives .proper D := by
  intro S hS
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hS
  refine Finset.mem_Ioo.2 ⟨Finset.empty_ssubset.2 (Finset.singleton_nonempty a),
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 ha, fun h => ?_⟩⟩
  simp [← h] at hD

/-- The negated pre-exhaustified alternative for `S`: if `S` is possible, so is the rest
of the domain. -/
def AntiExhaustivity (S : Finset E) : Prop :=
  ◇[R] (claim Q S) w → ◇[R] (claim Q ↑(D \ S)) w

/-- For a singleton, anti-exhaustivity denies that its member is the only possible member of the
domain, the possibility of that member exhaustified against the possibility of each other one. -/
theorem antiExhaustivity_singleton_iff {a : E} :
    AntiExhaustivity R w D Q {a} ↔
      ¬ (◇[R] (Q · a) w ∧ ∀ x ∈ D, ◇[R] (Q · x) w → x = a) := by
  simp only [AntiExhaustivity, claim, Diamond, Finset.mem_coe, Finset.mem_singleton,
    exists_eq_left, Finset.mem_sdiff, not_and, not_forall]
  exact ⟨fun h hv ↦ let ⟨v, hv', x, ⟨hx, hxa⟩, hq⟩ := h hv; ⟨x, hx, ⟨v, hv', hq⟩, hxa⟩,
    fun h hv ↦ let ⟨x, hx, ⟨v, hv', hq⟩, hxa⟩ := h hv; ⟨v, hv', x, ⟨hx, hxa⟩, hq⟩⟩

theorem exists_singleton_of_diamond (h : ◇[R] (claim Q D) w) :
    ∃ S ∈ subdomainAlternatives .singletons D, ◇[R] (claim Q S) w :=
  let ⟨v, hv, a, ha, hqa⟩ := h
  ⟨{a}, Finset.mem_image_of_mem _ ha, v, hv, a, Finset.mem_singleton_self a, hqa⟩

theorem two_of_singletons (h : ◇[R] (claim Q D) w)
    (hs : ∀ S ∈ subdomainAlternatives .singletons D, AntiExhaustivity R w D Q S) :
    ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ ◇[R] (Q · a) w ∧ ◇[R] (Q · b) w := by
  obtain ⟨v, hv, a, ha, hqa⟩ := h
  obtain ⟨v', hv', b, hb, hqb⟩ :=
    hs {a} (Finset.mem_image_of_mem _ ha) ⟨v, hv, a, Finset.mem_singleton_self a, hqa⟩
  obtain ⟨hbD, hba⟩ := Finset.mem_sdiff.1 hb
  exact ⟨a, ha, b, hbD, fun h => hba (h ▸ Finset.mem_singleton_self a), ⟨v, hv, hqa⟩,
    ⟨v', hv', hqb⟩⟩

theorem modalVariation_of_singletons [∀ v, DecidablePred (Q v)] (hU : Uniqueness R w D Q)
    (h : ◇[R] (claim Q D) w)
    (hs : ∀ S ∈ subdomainAlternatives .singletons D, AntiExhaustivity R w D Q S) :
    ModalVariation R w D Q :=
  let ⟨_, ha, _, hb, hab, pa, pb⟩ := two_of_singletons R w D Q h hs
  modalVariation_of_two R w D Q hU ha hb hab pa pb

theorem modalVariation_of_box [∀ v, DecidablePred (Q v)] (hw : ∃ v, w ~[R] v)
    (h : □[R] (claim Q D) w)
    (hc : ∀ S ∈ subdomainAlternatives .singletons D, ¬ □[R] (claim Q S) w) :
    ModalVariation R w D Q := by
  obtain ⟨v, hv⟩ := hw
  obtain ⟨a, ha, hqa⟩ := h v hv
  have := hc {a} (Finset.mem_image_of_mem _ ha)
  simp only [Box, claim, Finset.mem_coe, Finset.mem_singleton, exists_eq_left, not_forall] at this
  obtain ⟨v', hv', hna⟩ := this
  exact ⟨v, hv, v', hv', fun h =>
    hna (Finset.mem_filter.1 (h ▸ Finset.mem_filter.2 ⟨ha, hqa⟩ : a ∈ witnesses D Q v')).2⟩

/-! ### Pre-exhaustified subdomain alternatives

Innocently pre-exhaustifying the possibility of a subdomain against every subdomain alternative
denies the rest of the domain, so negating it is anti-exhaustivity (`notMem_exhIE_subdomain_iff`)
and negating them all yields free choice (`freeChoice_of_forall_notMem_exhIE`). Without innocent
exclusion the pre-exhaustification is contradictory (`exh_subdomain_eq_empty`). Both hold of any
separated family of sets and the unions of its subfamilies; the possibilities of the members are
one such family, since the possibility of the claim is their union (`setOf_diamond_claim`). -/

section Rich

variable {R w D Q} {S₀ : Finset E}

theorem mem_subdomainAlternatives_proper {S : Finset E} :
    S ∈ subdomainAlternatives .proper D ↔ S ⊆ D ∧ S.Nonempty ∧ S ≠ D := by
  rw [subdomainAlternatives, Finset.mem_Ioo, Finset.empty_ssubset, Finset.ssubset_iff_subset_ne]
  tauto

theorem singleton_mem_subdomainAlternatives_proper (hS₀ : S₀ ∈ subdomainAlternatives .proper D)
    {y : E} (hy : y ∈ D) : {y} ∈ subdomainAlternatives .proper D := by
  obtain ⟨hsub, ⟨x, hx⟩, hne⟩ := mem_subdomainAlternatives_proper.1 hS₀
  refine mem_subdomainAlternatives_proper.2 ⟨Finset.singleton_subset_iff.2 hy, ⟨y, by simp⟩, ?_⟩
  rintro rfl
  exact hne (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2
    ((Finset.mem_singleton.1 (hsub hx)) ▸ hx)))

section Family

variable {p : E → Set W'}

/-- Innocently exhaustifying the union of a subfamily against the union of every proper subfamily
denies the rest of the family, when the family is separated. -/
theorem mem_exhIE_biUnion_subdomain_iff (h : Separating D p)
    (hS₀ : S₀ ∈ subdomainAlternatives .proper D) :
    w ∈ exhᴵᴱ ((fun S : Finset E ↦ ⋃ x ∈ S, p x) '' ↑(subdomainAlternatives .proper D))
        (⋃ x ∈ S₀, p x) ↔
      w ∈ ⋃ x ∈ S₀, p x ∧ w ∉ ⋃ x ∈ D \ S₀, p x := by
  set A : Finset E → Set W' := fun S : Finset E ↦ ⋃ x ∈ S, p x
  set P : Set (Finset E) := ↑(subdomainAlternatives .proper D)
  have hP : ∀ {S}, S ∈ P → S ⊆ D := fun h ↦ (mem_subdomainAlternatives_proper.1 h).1
  have hS₀D := hP hS₀
  have hAsing : ∀ {y v}, y ∈ D → v ∈ p y →
      A {y} ∈ satisfied (A '' P) v := fun {y} {_} hy hyv ↦
    ⟨⟨{y}, singleton_mem_subdomainAlternatives_proper hS₀ hy, rfl⟩,
      Set.mem_iUnion₂.2 ⟨_, Finset.mem_singleton_self _, hyv⟩⟩
  have key : ∀ S ∈ P, A S ∈ ⋃₀ {M | Minimal (· ∈ (satisfied (A '' P)) '' A S₀) M} ↔
      ∃ x ∈ S, x ∈ S₀ := by
    intro S hS
    constructor
    · rintro ⟨_, ⟨⟨v, hvφ, rfl⟩, hmin⟩, -, hvS⟩
      obtain ⟨y, hyS₀, hyv⟩ := Set.mem_iUnion₂.1 hvφ
      obtain ⟨u, hu⟩ := h.single _ (hS₀D hyS₀)
      have huφ : u ∈ A S₀ := Set.mem_iUnion₂.2 ⟨y, hyS₀, (hu y (hS₀D hyS₀)).2 rfl⟩
      have hle := hmin ⟨u, huφ, rfl⟩ fun a ⟨⟨T, hT, hTa⟩, hua⟩ ↦ by
        subst hTa
        obtain ⟨z, hzT, hzu⟩ := Set.mem_iUnion₂.1 hua
        obtain rfl := (hu z (hP hT hzT)).1 hzu
        exact ⟨⟨T, hT, rfl⟩, Set.mem_iUnion₂.2 ⟨z, hzT, hyv⟩⟩
      obtain ⟨z, hzS, hzu⟩ := Set.mem_iUnion₂.1 (hle ⟨⟨S, hS, rfl⟩, hvS⟩).2
      obtain rfl := (hu z (hP hS hzS)).1 hzu
      exact ⟨z, hzS, hyS₀⟩
    · rintro ⟨x, hxS, hxS₀⟩
      obtain ⟨v, hv⟩ := h.single _ (hS₀D hxS₀)
      have hvx : v ∈ p x := (hv x (hS₀D hxS₀)).2 rfl
      refine ⟨_, ⟨⟨v, Set.mem_iUnion₂.2 ⟨x, hxS₀, hvx⟩, rfl⟩, ?_⟩,
        ⟨⟨S, hS, rfl⟩, Set.mem_iUnion₂.2 ⟨x, hxS, hvx⟩⟩⟩
      rintro _ ⟨u, hu, rfl⟩ hle a ⟨⟨T, hT, hTa⟩, hva⟩
      subst hTa
      obtain ⟨y, hyS₀, hyu⟩ := Set.mem_iUnion₂.1 hu
      obtain ⟨z, hz, hzv⟩ := Set.mem_iUnion₂.1 (hle (hAsing (hS₀D hyS₀) hyu)).2
      rw [Finset.mem_singleton] at hz
      subst hz
      obtain rfl := (hv z (hS₀D hyS₀)).1 hzv
      obtain ⟨t, htT, htv⟩ := Set.mem_iUnion₂.1 hva
      obtain rfl := (hv t (hP hT htT)).1 htv
      exact ⟨⟨T, hT, rfl⟩, Set.mem_iUnion₂.2 ⟨t, htT, hyu⟩⟩
  rw [mem_exhIE_iff_subset_sUnion]
  refine and_congr Iff.rfl ⟨fun hw hd ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨z, hz, hzw⟩ := Set.mem_iUnion₂.1 hd
    obtain ⟨hzD, hzS₀⟩ := Finset.mem_sdiff.1 hz
    obtain ⟨x, hx, hxS₀⟩ := (key {z} (singleton_mem_subdomainAlternatives_proper hS₀ hzD)).1
      (hw (hAsing hzD hzw))
    exact hzS₀ (Finset.mem_singleton.1 hx ▸ hxS₀)
  · rintro _ ⟨⟨T, hT, rfl⟩, hwT⟩
    refine (key T hT).2 ?_
    obtain ⟨z, hzT, hzw⟩ := Set.mem_iUnion₂.1 hwT
    exact ⟨z, hzT, not_not.1 fun hz ↦
      hw (Set.mem_iUnion₂.2 ⟨z, Finset.mem_sdiff.2 ⟨hP hT hzT, hz⟩, hzw⟩)⟩

/-- Exhaustifying the union of a subfamily with two members against the union of every proper
subfamily, without innocent exclusion, is contradictory when the family is separated. -/
theorem exh_biUnion_subdomain_eq_empty (h : Separating D p)
    (hS₀ : S₀ ∈ subdomainAlternatives .proper D) (h2 : 1 < S₀.card) :
    exh ((fun S : Finset E ↦ ⋃ x ∈ S, p x) '' ↑(subdomainAlternatives .proper D))
      (⋃ x ∈ S₀, p x) = ∅ := by
  set A : Finset E → Set W' := fun S : Finset E ↦ ⋃ x ∈ S, p x
  have hS₀D := (mem_subdomainAlternatives_proper.1 hS₀).1
  refine Set.not_nonempty_iff_eq_empty.1 fun hne ↦ ?_
  obtain ⟨_, ⟨v, hvφ, rfl⟩, hleast⟩ := exh_nonempty_iff.1 hne
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2
  obtain ⟨z, hzS₀, hzv⟩ := Set.mem_iUnion₂.1 hvφ
  have hz : A {z} ∈ satisfied (A '' ↑(subdomainAlternatives .proper D)) v :=
    ⟨⟨{z}, singleton_mem_subdomainAlternatives_proper hS₀ (hS₀D hzS₀), rfl⟩,
      Set.mem_iUnion₂.2 ⟨z, Finset.mem_singleton_self z, hzv⟩⟩
  have only : ∀ t ∈ S₀, z = t := fun t ht ↦ by
    obtain ⟨u, hu⟩ := h.single _ (hS₀D ht)
    obtain ⟨z', hz', hz'u⟩ := Set.mem_iUnion₂.1
      (hleast ⟨u, Set.mem_iUnion₂.2 ⟨t, ht, (hu t (hS₀D ht)).2 rfl⟩, rfl⟩ hz).2
    rw [Finset.mem_singleton] at hz'
    exact hz' ▸ (hu z' (hz' ▸ hS₀D hzS₀)).1 hz'u
  exact hxy ((only x hx).symm.trans (only y hy))

end Family

theorem mem_exhIE_subdomain_iff (h : Separating D fun x ↦ {v | ◇[R] (Q · x) v})
    (hS₀ : S₀ ∈ subdomainAlternatives .proper D) :
    w ∈ exhᴵᴱ ((fun S : Finset E ↦ {v | ◇[R] (claim Q S) v}) '' ↑(subdomainAlternatives .proper D))
        {v | ◇[R] (claim Q S₀) v} ↔
      ◇[R] (claim Q S₀) w ∧ ¬ ◇[R] (claim Q ↑(D \ S₀)) w := by
  have key := mem_exhIE_biUnion_subdomain_iff (w := w) h hS₀
  simp only [← setOf_diamond_claim] at key
  exact key

/-- Where the claim is possible, Free Choice is anti-exhaustivity for every proper subdomain, since
both are the antiexhaustive enrichment of the possibility of the claim. -/
theorem freeChoice_iff_forall_antiExhaustivity (h : ◇[R] (claim Q D) w) :
    FreeChoice R w D Q ↔ ∀ S ∈ subdomainAlternatives .proper D, AntiExhaustivity R w D Q S := by
  have key := mem_antiExh_biUnion_iff (fun x ↦ {v | ◇[R] (Q · x) v}) (D := D) (w := w)
  rw [antiExh_biUnion _ (let ⟨_, _, x, hx, _⟩ := h; ⟨x, hx⟩)] at key
  simp only [Set.mem_iInter₂, Set.mem_iUnion₂, Set.mem_ofPred_eq, exists_prop,
    ← diamond_claim_iff, h, true_and] at key
  rw [FreeChoice]
  simp only [Finset.mem_coe]
  rw [key]
  exact forall_congr' fun S ↦ by
    rw [mem_subdomainAlternatives_proper, Finset.ssubset_iff_subset_ne, AntiExhaustivity]; tauto

/-- Negating the innocent pre-exhaustification of a proper subdomain is its anti-exhaustivity,
when the possibilities of the members are separated. -/
theorem notMem_exhIE_subdomain_iff (h : Separating D fun x ↦ {v | ◇[R] (Q · x) v})
    (hS₀ : S₀ ∈ subdomainAlternatives .proper D) :
    w ∉ exhᴵᴱ ((fun S : Finset E ↦ {v | ◇[R] (claim Q S) v}) '' ↑(subdomainAlternatives .proper D))
        {v | ◇[R] (claim Q S₀) v} ↔ AntiExhaustivity R w D Q S₀ := by
  rw [mem_exhIE_subdomain_iff h hS₀, AntiExhaustivity]
  tauto

theorem freeChoice_of_forall_notMem_exhIE (h : Separating D fun x ↦ {v | ◇[R] (Q · x) v})
    (hw : ◇[R] (claim Q D) w)
    (hs : ∀ S ∈ subdomainAlternatives .proper D,
      w ∉ exhᴵᴱ
        ((fun S : Finset E ↦ {v | ◇[R] (claim Q S) v}) '' ↑(subdomainAlternatives .proper D))
        {v | ◇[R] (claim Q S) v}) :
    FreeChoice R w D Q :=
  (freeChoice_iff_forall_antiExhaustivity hw).2 fun S hS ↦
    (notMem_exhIE_subdomain_iff h hS).1 (hs S hS)

/-- Exhaustifying the possibility of a subdomain with two members against every subdomain
alternative without innocent exclusion is contradictory, when the possibilities of the members
are separated. -/
theorem exh_subdomain_eq_empty (h : Separating D fun x ↦ {v | ◇[R] (Q · x) v})
    (hS₀ : S₀ ∈ subdomainAlternatives .proper D) (h2 : 1 < S₀.card) :
    exh ((fun S : Finset E ↦ {v | ◇[R] (claim Q S) v}) '' ↑(subdomainAlternatives .proper D))
      {v | ◇[R] (claim Q S₀) v} = ∅ := by
  have key := exh_biUnion_subdomain_eq_empty h hS₀ h2
  simp only [← setOf_diamond_claim] at key
  exact key

end Rich

/-! ### Decidability -/

section Decidable

variable [Fintype W] [∀ v v', Decidable (v ~[R] v')] [∀ v, DecidablePred (Q v)]

instance (S : Finset E) (v : W) : Decidable (claim Q S v) :=
  inferInstanceAs (Decidable (∃ x ∈ S, _))

instance : Decidable (FreeChoice R w D Q) := inferInstanceAs (Decidable (∀ x ∈ D, _))

instance [DecidableEq W] : Decidable (ModalVariation R w D Q) :=
  inferInstanceAs (Decidable (∃ v, w ~[R] v ∧ ∃ v', w ~[R] v' ∧ _ ≠ _))

instance : Decidable (Uniqueness R w D Q) := inferInstanceAs (Decidable (□[R] _ w))

instance (S : Finset E) : Decidable (AntiExhaustivity R w D Q S) :=
  inferInstanceAs (Decidable (_ → _))

end Decidable

end Exhaustification
