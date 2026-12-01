module

public import Linglib.Semantics.Exhaustification.Relevance
public import Linglib.Semantics.Alternatives.Restriction
public import Linglib.Semantics.Exhaustification.Presuppositional
public import Linglib.Semantics.Focus.Particles
public import Linglib.Semantics.Presupposition.Context
public import Linglib.Semantics.Quantifier.Exceptive
public import Linglib.Data.Examples.Crnic2026b
public import Mathlib.Order.Concept

/-!
# Crnič (2026): On the variable strength of *only*

A sentence has an exhaustive inference over a resource domain: no innocently excludable focus
alternative in the domain holds. On the distributed analysis *only* asserts the exhaustive
inference of its prejacent, and a presuppositional `exh` above it presupposes the exhaustive
inference of the *only*-sentence over a domain of its own. The positive inference of *only* is
that presupposition, so it varies with the domain of `exh`: over every alternative it is the
prejacent, and over one alternative built outside the domain of *only* it is that some
alternative in the domain of *only* holds.

Three constraints bear on the domain of `exh`. The Economy Constraint requires that the sister of
`exh` not entail the sentence with it. The Informativity Constraint requires the assertion to be
false somewhere in the context where the presupposition holds. The Weakening Constraint, ranked
below Informativity, excludes a domain when some larger one conveys no more after accommodation.
A domain of excludable alternatives satisfies it exactly when it contains every excludable
alternative that the sentence over that domain already conveys to be false. For an atomic
prejacent these domains are the empty one, which Economy excludes, and the full one. A plural
prejacent has others, with weaker presuppositions.

## Main definitions

* `Crnic2026b.exhaustiveInference`: the exhaustive inference of a sentence over a resource domain.
* `Crnic2026b.only`, `Crnic2026b.pex`: *only* and the presuppositional `exh`.
* `Crnic2026b.Economy`, `Crnic2026b.Weakening`: the constraints on the domain of `exh`.

## Implementation notes

* A world is the set of atoms that hold, the guests at the party or the ranks Gal holds, so the
  alternative that every atom of a plurality holds is the principal upper set of the plurality.
  Focus alternatives and resource domains are sets of pluralities, and the domain of `exh` is the
  set of pluralities its alternatives are built on.
* Each sentence here is built on a plurality that is its least world: it verifies only the
  alternatives the sentence entails. For such a sentence innocent exclusion is exclusion, and the
  exhaustive inference holds at the worlds whose true alternatives in the domain all hold at the
  least world. *Only* and `exh` are stated with innocent exclusion and computed through this.
* `exh` is partial, undefined where its presupposition fails. Under the Strong Kleene entry of
  Bassi, Del Pinal and Sauerland, which is false wherever its prejacent is, *Not only Gal was at
  the party* would not presuppose that Gal was there.
* The Weakening Constraint is irredundancy of the domain among the domains of excludable
  alternatives. Adding an alternative that is not excludable changes nothing, so a comparison with
  every larger set of alternatives would exclude each domain that lacks one.
* The Economy Constraint is stated for the presuppositional `exh`: its sister must not entail the
  accommodated meaning of the result. The empty domain violates it.
* The focus alternatives to a name are all the pluralities. Among them, the alternative to
  *someone but Gal* built on everyone but Gal says that Gal was there and is innocently excludable,
  so `exh` over that sentence satisfies Economy. The same plurality is what makes the
  presupposition of *no one but Gal* its prejacent. Over alternatives built on atoms neither
  holds, and the unacceptability of *someone but Gal* is paired with Economy over those.
* For *Gal was at the party* with the plural alternatives, every alternative the prejacent does not
  entail is innocently excludable, *Gal and Tal were at the party* among them.
* Relevance over the context is closure under the Boolean operations over the subtype of the
  context, with each *only*-alternative restricted to it by preimage.
* The ranking of Informativity over Weakening is not a separate object. The resolution of *Gal is
  only a grad student* is characterized by Economy, Informativity and relevance, and each domain
  satisfying the first two violates Weakening.

## TODO

* The sufficiency modal constructions, embedded exhaustification, the integrated rivals, the
  conjunctive closure of the alternatives, and the exceptives with weak presuppositions.
* The rows for the positive inferences of *only* are not read by a theorem.

## References

* [crnic-2026b]
* [crnic-2024]
* [crnic-2026a]
* [horn-1969]
* [horn-1996]
* [bassi-delpinal-sauerland-2021]
* [crnic-chemla-fox-2015]
* [doron-wehbe-2022]
* [von-fintel-1993]
* [rooth-1992]
* [fox-katzir-2011]
-/

@[expose] public section

namespace Crnic2026b

open Exhaustification Alternatives Set

/-! ### The exhaustive inference -/

section Exhaustive

variable {ι W : Type*} (F R : Set ι) (S : ι → Set W)

/-- The exhaustive inference of the sentence `S X`, whose focus alternatives are the `S Y` for
`Y ∈ F`, over the resource domain `R`: no innocently excludable alternative built on a member of
`R` holds. -/
def exhaustiveInference (X : ι) : Set W := excludesIE (S '' F) (S X) (S '' R)

/-- (9): `exh` over the sentence `S X` presupposes its exhaustive inference over the domain `R`
and asserts `S X`: `pex^{IE}` over the alternatives `S Y` for `Y ∈ F`. -/
noncomputable abbrev pex (X : ι) : W → Trivalent := pexIE (S '' F) (S X) (S '' R)

/-- (108): the Economy Constraint licenses `exh` only where its sister does not entail the
accommodated meaning of the result. -/
def Economy (X : ι) : Prop := ¬ S X ⊆ Trivalent.posExt (pex F R S X)

variable {F R S} {X Y : ι} {x w : W}

theorem mem_exhaustiveInference (hx : x ∈ exh (S '' F) (S X)) :
    w ∈ exhaustiveInference F R S X ↔ ∀ Y ∈ F, S Y ∈ S '' R → w ∈ S Y → x ∈ S Y := by
  simp only [exhaustiveInference, mem_excludesIE_iff_of_mem_exh hx, forall_mem_image]

theorem mem_exhaustiveInference_of_subset (hx : x ∈ exh (S '' F) (S X)) (hR : R ⊆ F) :
    w ∈ exhaustiveInference F R S X ↔ ∀ Y ∈ R, w ∈ S Y → x ∈ S Y := by
  refine (mem_exhaustiveInference hx).trans ⟨fun h Y hY ↦ h Y (hR hY) (mem_image_of_mem S hY), ?_⟩
  rintro h Y' - ⟨Y, hY, he⟩ hw
  rw [← he] at hw ⊢
  exact h Y hY hw

theorem mem_IE_iff (hx : x ∈ exh (S '' F) (S X)) (hY : Y ∈ F) :
    S Y ∈ IE (S '' F) (S X) ↔ x ∉ S Y :=
  mem_IE_iff_notMem_of_mem_exh hx (mem_image_of_mem S hY)

open Classical in
theorem pex_eq_condEvent (hx : x ∈ exh (S '' F) (S X)) (hR : R ⊆ F) :
    pex F R S X = Trivalent.condEvent (fun w ↦ ∀ Y ∈ R, w ∈ S Y → x ∈ S Y) (· ∈ S X) := by
  funext w
  have h (w : W) : w ∈ excludesIE (S '' F) (S X) (S '' R) ↔ ∀ Y ∈ R, w ∈ S Y → x ∈ S Y :=
    mem_exhaustiveInference_of_subset hx hR
  simp only [pexIE, Trivalent.condEvent_apply, h]

theorem mem_posExt_pex :
    w ∈ Trivalent.posExt (pex F R S X) ↔ w ∈ exhaustiveInference F R S X ∧ w ∈ S X :=
  pexIE_eq_true_iff

theorem not_economy_empty : ¬ Economy F ∅ S X := fun h ↦
  h fun _ hw ↦ pexIE_eq_true_iff.2 ⟨by simp, hw⟩

end Exhaustive

section Iterated

variable {W : Type*} {F C : Set W} {S : W → Set W} {X Y : W}

theorem self_mem_exhaustiveInference (hX : X ∈ exh (S '' F) (S X)) :
    X ∈ exhaustiveInference F C S X :=
  (mem_exhaustiveInference hX).2 fun _ _ _ h ↦ h

theorem exhaustiveInference_subset_iff (hX : X ∈ exh (S '' F) (S X))
    (hY : Y ∈ exh (S '' F) (S Y)) :
    exhaustiveInference F C S X ⊆ exhaustiveInference F C S Y ↔ X ∈ exhaustiveInference F C S Y :=
  ⟨fun h ↦ h (self_mem_exhaustiveInference hX), fun h _ hw ↦
    (mem_exhaustiveInference hY).2 fun Z hZ hZC hwZ ↦
    (mem_exhaustiveInference hY).1 h Z hZ hZC ((mem_exhaustiveInference hX).1 hw Z hZ hZC hwZ)⟩

-- a sentence built on its least world has an exhaustive inference built on its least world
theorem self_mem_exh_exhaustiveInference (hS : ∀ X, X ∈ exh (S '' F) (S X)) (X : W) :
    X ∈ exh (exhaustiveInference F C S '' F) (exhaustiveInference F C S X) :=
  ⟨self_mem_exhaustiveInference (hS X), by
    rintro _ ⟨Y, -, rfl⟩ hY
    exact (exhaustiveInference_subset_iff (hS X) (hS Y)).2 hY⟩

end Iterated

/-! ### Pluralities and the distributed *only* -/

section Distributed

variable {α : Type*} (F C R : Set (Finset α))

/-- (8): *only*, over the focus alternatives `F` with resource domain `C`, asserts the exhaustive
inference of its prejacent, that every atom of the plurality `X` holds. -/
def only (X : Finset α) : Set (Finset α) := exhaustiveInference F C Ici X

/-- (10): `exh` over the *only*-sentence. -/
noncomputable abbrev exhOnly (X : Finset α) : Finset α → Trivalent := pex F R (only F C) X

variable {F C} in
theorem mem_exh_Ici (X : Finset α) : X ∈ exh (Ici '' F) (Ici X) :=
  ⟨mem_Ici.2 le_rfl, by rintro _ ⟨Z, -, rfl⟩ hZ; exact Ici_subset_Ici.2 hZ⟩

variable {F} in
-- (6b)
theorem mem_IE_Ici_iff {X Y : Finset α} (hY : Y ∈ F) :
    (Ici Y) ∈ IE (Ici '' F) (Ici X) ↔ ¬ Y ⊆ X :=
  mem_IE_iff (mem_exh_Ici X) hY

variable {F C} {X Y w : Finset α}

theorem mem_only : w ∈ only F C X ↔ ∀ Z ∈ F ∩ C, Z ⊆ w → Z ⊆ X := by
  simp only [only, mem_exhaustiveInference (mem_exh_Ici X), Ici_injective.mem_set_image,
    mem_inter_iff, and_imp, mem_Ici]

theorem mem_only_of_subset (hC : C ⊆ F) : w ∈ only F C X ↔ ∀ Z ∈ C, Z ⊆ w → Z ⊆ X := by
  rw [mem_only, inter_eq_right.2 hC]

theorem only_eq_excludes (hC : C ⊆ F) : only F C X = excludes (Ici '' C) (Ici X) := by
  ext w
  simp [mem_only_of_subset hC]

theorem self_mem_only : X ∈ only F C X := self_mem_exhaustiveInference (mem_exh_Ici X)

theorem empty_mem_only : ∅ ∈ only F C X :=
  mem_only.2 fun _ _ hZ ↦ Finset.subset_empty.1 hZ ▸ Finset.empty_subset X

theorem isLowerSet_only : IsLowerSet (only F C X) := fun _ _ hvw hw ↦
  mem_only.2 fun Z hZ hZv ↦ mem_only.1 hw Z hZ (hZv.trans hvw)

theorem only_subset_only_iff : only F C X ⊆ only F C Y ↔ X ∈ only F C Y :=
  exhaustiveInference_subset_iff (mem_exh_Ici X) (mem_exh_Ici Y)

theorem mem_exh_only : X ∈ exh (only F C '' F) (only F C X) :=
  self_mem_exh_exhaustiveInference mem_exh_Ici X

-- (12b)
theorem mem_IE_only_iff (hY : Y ∈ F) :
    (only F C Y) ∈ IE (only F C '' F) (only F C X) ↔ X ∉ only F C Y :=
  mem_IE_iff mem_exh_only hY

open Classical in
theorem exhOnly_eq_condEvent (hR : R ⊆ F) :
    exhOnly F C R X =
      Trivalent.condEvent (fun w ↦ ∀ Y ∈ R, w ∈ only F C Y → X ∈ only F C Y) (· ∈ only F C X) :=
  pex_eq_condEvent mem_exh_only hR

theorem exhOnly_ne_undefined_iff (hR : R ⊆ F) :
    exhOnly F C R X w ≠ .undefined ↔ ∀ Y ∈ R, w ∈ only F C Y → X ∈ only F C Y := by
  simp [exhOnly_eq_condEvent R hR]

theorem exhOnly_eq_true_iff (hR : R ⊆ F) :
    exhOnly F C R X w = .true ↔ (∀ Y ∈ R, w ∈ only F C Y → X ∈ only F C Y) ∧ w ∈ only F C X := by
  simp [exhOnly_eq_condEvent R hR]

theorem exhOnly_eq_false_iff (hR : R ⊆ F) :
    exhOnly F C R X w = .false ↔ (∀ Y ∈ R, w ∈ only F C Y → X ∈ only F C Y) ∧ w ∉ only F C X := by
  simp [exhOnly_eq_condEvent R hR]

variable (F C) in
/-- The pluralities on which the excludable alternatives of the *only*-sentence are built. -/
def excludable (X : Finset α) : Set (Finset α) := {Y ∈ F | X ∉ only F C Y}

-- (32): the domain of `exh` matters only through its excludable alternatives
theorem exhOnly_inter_excludable (hR : R ⊆ F) :
    exhOnly F C (R ∩ excludable F C X) X = exhOnly F C R X := by
  rw [exhOnly_eq_condEvent _ (inter_subset_left.trans hR), exhOnly_eq_condEvent R hR]
  congr 1
  funext w
  exact propext ⟨fun h Y hY hw ↦ by_contra fun hX ↦ hX (h Y ⟨hY, hR hY, hX⟩ hw),
    fun h Y hY ↦ h Y hY.1⟩

theorem mem_posExt_exhOnly (hRE : R ⊆ excludable F C X) :
    w ∈ Trivalent.posExt (exhOnly F C R X) ↔ w ∈ only F C X ∧ ∀ Y ∈ R, w ∉ only F C Y := by
  rw [Trivalent.mem_posExt, exhOnly_eq_true_iff R (hRE.trans (sep_subset _ _)), and_comm]
  exact and_congr_right fun _ ↦ forall₂_congr fun Y hY ↦ imp_iff_not (hRE hY).2

-- (13): with the alternatives for everyone but an atom of the prejacent, `exh` presupposes it
theorem forall_mem_only_iff [Fintype α] [DecidableEq α] (hC : C ⊆ F)
    (hsingle : ∀ x ∈ X, {x} ∈ C) (hco : ∀ x ∈ X, Finset.univ.erase x ∈ F) :
    (∀ Y ∈ F, w ∈ only F C Y → X ∈ only F C Y) ↔ X ⊆ w := by
  refine ⟨fun h x hx ↦ by_contra fun hxw ↦ ?_, fun hXw Y _ hw ↦ isLowerSet_only hXw hw⟩
  have hw : w ∈ only F C (Finset.univ.erase x) := mem_only.2 fun Z _ hZw ↦
    Finset.subset_erase.2 ⟨Finset.subset_univ Z, fun hxZ ↦ hxw (hZw hxZ)⟩
  exact Finset.notMem_erase x _ (mem_only.1 (h _ (hco x hx) hw) {x} ⟨hC (hsingle x hx),
    hsingle x hx⟩ (Finset.singleton_subset_iff.2 hx) (Finset.mem_singleton_self x))

-- with every atom in the domain of *only*, the presupposition of `exh` is the prejacent only if
-- everyone but the atom of the prejacent is an alternative
theorem forall_mem_only_imp_iff [Fintype α] [DecidableEq α] (hC : C ⊆ F)
    (hsingle : ∀ a, {a} ∈ C) {g : α} :
    (∀ w, (∀ Y ∈ F, w ∈ only F C Y → {g} ∈ only F C Y) → g ∈ w) ↔ Finset.univ.erase g ∈ F := by
  refine ⟨fun h ↦ by_contra fun hF ↦ Finset.notMem_erase g Finset.univ
      (h (Finset.univ.erase g) fun Y hY hw ↦ ?_),
    fun hF w hw ↦ Finset.singleton_subset_iff.1 ((forall_mem_only_iff hC (X := {g})
      (fun x _ ↦ hsingle x) (by simpa using hF)).1 hw)⟩
  have hsub : Finset.univ.erase g ⊆ Y := fun a ha ↦ Finset.singleton_subset_iff.1
    ((mem_only_of_subset hC).1 hw {a} (hsingle a) (Finset.singleton_subset_iff.2 ha))
  have hg : g ∈ Y := by_contra fun hg ↦ hF <| by
    rwa [hsub.antisymm (Finset.subset_erase.2 ⟨Finset.subset_univ Y, hg⟩)]
  exact (mem_only_of_subset hC).2 fun Z _ hZ ↦ hZ.trans (Finset.singleton_subset_iff.2 hg)

/-- Without pruning, `exh` over the *only*-sentence presupposes the prejacent, and the sentence is
the entry of [horn-1969] for *only* on the entailment scale. -/
theorem exhOnly_eq_only [Fintype α] [DecidableEq α] (hX : X ∈ C) (hC : C ⊆ F)
    (hsingle : ∀ x ∈ X, {x} ∈ C) (hco : ∀ x ∈ X, Finset.univ.erase x ∈ F) :
    exhOnly F C F X = Focus.only (· ⊆ ·) (Ici '' C) id (Ici X) := by
  rw [Focus.only_subset_eq (mem_image_of_mem _ hX), exhOnly_eq_condEvent F subset_rfl,
    only_eq_excludes hC]
  congr 1
  funext w
  exact propext (forall_mem_only_iff hC hsingle hco)

open Classical in
/-- Pruning the domain of `exh` to one alternative outside the domain of *only* leaves the
presupposition that some alternative in the domain of *only* holds, the weak entry of
[horn-1996]. -/
theorem exhOnly_singleton_eq (hX : X ∈ C) (hC : C ⊆ F) (hY : Y ∈ F) (h : ∀ Z ∈ C, ¬ Z ⊆ Y) :
    exhOnly F C {Y} X = Trivalent.condEvent (· ∈ ⋃₀ (Ici '' C))
        (· ∈ excludes (Ici '' C) (Ici X)) := by
  rw [exhOnly_eq_condEvent _ (singleton_subset_iff.2 hY), only_eq_excludes hC]
  have hXY : X ∉ only F C Y := fun hm ↦ h X hX ((mem_only_of_subset hC).1 hm X hX subset_rfl)
  congr 1
  funext w
  apply propext
  simp only [mem_singleton_iff, forall_eq]
  rw [imp_iff_not hXY, mem_only_of_subset hC]
  simp only [not_forall, exists_prop, sUnion_image, mem_iUnion₂, mem_Ici]
  exact ⟨fun ⟨Z, hZ, hZw, _⟩ ↦ ⟨Z, hZ, hZw⟩, fun ⟨Z, hZ, hZw⟩ ↦ ⟨Z, hZ, hZw, h Z hZ⟩⟩

/-! ### The Weakening Constraint -/

variable (F C) in
/-- (56): the domain `R` of `exh` satisfies the Weakening Constraint when every larger domain of
excludable alternatives conveys more after accommodation. -/
def Weakening (X : Finset α) : Prop :=
  IsIrredundantRestriction (fun R ↦ Trivalent.posExt (exhOnly F C R X)) (excludable F C X) R

/-- A domain of excludable alternatives satisfies the Weakening Constraint exactly when it
contains every excludable alternative that is false wherever the sentence over that domain is
true. -/
theorem weakening_iff (hRE : R ⊆ excludable F C X) :
    Weakening F C R X ↔ excludable F C X ∩
      upperPolar (fun w Y ↦ w ∉ only F C Y) (Trivalent.posExt (exhOnly F C R X)) ⊆ R :=
  (isIrredundantRestriction_iff_of_forall_eq (p := only F C X) fun B hB ↦
    Set.ext fun _ ↦ mem_posExt_exhOnly B hB).trans (and_iff_right hRE)

theorem weakening_empty : Weakening F C ∅ X :=
  (weakening_iff ∅ (empty_subset _)).2 fun _ ⟨_, hpol⟩ ↦ absurd empty_mem_only
    (hpol ((mem_posExt_exhOnly ∅ (empty_subset _)).2 ⟨empty_mem_only, by simp⟩))

theorem posExt_exhOnly {x : α} (hR : R.Nonempty) (hRE : R ⊆ excludable F C {x}) :
    Trivalent.posExt (exhOnly F C R {x}) = Ici {x} ∩ only F C {x} := by
  ext w
  rw [Trivalent.mem_posExt, exhOnly_eq_true_iff R (hRE.trans (sep_subset _ _)), mem_inter_iff]
  refine and_congr_left fun hw ↦ ⟨fun h ↦ by_contra fun hxw ↦ ?_,
    fun hxw Y _ hwY ↦ isLowerSet_only hxw hwY⟩
  obtain ⟨Y, hY⟩ := hR
  refine (hRE hY).2 (h Y hY (mem_only.2 fun Z hZ hZw ↦ ?_))
  obtain rfl | rfl := Finset.subset_singleton_iff.1 (mem_only.1 hw Z hZ hZw)
  exacts [Finset.empty_subset _, absurd hZw hxw]

-- (57): for an atomic prejacent every nonempty domain conveys the same after accommodation
theorem weakening_singleton_iff {x : α} (hRE : R ⊆ excludable F C {x}) :
    Weakening F C R {x} ↔ R = ∅ ∨ R = excludable F C {x} := by
  obtain rfl | hR := R.eq_empty_or_nonempty
  · exact iff_of_true weakening_empty (.inl rfl)
  rw [or_iff_right hR.ne_empty]
  refine ⟨fun h ↦ by_contra fun hne ↦ h.2 _ (hRE.ssubset_of_ne hne) subset_rfl ?_, ?_⟩
  · beta_reduce
    rw [posExt_exhOnly R hR hRE, posExt_exhOnly _ (hR.mono hRE) subset_rfl]
  · rintro rfl
    exact ⟨subset_rfl, fun R' hlt hR' ↦ absurd (hlt.trans_subset hR') (ssubset_irrefl _)⟩

theorem economy_singleton_iff {x : α} (hRE : R ⊆ excludable F C {x}) :
    Economy F R (only F C) {x} ↔ R.Nonempty := by
  refine ⟨fun h ↦ nonempty_iff_ne_empty.2 fun hR ↦ not_economy_empty (hR ▸ h), fun hR h ↦ ?_⟩
  have := h (empty_mem_only (X := {x}))
  rw [posExt_exhOnly R hR hRE] at this
  exact Finset.singleton_ne_empty x (Finset.subset_empty.1 this.1)

-- (55): for an atomic prejacent with an excludable alternative, the full domain is the only
-- domain of excludable alternatives satisfying the Economy and Weakening Constraints
theorem economy_and_weakening_iff {x : α} (hE : (excludable F C {x}).Nonempty)
    (hRE : R ⊆ excludable F C {x}) :
    Economy F R (only F C) {x} ∧ Weakening F C R {x} ↔ R = excludable F C {x} := by
  rw [economy_singleton_iff R hRE, weakening_singleton_iff R hRE]
  exact ⟨fun ⟨hR, h⟩ ↦ h.resolve_left hR.ne_empty, fun h ↦ ⟨h ▸ hE, .inr h⟩⟩

end Distributed

/-! ### Exceptives -/

section Exceptive

variable {α : Type*} {F : Set (Finset α)} {A X w : Finset α}

open Quantifier Quantifier.Det

/-- (103b), (109): the determiner `Q` over the restrictor `A` minus the excepted plurality `X`. -/
def but (Q : Det α) (A X : Finset α) : Set (Finset α) :=
  Exceptive.subtraction Q (fun _ ↦ ↑A) (↑) ↑X

-- (102): *no `A` but `X`* is *only* over the pluralities within the restrictor
theorem but_no_eq_only (hF : ∀ a ∈ A, {a} ∈ F) : but no A X = only F {Z ∈ F | Z ⊆ A} X := by
  ext w
  rw [mem_only_of_subset (sep_subset _ _)]
  simp only [but, Exceptive.mem_subtraction, mem_ofPred_eq, no, and_imp]
  exact ⟨fun h Z _ hZA hZw a ha ↦ by_contra fun haX ↦ h ⟨hZA ha, haX⟩ (hZw ha),
    fun h a ⟨haA, haX⟩ haw ↦ haX (h {a} (hF a haA) (Finset.singleton_subset_iff.2 haA)
      (Finset.singleton_subset_iff.2 haw) (Finset.mem_singleton_self a))⟩

/-- Without pruning, `exh` over *no `A` but `X`* is true exactly where `X` is the exception set of
[von-fintel-1993], given that `X` lies within the restrictor. -/
theorem pex_but_no_eq_true_iff [Fintype α] [DecidableEq α]
    (hF : ∀ Z : Finset α, Z.Nonempty → Z ∈ F) (hXA : X ⊆ A)
    (hco : ∀ x ∈ X, (Finset.univ.erase x).Nonempty) :
    pex F F (but no A) X w = .true ↔ Exceptive.IsExceptionSet no (A : Set α) X w := by
  have hsingle : ∀ x ∈ X, {x} ∈ {Z ∈ F | Z ⊆ A} := fun x hx ↦
    ⟨hF _ (Finset.singleton_nonempty x), Finset.singleton_subset_iff.2 (hXA hx)⟩
  rw [show but no A = only F {Z ∈ F | Z ⊆ A} from funext fun _ ↦
    but_no_eq_only fun a _ ↦ hF _ (Finset.singleton_nonempty a)]
  change exhOnly F {Z ∈ F | Z ⊆ A} F X w = .true ↔ _
  rw [exhOnly_eq_true_iff F subset_rfl, forall_mem_only_iff (sep_subset _ _) hsingle
    fun x hx ↦ hF _ (hco x hx), mem_only_of_subset (sep_subset _ _),
    Exceptive.isExceptionSet_no_iff, Set.ext_iff]
  simp only [Set.mem_inter_iff, Finset.mem_coe, mem_sep_iff]
  refine ⟨fun ⟨hXw, h⟩ a ↦ ⟨fun ⟨haA, haw⟩ ↦ h {a} ⟨hF _ (Finset.singleton_nonempty a),
      Finset.singleton_subset_iff.2 haA⟩ (Finset.singleton_subset_iff.2 haw)
      (Finset.mem_singleton_self a), fun haX ↦ ⟨hXA haX, hXw haX⟩⟩,
    fun h ↦ ⟨fun a ha ↦ ((h a).2 ha).2, fun Z ⟨_, hZA⟩ hZw a ha ↦ (h a).1 ⟨hZA ha, hZw ha⟩⟩⟩

section Someone

variable [Fintype α] [DecidableEq α] {g : α}

omit [DecidableEq α] in
theorem mem_but_some_univ : w ∈ but Det.some Finset.univ X ↔ ∃ y ∈ w, y ∉ X :=
  ⟨fun ⟨y, ⟨_, hy⟩, hyw⟩ ↦ ⟨y, hyw, hy⟩, fun ⟨y, hyw, hy⟩ ↦ ⟨y, ⟨Finset.mem_univ y, hy⟩, hyw⟩⟩

theorem but_some_univ_erase : but Det.some Finset.univ (Finset.univ.erase g) = Ici {g} := by
  ext w
  simp [mem_but_some_univ]

-- (110b) with the plural alternatives of (12): *someone but everyone except `g`* is excludable
theorem mem_IE_but_some (hF : Finset.univ.erase g ∈ F) :
    (Ici {g}) ∈ IE (but Det.some Finset.univ '' F) (but Det.some Finset.univ {g}) := by
  have ha : Ici {g} ∈ but Det.some Finset.univ '' F := ⟨_, hF, but_some_univ_erase⟩
  rw [mem_IE_iff_exhMW_subset_compl _ _ _ ha]
  rintro u ⟨hu, hmin⟩ hgu
  have hv : u.erase g ∈ but Det.some Finset.univ {g} := by
    obtain ⟨x, hxu, hx⟩ := mem_but_some_univ.1 hu
    exact mem_but_some_univ.2 ⟨x, Finset.mem_erase.2 ⟨by simpa using hx, hxu⟩, hx⟩
  have h := hmin hv fun q ⟨hq, hqv⟩ ↦ ⟨hq, by
    obtain ⟨X, -, rfl⟩ := hq
    obtain ⟨x, hxv, hx⟩ := mem_but_some_univ.1 hqv
    exact mem_but_some_univ.2 ⟨x, Finset.mem_of_mem_erase hxv, hx⟩⟩
  exact Finset.notMem_erase g u ((h ⟨ha, hgu⟩).2 (Finset.mem_singleton_self g))

-- (107)–(110): with an alternative for each atom, `exh` over *someone but `g`* satisfies the
-- Economy Constraint exactly when everyone but `g` is an alternative to `g`
theorem economy_but_some_iff (hF : ∀ a, {a} ∈ F) {a : α} (hag : a ≠ g) :
    Economy F F (but Det.some Finset.univ) {g} ↔ Finset.univ.erase g ∈ F := by
  refine ⟨fun h ↦ by_contra fun hE ↦ h fun w hw ↦ ?_, fun hE h ↦ ?_⟩
  · refine mem_posExt_pex.2 ⟨?_, hw⟩
    rintro _ hIE ⟨X, hX, rfl⟩ hwX
    have hsub : Finset.univ.erase g ⊆ X := by
      intro z hz
      by_contra hzX
      refine (mem_IE_iff_exhMW_subset_compl _ _ _ (mem_image_of_mem _ hX)).1 hIE ?_
        (mem_but_some_univ.2 ⟨z, Finset.mem_singleton_self z, hzX⟩)
      refine mem_exhMW_iff_forall_le.2 ⟨mem_but_some_univ.2 ⟨z, Finset.mem_singleton_self z,
        by simpa using Finset.ne_of_mem_erase hz⟩, fun v hv hvz ↦ ?_⟩
      obtain ⟨y, hyv, -⟩ := mem_but_some_univ.1 hv
      have hvsub : v ⊆ {z} := fun u huv ↦ by_contra fun hu ↦ by
        obtain ⟨y', hy', hy''⟩ := mem_but_some_univ.1
          (hvz ⟨⟨{z}, hF z, rfl⟩, mem_but_some_univ.2 ⟨u, huv, hu⟩⟩).2
        exact hy'' hy'
      rw [(Finset.subset_singleton_iff.1 hvsub).resolve_left (Finset.ne_empty_of_mem hyv)]
    obtain ⟨y, hyw, hyX⟩ := mem_but_some_univ.1 hwX
    have hyg : y = g := by_contra fun hyg ↦
      hyX (hsub (Finset.mem_erase.2 ⟨hyg, Finset.mem_univ y⟩))
    exact hE (hsub.antisymm (Finset.subset_erase.2 ⟨Finset.subset_univ X, hyg ▸ hyX⟩) ▸ hX)
  · have hw : ({g, a} : Finset α) ∈ but Det.some Finset.univ {g} :=
      mem_but_some_univ.2 ⟨a, by simp, by simpa using hag⟩
    exact (mem_posExt_pex.1 (h hw)).1 _ (mem_IE_but_some hE) ⟨_, hE, but_some_univ_erase⟩
      (by simp)

-- the alternative that licenses `exh` over *someone but `g`* is the one on which the
-- presupposition of *no one but `g`* is its prejacent, (105)
theorem economy_but_some_iff_forall (hF : ∀ a, {a} ∈ F) {a : α} (hag : a ≠ g) :
    Economy F F (but Det.some Finset.univ) {g} ↔
      ∀ w, pex F F (but no Finset.univ) {g} w ≠ .undefined → g ∈ w := by
  rw [economy_but_some_iff hF hag, ← forall_mem_only_imp_iff
    (C := {Z ∈ F | Z ⊆ Finset.univ}) (sep_subset _ _) fun a ↦ ⟨hF a, Finset.subset_univ _⟩,
    show but no Finset.univ = only F {Z ∈ F | Z ⊆ Finset.univ} from funext fun _ ↦
      but_no_eq_only fun a _ ↦ hF a]
  exact forall_congr' fun w ↦ imp_congr_left (exhOnly_ne_undefined_iff F subset_rfl).symm

end Someone

end Exceptive

/-! ### The party -/

section Party

/-- The guests of (1) and (50). -/
inductive Guest
  | gal | tal | sal | charlie
  deriving DecidableEq, Fintype

open Guest

/-- The focus alternatives to *Gal*, every plurality of guests ([rooth-1992]). -/
def party : Set (Finset Guest) := {X | X.Nonempty}

/-- (50a): the domain of *only*, the singular alternatives for Gal, Tal and Sal. -/
def partyOnly : Set (Finset Guest) := {{gal}, {tal}, {sal}}

theorem partyOnly_subset : partyOnly ⊆ party := by
  rintro _ (rfl | rfl | rfl) <;> exact Finset.singleton_nonempty _

theorem mem_only_party {X w : Finset Guest} : w ∈ only party partyOnly X ↔
    (gal ∈ w → gal ∈ X) ∧ (tal ∈ w → tal ∈ X) ∧ (sal ∈ w → sal ∈ X) := by
  rw [mem_only_of_subset partyOnly_subset]
  simp [partyOnly]

-- (6b): *Gal and Tal were at the party* is excludable
theorem mem_IE_galTal :
    (Ici {gal, tal}) ∈ IE (Ici '' party) (Ici {gal}) :=
  (mem_IE_Ici_iff (Finset.insert_nonempty _ _)).2 (by decide)

-- (1), (13)
theorem exhOnly_gal : exhOnly party partyOnly party {gal} =
    Focus.only (· ⊆ ·) (Ici '' partyOnly) id (Ici {gal}) :=
  exhOnly_eq_only (by simp [partyOnly]) partyOnly_subset (by simp [partyOnly])
    (by simp only [Finset.mem_singleton, forall_eq]; exact ⟨tal, by decide⟩)

-- (50)–(54)
open Classical in
theorem exhOnly_charlie :
    exhOnly party partyOnly {{charlie}} {gal} =
      Trivalent.condEvent (· ∈ ⋃₀ (Ici '' partyOnly))
        (· ∈ excludes (Ici '' partyOnly) (Ici {gal})) :=
  exhOnly_singleton_eq (by simp [partyOnly]) partyOnly_subset (Finset.singleton_nonempty _)
    (by rintro _ (rfl | rfl | rfl) <;> decide)

theorem mem_excludable_party {X Y : Finset Guest} (hX : gal ∈ X) :
    Y ∈ excludable party partyOnly {gal} → Y ∈ excludable party partyOnly X := fun h ↦
  ⟨h.1, fun hXY ↦ h.2 (mem_only_party.2 ⟨fun _ ↦ (mem_only_party.1 hXY).1 hX, by simp, by simp⟩)⟩

theorem mem_excludable_gal {Y : Finset Guest} :
    Y ∈ excludable party partyOnly {gal} ↔ Y.Nonempty ∧ gal ∉ Y := by
  rw [excludable, mem_sep_iff, mem_only_party]
  simp [party]

-- Table 1, (48), (55): unpruned, *Not only Gal was at the party* is informative, and no other
-- domain satisfies Economy and Weakening
theorem table_1 :
    (Trivalent.negExt (exhOnly party partyOnly party {gal})).Nonempty ∧
    ∀ R ⊆ excludable party partyOnly {gal},
      Economy party R (only party partyOnly) {gal} ∧ Weakening party partyOnly R {gal} ↔
        R = excludable party partyOnly {gal} := by
  refine ⟨⟨{gal, tal}, ?_⟩, fun R ↦
    economy_and_weakening_iff R ⟨{tal}, mem_excludable_gal.2 (by decide)⟩⟩
  rw [exhOnly_gal, Trivalent.mem_negExt, Focus.only_eq_false_iff]
  simp [partyOnly]

-- for the plural prejacent of *only Gal and Tal*, the alternatives excludable for *only Gal*
-- satisfy the Weakening Constraint, and the sentence over them is true where Tal was absent
theorem weakening_galTal :
    Weakening party partyOnly (excludable party partyOnly {gal}) {gal, tal} ∧
      exhOnly party partyOnly (excludable party partyOnly {gal}) {gal, tal} {gal} = .true := by
  have hRE : excludable party partyOnly {gal} ⊆ excludable party partyOnly {gal, tal} :=
    fun _ ↦ mem_excludable_party (by simp)
  have hgal : {gal} ∈ Trivalent.posExt
      (exhOnly party partyOnly (excludable party partyOnly {gal}) {gal, tal}) :=
    (mem_posExt_exhOnly _ hRE).2 ⟨mem_only_party.2 (by simp), fun Y hY hgY ↦
      (mem_excludable_gal.1 hY).2 ((mem_only_party.1 hgY).1 (by simp))⟩
  refine ⟨(weakening_iff _ hRE).2 fun Y ⟨hY, hpol⟩ ↦ mem_excludable_gal.2 ⟨hY.1, fun hgY ↦
    hpol hgal (mem_only_party.2 ⟨fun _ ↦ hgY, by simp, by simp⟩)⟩, hgal⟩

-- (107)–(110): over the alternatives built on atoms, `exh` over *someone but Gal* is vacuous
theorem judgment_107 : Examples.ex_107.judgment = .unacceptable ↔
    ¬ Economy (range fun a : Guest ↦ ({a} : Finset Guest)) (range fun a ↦ {a})
      (but Quantifier.Det.some Finset.univ) {gal} := by
  refine iff_of_true rfl ?_
  rw [economy_but_some_iff (fun a ↦ mem_range_self a) (a := tal) (by decide)]
  rintro ⟨a, ha⟩
  revert a
  decide

-- over the plural alternatives it is not
theorem economy_but_some_party :
    Economy party party (but Quantifier.Det.some Finset.univ) {gal} :=
  (economy_but_some_iff (fun a ↦ Finset.singleton_nonempty a) (a := tal) (by decide)).2
    ⟨tal, by decide⟩

end Party

/-! ### The academic ladder -/

section Ladder

/-- The ranks of (36): grad student, postdoc, professor and non-academic. -/
inductive Rank
  | grad | postdoc | professor | nonAcademic
  deriving DecidableEq, Fintype

open Rank

/-- (36a): the focus alternatives to *grad student*. -/
def ranks : Set (Finset Rank) := {{grad}, {postdoc}, {professor}, {nonAcademic}}

/-- (41a): the domain of *only*, the academic ladder. -/
def ladder : Set (Finset Rank) := {{grad}, {postdoc}, {professor}}

/-- Gal holds at most one rank. -/
def oneRank : Set (Finset Rank) := {w | w.card ≤ 1}

instance : DecidablePred (· ∈ oneRank) := fun w ↦ inferInstanceAs (Decidable (w.card ≤ 1))

theorem mem_ranks {Y : Finset Rank} :
    Y ∈ ranks ↔ Y = {grad} ∨ Y = {postdoc} ∨ Y = {professor} ∨ Y = {nonAcademic} := Iff.rfl

theorem image_singleton_subset_ranks (R : Set Rank) : singleton '' R ⊆ ranks := by
  rintro _ ⟨r, -, rfl⟩
  cases r <;> simp [mem_ranks]

theorem ladder_subset : ladder ⊆ ranks := by
  rintro _ (rfl | rfl | rfl) <;> simp [ranks]

theorem mem_only_ladder {X w : Finset Rank} : w ∈ only ranks ladder X ↔
    (grad ∈ w → grad ∈ X) ∧ (postdoc ∈ w → postdoc ∈ X) ∧ (professor ∈ w → professor ∈ X) := by
  rw [mem_only_of_subset ladder_subset]
  simp [ladder]

theorem excludable_ranks :
    excludable ranks ladder {grad} = {{postdoc}, {professor}, {nonAcademic}} := by
  ext Y
  rw [excludable, mem_sep_iff, mem_only_ladder]
  simp only [ranks, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp_all
  · rintro (rfl | rfl | rfl) <;> simp

-- under negation the sentence is true, in the context, where Gal holds a higher rank whose
-- alternative is not in the domain of `exh`
theorem mem_negExt_exhOnly_ladder {R : Set Rank} {w : Finset Rank} (hw : w ∈ oneRank) :
    w ∈ Trivalent.negExt (exhOnly ranks ladder (singleton '' R) {grad}) ↔
      w = {postdoc} ∧ postdoc ∉ R ∨ w = {professor} ∧ professor ∉ R := by
  rw [Trivalent.mem_negExt, exhOnly_eq_false_iff _ (image_singleton_subset_ranks R)]
  have : Nonempty Rank := ⟨grad⟩
  obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.1 hw
  obtain rfl | rfl := Finset.subset_singleton_iff.1 ha
  · simp [mem_only_ladder]
  · cases a <;> simp [mem_only_ladder] <;>
      exact ⟨fun h hp ↦ (nomatch h _ hp rfl), fun h a ha e ↦ absurd (e ▸ ha) h⟩

-- (40): the sentence is informative in the context unless the domain of `exh` has both the
-- alternative for *postdoc* and the one for *professor*
theorem informative_iff {R : Set Rank} :
    (oneRank ∩ Trivalent.negExt (exhOnly ranks ladder (singleton '' R) {grad})).Nonempty ↔
      postdoc ∉ R ∨ professor ∉ R :=
  ⟨fun ⟨_, hw, h⟩ ↦ ((mem_negExt_exhOnly_ladder hw).1 h).imp And.right And.right, by
    rintro (hp | hp)
    · exact ⟨{postdoc}, by decide, (mem_negExt_exhOnly_ladder (by decide)).2 (.inl ⟨rfl, hp⟩)⟩
    · exact ⟨{professor}, by decide, (mem_negExt_exhOnly_ladder (by decide)).2 (.inr ⟨rfl, hp⟩)⟩⟩

-- Table 2: unpruned, the presupposition of *Gal is only a grad student* entails the assertion,
-- (39), (40); pruned to *only [non-academic]* it does not, at the cost of Weakening, (41)–(44)
theorem table_2 :
    Disjoint oneRank (Trivalent.negExt (exhOnly ranks ladder ranks {grad})) ∧
    (oneRank ∩ Trivalent.negExt (exhOnly ranks ladder {{nonAcademic}} {grad})).Nonempty ∧
    ¬ Weakening ranks ladder {{nonAcademic}} {grad} := by
  have hranks : singleton '' univ = ranks :=
    (image_singleton_subset_ranks univ).antisymm <| by
      rintro _ (rfl | rfl | rfl | rfl) <;> exact mem_image_of_mem _ (mem_univ _)
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · rw [show exhOnly ranks ladder ranks {grad} = exhOnly ranks ladder (singleton '' univ) {grad}
      by rw [hranks], Set.disjoint_left]
    exact fun w hw h ↦ by simpa using (mem_negExt_exhOnly_ladder hw).1 h
  · simpa using informative_iff (R := {nonAcademic})
  · obtain h | h := (weakening_singleton_iff _ (by simp [excludable_ranks])).1 h
    · exact singleton_ne_empty _ h
    · have := h.ge (show {postdoc} ∈ excludable ranks ladder {grad} by simp [excludable_ranks])
      simp at this

/-! ### Relevance closed under the Boolean operations -/

/-- The *only*-alternatives of (37), restricted to the context. -/
def onlyCtx (r : Rank) : Set oneRank := Subtype.val ⁻¹' only ranks ladder {r}

@[simp] theorem mem_onlyCtx {r : Rank} {w : oneRank} :
    w ∈ onlyCtx r ↔ (grad ∈ w.1 → grad = r) ∧ (postdoc ∈ w.1 → postdoc = r) ∧
      (professor ∈ w.1 → professor = r) := by
  simp [onlyCtx, mem_only_ladder]

theorem onlyCtx_subset_onlyCtx_iff {q r : Rank} :
    onlyCtx q ⊆ onlyCtx r ↔ q = r ∨ q = nonAcademic := by
  rw [Set.subset_def]
  simp only [mem_onlyCtx]
  cases q <;> cases r <;> decide

theorem onlyCtx_injective : Function.Injective onlyCtx := fun q r h ↦ by
  have hq := onlyCtx_subset_onlyCtx_iff.1 h.le
  have hr := onlyCtx_subset_onlyCtx_iff.1 h.ge
  grind

theorem onlyCtx_nonAcademic_eq_inter {r : Rank} (hr : r = postdoc ∨ r = professor) :
    onlyCtx nonAcademic = onlyCtx grad ∩ onlyCtx r := by
  ext w
  obtain rfl | rfl := hr <;> simp only [mem_onlyCtx, mem_inter_iff] <;> revert w <;> decide

theorem exh_onlyCtx_eq_compl {q r : Rank} (h : [q, r] = [postdoc, professor] ∨
    [q, r] = [professor, postdoc]) :
    exh (onlyCtx '' {grad, nonAcademic, r}) (onlyCtx q) =
      (onlyCtx grad ∪ onlyCtx nonAcademic ∪ onlyCtx r)ᶜ := by
  ext w
  obtain h | h := h <;> simp only [List.cons.injEq, and_true] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp [onlyCtx_subset_onlyCtx_iff] <;> revert w <;> decide

theorem not_exhaustivelyRelevant_onlyCtx {q : Rank} (hq : q = postdoc ∨ q = professor) :
    ¬ Exhaustification.ExhaustivelyRelevant (onlyCtx '' {grad, nonAcademic}) (onlyCtx q) := by
  obtain rfl | rfl := hq
  · refine Exhaustification.not_exhaustivelyRelevant_of_separates (u := ⟨{postdoc}, by decide⟩)
      (v := ⟨{professor}, by decide⟩) ?_ ?_ ?_ <;>
      simp [mem_exh, onlyCtx_subset_onlyCtx_iff]
  · refine Exhaustification.not_exhaustivelyRelevant_of_separates (u := ⟨{professor}, by decide⟩)
      (v := ⟨{postdoc}, by decide⟩) ?_ ?_ ?_ <;>
      simp [mem_exh, onlyCtx_subset_onlyCtx_iff]

-- fn. 3: over the context, of the nonempty informative prunings of (35) only (41) is allowable
theorem isAllowableRestriction_onlyCtx_iff {R : Set Rank}
    (hR : R = {nonAcademic} ∨ R = {postdoc} ∨ R = {professor} ∨ R = {nonAcademic, postdoc} ∨
      R = {nonAcademic, professor}) :
    Exhaustification.IsAllowableRestriction (range onlyCtx) (onlyCtx '' insert grad R)
      (onlyCtx grad) ↔ R = {nonAcademic} := by
  open Exhaustification BooleanSubalgebra in
  have hER (q : Rank) (hq : q ∉ insert grad R)
      (h : ExhaustivelyRelevant (onlyCtx '' insert grad R) (onlyCtx q)) :
      ¬ IsAllowableRestriction (range onlyCtx) (onlyCtx '' insert grad R) (onlyCtx grad) :=
    fun hA ↦ hA.2 _ ⟨⟨q, rfl⟩, by rwa [onlyCtx_injective.mem_set_image]⟩ h
  have hna (r : Rank) (hr : r = postdoc ∨ r = professor) :
      ExhaustivelyRelevant (onlyCtx '' {grad, r}) (onlyCtx nonAcademic) := by
    have hexh : exh (onlyCtx '' {grad, r}) (onlyCtx nonAcademic) = onlyCtx nonAcademic :=
      exh_eq_self (by rintro _ ⟨q, -, rfl⟩; exact onlyCtx_subset_onlyCtx_iff.2 (.inr rfl))
    rw [ExhaustivelyRelevant, hexh, onlyCtx_nonAcademic_eq_inter hr]
    exact inf_mem (subset_closure (mem_image_of_mem _ (by simp)))
      (subset_closure (mem_image_of_mem _ (by simp)))
  have hcompl (q r : Rank) (h : [q, r] = [postdoc, professor] ∨ [q, r] = [professor, postdoc]) :
      ExhaustivelyRelevant (onlyCtx '' {grad, nonAcademic, r}) (onlyCtx q) := by
    rw [ExhaustivelyRelevant, exh_onlyCtx_eq_compl h]
    have hmem (r' : Rank) (h : r' ∈ ({grad, nonAcademic, r} : Set Rank)) :
        onlyCtx r' ∈ closure (onlyCtx '' {grad, nonAcademic, r}) :=
      subset_closure (mem_image_of_mem _ h)
    exact compl_mem (sup_mem (sup_mem (hmem _ (by simp)) (hmem _ (by simp))) (hmem _ (by simp)))
  rcases hR with rfl | rfl | rfl | rfl | rfl
  · refine iff_of_true ⟨mem_image_of_mem _ (mem_insert _ _), ?_⟩ rfl
    rintro _ ⟨⟨q, rfl⟩, hq⟩
    rw [onlyCtx_injective.mem_set_image] at hq
    exact not_exhaustivelyRelevant_onlyCtx (by cases q <;> simp_all)
  · exact iff_of_false (hER nonAcademic (by simp) (hna postdoc (.inl rfl))) (by simp)
  · exact iff_of_false (hER nonAcademic (by simp) (hna professor (.inr rfl))) (by simp)
  · refine iff_of_false (hER professor (by simp) (hcompl professor postdoc (.inr rfl))) ?_
    intro h
    have := h.subset (show postdoc ∈ ({nonAcademic, postdoc} : Set Rank) by simp)
    simp at this
  · refine iff_of_false (hER postdoc (by simp) (hcompl postdoc professor (.inl rfl))) ?_
    intro h
    have := h.subset (show professor ∈ ({nonAcademic, professor} : Set Rank) by simp)
    simp at this

theorem forall_rank {p : Rank → Prop} :
    (∀ r, p r) ↔ p grad ∧ p postdoc ∧ p professor ∧ p nonAcademic :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, fun ⟨_, _, _, _⟩ r ↦ by cases r <;> assumption⟩

/-- Among the domains of excludable alternatives for *Gal is only a grad student*, the one built
on *non-academic* alone satisfies the Economy Constraint, the Informativity Constraint in the
context, and the closure of relevance under the Boolean operations over the context. -/
theorem resolution_iff {R : Set Rank} (hR : R ⊆ {postdoc, professor, nonAcademic}) :
    Economy ranks (singleton '' R) (only ranks ladder) {grad} ∧
      (oneRank ∩ Trivalent.negExt (exhOnly ranks ladder (singleton '' R) {grad})).Nonempty ∧
      Exhaustification.IsAllowableRestriction (range onlyCtx) (onlyCtx '' insert grad R)
        (onlyCtx grad) ↔ R = {nonAcademic} := by
  have hRE : singleton '' R ⊆ excludable ranks ladder {grad} := by
    rw [excludable_ranks]
    rintro _ ⟨r, hr, rfl⟩
    obtain rfl | rfl | rfl := hR hr <;> simp
  rw [economy_singleton_iff _ hRE, image_nonempty, informative_iff]
  refine ⟨fun ⟨hne, hinf, hall⟩ ↦ (isAllowableRestriction_onlyCtx_iff ?_).1 hall, ?_⟩
  · have hg : grad ∉ R := fun h ↦ by simpa using hR h
    rw [nonempty_iff_ne_empty, Ne, Set.ext_iff, forall_rank] at hne
    by_cases hP : postdoc ∈ R <;> by_cases hF : professor ∈ R <;>
      by_cases hN : nonAcademic ∈ R <;> simp_all [Set.ext_iff, forall_rank]
  · rintro rfl
    exact ⟨singleton_nonempty _, by simp, (isAllowableRestriction_onlyCtx_iff (.inl rfl)).2 rfl⟩

theorem only_ladder_subset_iff {q r : Rank} :
    only ranks ladder {q} ⊆ only ranks ladder {r} ↔ q = r ∨ q = nonAcademic := by
  rw [Set.subset_def]
  simp only [mem_only_ladder, Finset.mem_singleton]
  cases q <;> cases r <;> decide

-- over all worlds, the closure also admits pruning to *only [non-academic]* and *only [postdoc]*
theorem isAllowableRestriction_only_ranks :
    Exhaustification.IsAllowableRestriction (range fun r ↦ only ranks ladder {r})
      ((fun r ↦ only ranks ladder {r}) '' {grad, nonAcademic, postdoc})
      (only ranks ladder {grad}) := by
  refine ⟨mem_image_of_mem _ (by simp), ?_⟩
  rintro _ ⟨⟨q, rfl⟩, hq⟩
  have hinj : Function.Injective fun r : Rank ↦ only ranks ladder {r} := fun q r h ↦ by
    have hq := only_ladder_subset_iff.1 h.le
    have hr := only_ladder_subset_iff.1 h.ge
    grind
  rw [hinj.mem_set_image] at hq
  obtain rfl : q = professor := by cases q <;> simp_all
  refine Exhaustification.not_exhaustivelyRelevant_of_separates (u := {professor})
    (v := {grad, postdoc}) ?_ ?_ ?_ <;>
    simp [mem_exh, only_ladder_subset_iff, mem_only_ladder]

end Ladder
