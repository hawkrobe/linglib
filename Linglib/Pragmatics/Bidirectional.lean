module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.TransfiniteIteration
public import Mathlib.SetTheory.Ordinal.Family
public import Linglib.Core.Order.WellFoundedSet

/-!
# Bidirectional optimality theory

Bidirectional optimality theory evaluates the form-meaning pairs of a generator from the speaker's
and the hearer's side at once. Each of the two has preferences among the pairs: the speaker
prefers one form to another for a meaning, and the hearer one meaning to another for a form. A set
of pairs blocks a pair when one of its members is preferred to it. The speaker's side of the
evaluation keeps the pairs that the speaker's preferences leave unblocked, the Q-principle, and
the hearer's side those that the hearer's leave unblocked, the I-principle.

Strong bidirection keeps the pairs of the generator that the generator does not block for either
of the two, so that neither prefers another pair of the generator. Weak bidirection lets the two
sides answer each other: the speaker's side is evaluated against the pairs the hearer's side
keeps, and the hearer's against those the speaker's keeps. Equivalently, it keeps a set `S` of
pairs with `S = {p ∈ pairs | S does not block p}`.

Preferences come from a harmony, a function `f` on the pairs with `f q < f p` when `q` is more
harmonic than `p`, compared between pairs of one meaning by the speaker and between pairs of one
form by the hearer. A harmony strictly monotone in an order on the forms and an order on the
meanings gives the speaker the order on the forms and the hearer the order on the meanings.

## Main definitions

* `BidirectionalOT.Preferences`: the speaker's and the hearer's preferences among the pairs.
* `BidirectionalOT.Preferences.ofHarmony`: the preferences a harmony gives.
* `BidirectionalOT.Preferences.ofOrders`: the preferences an order on the forms and an order on the
  meanings give.
* `BidirectionalOT.Preferences.comap`: the preferences pulled back along a map of pairs.
* `BidirectionalOT.Blocks`: a member of a set is preferred to the given pair.
* `BidirectionalOT.unblockedSet`: the blocking step, sending a set of pairs to the pairs of the
  generator that it does not block.
* `BidirectionalOT.strongOptimalSet`: the pairs that the generator does not block.
* `BidirectionalOT.superoptimalSet`: the super-optimal pairs, the greatest fixed point of the
  squared blocking step.
* `BidirectionalOT.IsWeakSolution`: the mutual recursion of the Q- and the I-principle.
* `BidirectionalOT.stage`: the cumulative construction of the super-optimal pairs of a harmony.
* `BidirectionalOT.strongOptimal`, `BidirectionalOT.superoptimal`: the two sets as `Finset`s.

## Main results

* `BidirectionalOT.eq_superoptimalSet_of_isFixedPt`: when preference is well-founded on the
  generator, the super-optimal pairs are the only fixed point of the blocking step.
* `BidirectionalOT.superoptimalSet_eq_strongOptimalSet`: when preference is transitive as well,
  weak bidirection keeps the strongly optimal pairs only.
* `BidirectionalOT.IsWeakSolution.eq_of_forall_not_hearer`: when the hearer has no preferences,
  the mutual recursion is one step of the speaker's side.
* `BidirectionalOT.IsWeakSolution.unique`: a well-founded preference gives the mutual recursion at
  most one solution.
* `BidirectionalOT.IsWeakSolution.inter_eq_superoptimalSet`: when each of the two has transitive
  preferences, the pairs satisfying both principles of the recursion are the super-optimal pairs.
* `BidirectionalOT.image_strongOptimalSet`, `BidirectionalOT.image_superoptimalSet`: the two
  versions commute with the image under any map of pairs, for the preferences pulled back along
  it, and `BidirectionalOT.superoptimalSet_union` with the union of generators between which
  there are no preferences.
* `BidirectionalOT.Preferences.ofHarmony_eq_ofOrders`: a harmony strictly monotone in the two
  orders gives the preferences of the orders.
* `BidirectionalOT.superoptimalSet_ofOrders_eq_graphOn`: on a generator containing the graph of an
  isomorphism of the two orders, the super-optimal pairs are that graph, the division of
  pragmatic labour.
* `BidirectionalOT.iUnion_stage`: the stages exhaust the super-optimal pairs of a harmony.
* `BidirectionalOT.stage_eq_superoptimalSet_of_encard_le`: a generator with at most `n` harmonies
  is exhausted at stage `n`.
* `BidirectionalOT.coe_superoptimal`: the `Finset` computation yields the super-optimal pairs.

## Implementation notes

* The preferences of the speaker and of the hearer are two relations, and a harmony is one way
  to give them. Blocking, the two sides, the two versions and the mutual recursion are stated
  for the relations, with well-foundedness and transitivity assumed where a theorem uses them.
  A harmony is needed only where pairs that share neither form nor meaning are compared, in the
  stages. An OT system's harmony is `OptimalityTheory.ViolationProfile.ofList`, whose order is
  well-founded on any generator.
* The union of the two preferences is not transitive when each of them is, since a pair the
  speaker prefers to a pair the hearer prefers to a third need not compete with the third. This
  is where weak bidirection parts from strong.
* The super-optimal pairs are defined as a greatest fixed point of the squared step, which exists
  for every generator, and not as a fixed point of the step, which need not exist when preference
  is not well-founded.
* The `Finset` form iterates the squared step from `pairs` with `pairs.card` as fuel and an early
  exit, so it needs no convergence hypothesis and `decide` stays shallow.

## TODO

* The product of two generators, with a pair of forms preferred when each component is. Strong
  bidirection should keep the products of the strongly optimal pairs, and weak bidirection does
  not keep the products of the super-optimal ones.
* Merging two forms of one extension is not a pullback of the preferences of a harmony, and
  changes the super-optimal pairs, where the listener of `RSA.recurse` reads the two forms alike.

## References

* [blutner-2000]
* [jaeger-2002]
* [dekker-van-rooy-2000]
* [horn-1984]
* [atlas-levinson-1981]
-/

@[expose] public section

namespace BidirectionalOT

open Function OrderDual
open OrderHom hiding id

universe u v

variable {X : Type*} {F : Type u} {M : Type v} {α : Type*}

/-! ### Blocking -/

section Blocks

variable (r : X → X → Prop) (G : Set X) {S T : Set X} {p : X}

/-- `Blocks r S p` holds when some member of `S` is preferred to `p`. -/
def Blocks (S : Set X) (p : X) : Prop := ∃ q ∈ S, r q p

variable {r} in
theorem Blocks.mono (hST : S ⊆ T) : Blocks r S p → Blocks r T p :=
  fun ⟨q, hq, h⟩ ↦ ⟨q, hST hq, h⟩

variable {r} in
/-- Whether `S` blocks `p` depends only on the pairs preferred to `p`. -/
theorem blocks_congr (h : ∀ q, r q p → (q ∈ S ↔ q ∈ T)) : Blocks r S p ↔ Blocks r T p :=
  exists_congr fun q ↦ ⟨fun ⟨a, b⟩ ↦ ⟨(h q b).1 a, b⟩, fun ⟨a, b⟩ ↦ ⟨(h q b).2 a, b⟩⟩

variable {r} in
theorem blocks_union : Blocks r (S ∪ T) p ↔ Blocks r S p ∨ Blocks r T p := by
  simp only [Blocks, Set.mem_union, or_and_right, exists_or]

instance [DecidableRel r] (S : Finset X) : Decidable (Blocks r ↑S p) :=
  decidable_of_iff (∃ q ∈ S, r q p) Iff.rfl

/-- The members of `G` that `S` does not block. Antitone in `S`. -/
def unblockedSet (S : Set X) : Set X := {p ∈ G | ¬ Blocks r S p}

@[simp] theorem mem_unblockedSet : p ∈ unblockedSet r G S ↔ p ∈ G ∧ ¬ Blocks r S p := Iff.rfl

theorem unblockedSet_subset : unblockedSet r G S ⊆ G := fun _ hp ↦ hp.1

theorem unblockedSet_antitone : Antitone (unblockedSet r G) :=
  fun _ _ hST _ hp ↦ ⟨hp.1, fun hb ↦ hp.2 (hb.mono hST)⟩

/-- The blocking step as a monotone map into the dual order. -/
def unblockedHom : Set X →o (Set X)ᵒᵈ :=
  ⟨toDual ∘ unblockedSet r G, fun _ _ h ↦ unblockedSet_antitone r G h⟩

@[simp] theorem unblockedHom_apply (S : Set X) :
    unblockedHom r G S = toDual (unblockedSet r G S) := rfl

/-- The blocking step commutes with the image under a map, for the relation pulled back along
it. -/
theorem image_unblockedSet {Y : Type*} (g : X → Y) (r : Y → Y → Prop) (G S : Set X) :
    g '' unblockedSet (g ⁻¹'o r) G S = unblockedSet r (g '' G) (g '' S) := by
  ext p'
  constructor
  · rintro ⟨p, ⟨hp, hb⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, fun ⟨_, ⟨q, hq, rfl⟩, hr⟩ ↦ hb ⟨q, hq, hr⟩⟩
  · rintro ⟨⟨p, hp, rfl⟩, hb⟩
    exact ⟨p, ⟨hp, fun ⟨q, hq, hr⟩ ↦ hb ⟨g q, ⟨q, hq, rfl⟩, hr⟩⟩, rfl⟩

end Blocks

/-! ### Preferences -/

/-- Two pairs with the same form, which the hearer compares. -/
abbrev SameForm (q p : F × M) : Prop := q.1 = p.1

/-- Two pairs with the same meaning, which the speaker compares. -/
abbrev SameMeaning (q p : F × M) : Prop := q.2 = p.2

/-- Two pairs compete when they share a form or a meaning. -/
abbrev Competes (q p : F × M) : Prop := SameForm q p ∨ SameMeaning q p

theorem competes_comm {p q : F × M} : Competes p q ↔ Competes q p := or_congr eq_comm eq_comm

/-- The preferences of the speaker and of the hearer among form-meaning pairs: `P.speaker q p`
when the speaker prefers `q` to `p`. -/
@[ext] structure Preferences (F : Type u) (M : Type v) where
  /-- The speaker's preference, the Q-principle's. -/
  speaker : F × M → F × M → Prop
  /-- The hearer's preference, the I-principle's. -/
  hearer : F × M → F × M → Prop

namespace Preferences

/-- One of the two prefers `q` to `p`. -/
def any (P : Preferences F M) (q p : F × M) : Prop := P.speaker q p ∨ P.hearer q p

instance (P : Preferences F M) [DecidableRel P.speaker] [DecidableRel P.hearer] :
    DecidableRel P.any :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The preferences a harmony gives: the speaker compares the pairs of a meaning and the hearer
the pairs of a form. -/
def ofHarmony [LT α] (f : F × M → α) : Preferences F M where
  speaker q p := SameMeaning q p ∧ f q < f p
  hearer q p := SameForm q p ∧ f q < f p

/-- The preferences an order on the forms and an order on the meanings give: the speaker prefers
the lesser form for a meaning and the hearer the lesser meaning for a form. -/
def ofOrders [LT F] [LT M] : Preferences F M where
  speaker q p := SameMeaning q p ∧ q.1 < p.1
  hearer q p := SameForm q p ∧ q.2 < p.2

section Harmony

variable [LT α] {f : F × M → α} {p q : F × M}

theorem any_ofHarmony_iff : (ofHarmony f).any q p ↔ Competes q p ∧ f q < f p := by
  simp only [any, ofHarmony, Competes, or_and_right, or_comm]

instance [DecidableEq F] [DecidableEq M] [DecidableLT α] (f : F × M → α) :
    DecidableRel (ofHarmony f).speaker :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance [DecidableEq F] [DecidableEq M] [DecidableLT α] (f : F × M → α) :
    DecidableRel (ofHarmony f).hearer :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance [IsTrans α (· < ·)] (f : F × M → α) : IsTrans (F × M) (ofHarmony f).speaker :=
  ⟨fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, _root_.trans h.2 h'.2⟩⟩

instance [IsTrans α (· < ·)] (f : F × M → α) : IsTrans (F × M) (ofHarmony f).hearer :=
  ⟨fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, _root_.trans h.2 h'.2⟩⟩

/-- Preference is well-founded on a generator whose harmonies are. -/
theorem wellFoundedOn_ofHarmony {pairs : Set (F × M)} (h : (f '' pairs).IsWF) :
    pairs.WellFoundedOn (ofHarmony f).any :=
  (Set.wellFoundedOn_image.1 h).mono (fun _ _ h ↦ h.elim (·.2) (·.2)) subset_rfl

end Harmony

instance [DecidableEq F] [DecidableEq M] [LT F] [LT M] [DecidableLT F] [DecidableLT M] :
    DecidableRel (ofOrders : Preferences F M).speaker :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance [DecidableEq F] [DecidableEq M] [LT F] [LT M] [DecidableLT F] [DecidableLT M] :
    DecidableRel (ofOrders : Preferences F M).hearer :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- A harmony strictly monotone in an order on the forms and an order on the meanings gives the
speaker the order on the forms and the hearer the order on the meanings. -/
theorem ofHarmony_eq_ofOrders [Preorder α] [LinearOrder F] [LinearOrder M] {f : F × M → α}
    (hf : StrictMono f) : ofHarmony f = ofOrders := by
  ext ⟨a, b⟩ ⟨c, d⟩
  · refine and_congr_right fun (h : b = d) ↦ ?_
    subst h
    exact ⟨fun hlt ↦ lt_of_not_ge fun hle ↦
        hlt.not_ge (hf.monotone (Prod.mk_le_mk.2 ⟨hle, le_rfl⟩)),
      fun h ↦ hf (Prod.mk_lt_mk_iff_left.2 h)⟩
  · refine and_congr_right fun (h : a = c) ↦ ?_
    subst h
    exact ⟨fun hlt ↦ lt_of_not_ge fun hle ↦
        hlt.not_ge (hf.monotone (Prod.mk_le_mk.2 ⟨le_rfl, hle⟩)),
      fun h ↦ hf (Prod.mk_lt_mk_iff_right.2 h)⟩

/-- Preference by the two orders is well-founded on a generator well-founded in their product. -/
theorem wellFoundedOn_ofOrders [Preorder F] [Preorder M] {pairs : Set (F × M)} (h : pairs.IsWF) :
    pairs.WellFoundedOn (ofOrders : Preferences F M).any :=
  Set.WellFoundedOn.mono h (fun _ _ h ↦ h.elim
    (fun h ↦ Prod.lt_iff.2 (.inl ⟨h.2, h.1.le⟩)) fun h ↦ Prod.lt_iff.2 (.inr ⟨h.1.le, h.2⟩))
    subset_rfl

/-! #### Pulling preferences back along a map of pairs -/

section Comap

variable {F' : Type*} {M' : Type*} {F'' : Type*} {M'' : Type*}

/-- The preferences among pairs that a map `g` of pairs induces from preferences among their
images: `q` is preferred to `p` when `g q` is preferred to `g p`. -/
def comap (g : F × M → F' × M') (P : Preferences F' M') : Preferences F M where
  speaker := g ⁻¹'o P.speaker
  hearer := g ⁻¹'o P.hearer

@[simp] theorem comap_id (P : Preferences F M) : P.comap id = P := rfl

theorem comap_comap (g : F × M → F' × M') (g' : F' × M' → F'' × M'') (P : Preferences F'' M'') :
    (P.comap g').comap g = P.comap (g' ∘ g) := rfl

@[simp] theorem any_comap (g : F × M → F' × M') (P : Preferences F' M') :
    (P.comap g).any = g ⁻¹'o P.any := rfl

/-- Relabelling forms and meanings injectively pulls the preferences of a harmony back to those
of the relabelled harmony. -/
theorem comap_ofHarmony [LT α] (f : F' × M' → α) {φ : F → F'} {ψ : M → M'} (hφ : Injective φ)
    (hψ : Injective ψ) : (ofHarmony f).comap (Prod.map φ ψ) = ofHarmony (f ∘ Prod.map φ ψ) := by
  ext q p
  · exact and_congr_left fun _ ↦ hψ.eq_iff
  · exact and_congr_left fun _ ↦ hφ.eq_iff

end Comap

end Preferences

open Preferences

/-! ### The two versions -/

section Step

variable (pairs : Set (F × M)) (P : Preferences F M) {S : Set (F × M)} {p : F × M}

theorem blocks_any_iff :
    Blocks P.any S p ↔ Blocks P.speaker S p ∨ Blocks P.hearer S p := by
  simp only [Blocks, Preferences.any, and_or_left, exists_or]

theorem blocks_any_ofHarmony_iff [LT α] {f : F × M → α} :
    Blocks (ofHarmony f).any S p ↔ ∃ q ∈ S, Competes q p ∧ f q < f p :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ any_ofHarmony_iff

/-- Strong bidirection keeps the pairs that no pair of `pairs` blocks. -/
def strongOptimalSet : Set (F × M) := unblockedSet P.any pairs pairs

variable {pairs P} in
/-- A pair is strongly optimal when neither the speaker nor the hearer prefers another pair of
the generator, the Nash equilibria of the game of the two. -/
theorem mem_strongOptimalSet : p ∈ strongOptimalSet pairs P ↔
    p ∈ pairs ∧ (∀ q ∈ pairs, ¬ P.speaker q p) ∧ ∀ q ∈ pairs, ¬ P.hearer q p := by
  exact ⟨fun h ↦ ⟨h.1, fun q hq hs ↦ h.2 ⟨q, hq, .inl hs⟩, fun q hq hh ↦ h.2 ⟨q, hq, .inr hh⟩⟩,
    fun h ↦ ⟨h.1, fun ⟨q, hq, hc⟩ ↦ hc.elim (h.2.1 q hq) (h.2.2 q hq)⟩⟩

theorem strongOptimalSet_eq_inter : strongOptimalSet pairs P =
    unblockedSet P.speaker pairs pairs ∩ unblockedSet P.hearer pairs pairs := by
  ext p
  simp only [strongOptimalSet, mem_unblockedSet, blocks_any_iff, not_or, Set.mem_inter_iff]
  tauto

/-- The square of the blocking step, monotone as the composite of two antitone maps. -/
def unblockedSq : Set (F × M) →o Set (F × M) :=
  ⟨unblockedSet P.any pairs ∘ unblockedSet P.any pairs,
    (unblockedSet_antitone P.any pairs).comp (unblockedSet_antitone P.any pairs)⟩

@[simp] theorem unblockedSq_apply (S : Set (F × M)) :
    unblockedSq pairs P S = unblockedSet P.any pairs (unblockedSet P.any pairs S) := rfl

/-- The super-optimal pairs, the greatest fixed point of the squared blocking step. When
preference is well-founded on the generator it is the unique fixed point of the step itself, the
x-optimal pairs of [jaeger-2002]. -/
noncomputable def superoptimalSet : Set (F × M) := (unblockedSq pairs P).gfp

theorem superoptimalSet_subset : superoptimalSet pairs P ⊆ pairs := by
  rw [superoptimalSet, ← (unblockedSq pairs P).map_gfp]
  exact unblockedSet_subset _ _

/-- Optimal pairs are super-optimal. -/
theorem strongOptimalSet_subset_superoptimalSet :
    strongOptimalSet pairs P ⊆ superoptimalSet pairs P :=
  le_gfp _ (unblockedSet_antitone P.any pairs (unblockedSet_subset P.any pairs))

/-- The blocking step sends the greatest fixed point of its square to the least. -/
theorem unblockedSet_superoptimalSet :
    unblockedSet P.any pairs (superoptimalSet pairs P) = (unblockedSq pairs P).lfp :=
  map_lfp_comp (β := (Set (F × M))ᵒᵈ) ⟨unblockedSet P.any pairs ∘ ofDual,
    fun _ _ h ↦ unblockedSet_antitone P.any pairs h⟩ (unblockedHom P.any pairs)

theorem lfp_eq_superoptimalSet (h : pairs.WellFoundedOn P.any) :
    (unblockedSq pairs P).lfp = superoptimalSet pairs P := by
  set G := superoptimalSet pairs P
  set L := (unblockedSq pairs P).lfp
  have hGL : unblockedSet P.any pairs G = L := unblockedSet_superoptimalSet pairs P
  have hLG : unblockedSet P.any pairs L = G := by
    rw [← hGL]; exact (unblockedSq pairs P).map_gfp
  refine le_antisymm (lfp_le_gfp _) (not_not.1 fun hne ↦ ?_)
  obtain ⟨p, ⟨hpG, hpL⟩, hmin⟩ := h.exists_forall_not (s := G \ L)
    (fun x hx ↦ superoptimalSet_subset pairs P hx.1) (Set.not_subset.1 hne)
  have hp : p ∈ unblockedSet P.any pairs L := hLG.symm ▸ hpG
  obtain ⟨q, hqG, hqp⟩ : Blocks P.any G p :=
    not_not.1 fun hb ↦ hpL (hGL ▸ (⟨hp.1, hb⟩ : p ∈ unblockedSet P.any pairs G))
  exact hmin q ⟨hqG, fun hqL ↦ hp.2 ⟨q, hqL, hqp⟩⟩ hqp

theorem isFixedPt_superoptimalSet (h : pairs.WellFoundedOn P.any) :
    IsFixedPt (unblockedSet P.any pairs) (superoptimalSet pairs P) := by
  rw [IsFixedPt, unblockedSet_superoptimalSet, lfp_eq_superoptimalSet pairs P h]

/-- A pair is super-optimal iff it lies in the generator and no super-optimal pair blocks it. -/
theorem mem_superoptimalSet (h : pairs.WellFoundedOn P.any) :
    p ∈ superoptimalSet pairs P ↔ p ∈ pairs ∧ ¬ Blocks P.any (superoptimalSet pairs P) p := by
  conv_lhs => rw [← (isFixedPt_superoptimalSet pairs P h).eq]
  exact Iff.rfl

theorem eq_superoptimalSet_of_isFixedPt (h : pairs.WellFoundedOn P.any)
    (hS : IsFixedPt (unblockedSet P.any pairs) S) : S = superoptimalSet pairs P := by
  have hsq : unblockedSq pairs P S = S := by
    change unblockedSet P.any pairs (unblockedSet P.any pairs S) = S
    rw [hS.eq, hS.eq]
  exact le_antisymm (le_gfp _ hsq.ge)
    ((lfp_eq_superoptimalSet pairs P h).symm.trans_le (lfp_le_fixed _ hsq))

variable {pairs P}

/-- When preference is transitive and well-founded on the generator, weak bidirection keeps the
strongly optimal pairs only: a blocker with no pair preferred to it is strongly optimal. -/
theorem superoptimalSet_eq_strongOptimalSet (htrans : ∀ a b c, P.any a b → P.any b c → P.any a c)
    (h : pairs.WellFoundedOn P.any) : superoptimalSet pairs P = strongOptimalSet pairs P := by
  refine (eq_superoptimalSet_of_isFixedPt pairs P h ?_).symm
  ext p
  rw [mem_unblockedSet]
  refine ⟨fun ⟨hp, hb⟩ ↦ ⟨hp, fun hG ↦ ?_⟩,
    fun hp ↦ ⟨hp.1, fun hb ↦ hp.2 (hb.mono (unblockedSet_subset ..))⟩⟩
  obtain ⟨q, ⟨hq, hqp⟩, hmin⟩ := h.exists_forall_not (s := {q ∈ pairs | P.any q p})
    (Set.sep_subset _ _) hG
  exact hb ⟨q, ⟨hq, fun ⟨r, hr, hrq⟩ ↦ hmin r ⟨hr, htrans r q p hrq hqp⟩ hrq⟩, hqp⟩

theorem mem_superoptimalSet_ofHarmony [LT α] {f : F × M → α} (h : (f '' pairs).IsWF) :
    p ∈ superoptimalSet pairs (ofHarmony f) ↔
      p ∈ pairs ∧ ¬ ∃ q ∈ superoptimalSet pairs (ofHarmony f), Competes q p ∧ f q < f p := by
  rw [mem_superoptimalSet pairs _ (wellFoundedOn_ofHarmony h), blocks_any_ofHarmony_iff]

/-! ### Locality -/

/-- Generators between which neither the speaker nor the hearer has a preference are evaluated
separately. -/
theorem superoptimalSet_union {A B : Set (F × M)} (hwf : (A ∪ B).WellFoundedOn P.any)
    (h : ∀ p ∈ A, ∀ q ∈ B, ¬ P.any p q ∧ ¬ P.any q p) :
    superoptimalSet (A ∪ B) P = superoptimalSet A P ∪ superoptimalSet B P := by
  have hA := hwf.subset Set.subset_union_left
  have hB := hwf.subset Set.subset_union_right
  have hAB : ∀ {p}, p ∈ A → ¬ Blocks P.any (superoptimalSet B P) p :=
    fun hp ⟨q, hq, hc⟩ ↦ (h _ hp q (superoptimalSet_subset B P hq)).2 hc
  have hBA : ∀ {p}, p ∈ B → ¬ Blocks P.any (superoptimalSet A P) p :=
    fun hp ⟨q, hq, hc⟩ ↦ (h q (superoptimalSet_subset A P hq) _ hp).1 hc
  refine (eq_superoptimalSet_of_isFixedPt _ P hwf ?_).symm
  ext p
  simp only [mem_unblockedSet, Set.mem_union, mem_superoptimalSet A P hA,
    mem_superoptimalSet B P hB, blocks_union, not_or]
  constructor
  · rintro ⟨hp | hp, hbA, hbB⟩
    · exact .inl ⟨hp, hbA⟩
    · exact .inr ⟨hp, hbB⟩
  · rintro (⟨hp, hb⟩ | ⟨hp, hb⟩)
    · exact ⟨.inl hp, hb, hAB hp⟩
    · exact ⟨.inr hp, hBA hp, hb⟩

/-- Strong bidirection commutes with the image under a map of pairs, for the preferences pulled
back along it. -/
theorem image_strongOptimalSet {F' : Type*} {M' : Type*} (g : F' × M' → F × M)
    (pairs : Set (F' × M')) (P : Preferences F M) :
    g '' strongOptimalSet pairs (P.comap g) = strongOptimalSet (g '' pairs) P :=
  image_unblockedSet g P.any pairs pairs

/-- Weak bidirection commutes with the image under a map of pairs, for the preferences pulled
back along it. -/
theorem image_superoptimalSet {F' : Type*} {M' : Type*} (g : F' × M' → F × M)
    (pairs : Set (F' × M')) (P : Preferences F M) (hwf : (g '' pairs).WellFoundedOn P.any) :
    g '' superoptimalSet pairs (P.comap g) = superoptimalSet (g '' pairs) P := by
  have hwf' : pairs.WellFoundedOn (P.comap g).any := (Set.wellFoundedOn_image (f := g)).1 hwf
  refine eq_superoptimalSet_of_isFixedPt _ P hwf ?_
  rw [IsFixedPt, ← image_unblockedSet]
  exact congrArg _ (isFixedPt_superoptimalSet pairs (P.comap g) hwf')

/-- Relabelling forms and meanings injectively relabels the super-optimal pairs of a harmony. -/
theorem superoptimalSet_image [LT α] {f : F × M → α} {F' : Type*} {M' : Type*} {φ : F' → F}
    {ψ : M' → M} (hφ : Injective φ) (hψ : Injective ψ) (pairs : Set (F' × M'))
    (hf : (f '' (Prod.map φ ψ '' pairs)).IsWF) :
    superoptimalSet (Prod.map φ ψ '' pairs) (ofHarmony f) =
      Prod.map φ ψ '' superoptimalSet pairs (ofHarmony (f ∘ Prod.map φ ψ)) := by
  rw [← comap_ofHarmony f hφ hψ, image_superoptimalSet _ _ _ (wellFoundedOn_ofHarmony hf)]

end Step

/-! ### Blutner's mutual recursion -/

section Weak

variable (pairs : Set (F × M)) (P : Preferences F M)

/-- In the weak version of bidirection `Q` collects the pairs that `I` does not block for the
speaker and `I` the pairs that `Q` does not block for the hearer. -/
def IsWeakSolution (Q I : Set (F × M)) : Prop :=
  unblockedSet P.speaker pairs I = Q ∧ unblockedSet P.hearer pairs Q = I

theorem exists_isWeakSolution : ∃ Q I, IsWeakSolution pairs P Q I :=
  let Φ : Set (F × M) →o Set (F × M) :=
    ⟨unblockedSet P.speaker pairs ∘ unblockedSet P.hearer pairs,
      (unblockedSet_antitone _ pairs).comp (unblockedSet_antitone _ pairs)⟩
  ⟨Φ.gfp, unblockedSet P.hearer pairs Φ.gfp, Φ.map_gfp, rfl⟩

namespace IsWeakSolution

variable {pairs P} {Q I Q' I' : Set (F × M)} {p : F × M}

theorem mem_left (h : IsWeakSolution pairs P Q I) :
    p ∈ Q ↔ p ∈ pairs ∧ ¬ Blocks P.speaker I p := by
  rw [← h.1, mem_unblockedSet]

theorem mem_right (h : IsWeakSolution pairs P Q I) :
    p ∈ I ↔ p ∈ pairs ∧ ¬ Blocks P.hearer Q p := by
  rw [← h.2, mem_unblockedSet]

theorem left_subset (h : IsWeakSolution pairs P Q I) : Q ⊆ pairs := fun _ hx ↦ (h.mem_left.1 hx).1

theorem right_subset (h : IsWeakSolution pairs P Q I) : I ⊆ pairs := fun _ hx ↦ (h.mem_right.1 hx).1

theorem strongOptimalSet_subset_inter (h : IsWeakSolution pairs P Q I) :
    strongOptimalSet pairs P ⊆ Q ∩ I := fun _ hp ↦
  ⟨h.mem_left.2 ⟨hp.1, fun hb ↦ hp.2 ((blocks_any_iff ..).2 (.inl (hb.mono h.right_subset)))⟩,
    h.mem_right.2 ⟨hp.1, fun hb ↦ hp.2 ((blocks_any_iff ..).2 (.inr (hb.mono h.left_subset)))⟩⟩

/-- When the hearer has no preferences, the hearer's side keeps the whole generator and the
speaker's side the strongly optimal pairs. -/
theorem eq_of_forall_not_hearer (hh : ∀ q p, ¬ P.hearer q p) (h : IsWeakSolution pairs P Q I) :
    I = pairs ∧ Q = strongOptimalSet pairs P := by
  have hI : I = pairs := by
    rw [← h.2]
    exact Set.ext fun p ↦ and_iff_left fun ⟨q, _, hq⟩ ↦ hh q p hq
  refine ⟨hI, ?_⟩
  rw [← h.1, hI]
  exact Set.ext fun p ↦ and_congr_right fun _ ↦ not_congr
    ⟨fun hb ↦ (blocks_any_iff ..).2 (.inl hb),
      fun hb ↦ ((blocks_any_iff ..).1 hb).resolve_right fun ⟨q, _, hq⟩ ↦ hh q p hq⟩

/-- With a well-founded preference, the mutual recursion has at most one solution: a
disagreement with no disagreement preferred to it is decided by the agreement below it. -/
theorem unique (hwf : pairs.WellFoundedOn P.any) (h : IsWeakSolution pairs P Q I)
    (h' : IsWeakSolution pairs P Q' I') : Q = Q' ∧ I = I' := by
  suffices hall : ∀ p, (p ∈ Q ↔ p ∈ Q') ∧ (p ∈ I ↔ p ∈ I') from
    ⟨Set.ext fun p ↦ (hall p).1, Set.ext fun p ↦ (hall p).2⟩
  by_contra hne
  have hD : {p | ¬ ((p ∈ Q ↔ p ∈ Q') ∧ (p ∈ I ↔ p ∈ I'))}.Nonempty := not_forall.1 hne
  have hDp : {p | ¬ ((p ∈ Q ↔ p ∈ Q') ∧ (p ∈ I ↔ p ∈ I'))} ⊆ pairs := fun p hp ↦
    by_contra fun hpG ↦ hp ⟨by simp [h.mem_left, h'.mem_left, hpG],
      by simp [h.mem_right, h'.mem_right, hpG]⟩
  obtain ⟨p, hp, hmin⟩ := hwf.exists_forall_not hDp hD
  have hbelow : ∀ q, P.any q p → (q ∈ Q ↔ q ∈ Q') ∧ (q ∈ I ↔ q ∈ I') :=
    fun q hq ↦ not_not.1 fun hn ↦ hmin q hn hq
  exact hp ⟨by rw [h.mem_left, h'.mem_left, blocks_congr fun q hq ↦ (hbelow q (.inl hq)).2],
    by rw [h.mem_right, h'.mem_right, blocks_congr fun q hq ↦ (hbelow q (.inr hq)).1]⟩

/-- Along a transitive relation, `B` and `A ∩ B` block the same pairs, where `A` is what `B` leaves
unblocked: a blocker in `B` with no blocker in `B` preferred to it is itself unblocked by `B`. -/
private theorem blocks_inter_iff {r : F × M → F × M → Prop} [IsTrans (F × M) r]
    (hwf : pairs.WellFoundedOn r) {A B : Set (F × M)} (hA : unblockedSet r pairs B = A)
    (hB : B ⊆ pairs) : Blocks r (A ∩ B) p ↔ Blocks r B p := by
  refine ⟨.mono Set.inter_subset_right, fun hb ↦ ?_⟩
  obtain ⟨q, ⟨hqB, hqp⟩, hmin⟩ := hwf.exists_forall_not (s := {q ∈ B | r q p})
    ((Set.sep_subset _ _).trans hB) hb
  exact ⟨q, ⟨hA ▸ ⟨hB hqB, fun ⟨s, hsB, hsq⟩ ↦ hmin s ⟨hsB, _root_.trans hsq hqp⟩ hsq⟩, hqB⟩, hqp⟩

variable [IsTrans (F × M) P.speaker] [IsTrans (F × M) P.hearer]

/-- The pairs satisfying both principles are a fixed point of the blocking step. -/
theorem isFixedPt_inter (hwf : pairs.WellFoundedOn P.any) (h : IsWeakSolution pairs P Q I) :
    IsFixedPt (unblockedSet P.any pairs) (Q ∩ I) := by
  ext p
  have hq := blocks_inter_iff (r := P.speaker) (p := p)
    (hwf.mono (fun _ _ ↦ Or.inl) subset_rfl) h.1 h.right_subset
  have hi := blocks_inter_iff (r := P.hearer) (p := p)
    (hwf.mono (fun _ _ ↦ Or.inr) subset_rfl) h.2 h.left_subset
  rw [Set.inter_comm] at hi
  simp only [mem_unblockedSet, Set.mem_inter_iff, h.mem_left, h.mem_right, blocks_any_iff,
    not_or, hq, hi]
  tauto

/-- When each of the two has transitive preferences and preference is well-founded on the
generator, the pairs satisfying both principles of the mutual recursion are exactly the
super-optimal pairs. -/
theorem inter_eq_superoptimalSet (hwf : pairs.WellFoundedOn P.any)
    (h : IsWeakSolution pairs P Q I) : Q ∩ I = superoptimalSet pairs P :=
  eq_superoptimalSet_of_isFixedPt pairs P hwf (h.isFixedPt_inter hwf)

end IsWeakSolution

end Weak

/-! ### Stages

The cumulative construction of the super-optimal pairs, the `transfiniteIterate` of a step adding
the most harmonic of the remaining pairs. The step is not monotone, so `OrdinalApprox` does not
apply to it. -/

section Stages

section Defs

variable (pairs : Set (F × M))

/-- The pairs of `pairs` sharing no component with a pair of `X`. -/
def remaining (X : Set (F × M)) : Set (F × M) := {p ∈ pairs | ∀ q ∈ X, ¬ Competes q p}

theorem remaining_antitone : Antitone (remaining pairs) :=
  fun _ _ hXY _ hp ↦ ⟨hp.1, fun q hq ↦ hp.2 q (hXY hq)⟩

variable {pairs} in
theorem notMem_of_mem_remaining {X : Set (F × M)} {p : F × M} (hp : p ∈ remaining pairs X) :
    p ∉ X := fun hpX ↦ hp.2 p hpX (.inl rfl)

variable [LE α] (f : F × M → α)

/-- One stage: add the most harmonic of the remaining pairs. -/
def stageStep (X : Set (F × M)) : Set (F × M) :=
  X ∪ {p | MinimalFor (· ∈ remaining pairs X) f p}

variable {J : Type*} [LinearOrder J] [WellFoundedLT J]

/-- The stages of the construction, indexed by any well-order: empty at the bottom (`stage_bot`),
one step further at a successor (`stage_succ`), the union of the earlier stages at a limit
(`stage_of_isSuccLimit`). -/
noncomputable def stage (j : J) : Set (F × M) := supTransfiniteIterate (stageStep pairs f) j ∅

@[simp] theorem stage_bot [OrderBot J] : stage pairs f (⊥ : J) = ∅ :=
  supTransfiniteIterate_bot _ _

theorem stage_succ [SuccOrder J] [NoMaxOrder J] (j : J) :
    stage pairs f (Order.succ j) = stageStep pairs f (stage pairs f j) :=
  supTransfiniteIterate_succ _ _ j

theorem stage_mono [OrderBot J] : Monotone (stage pairs f : J → _) :=
  supTransfiniteIterate_monotone _ fun _ ↦ Set.subset_union_left

theorem stage_of_isSuccLimit {a : J} (ha : Order.IsSuccLimit a) :
    stage pairs f a = ⋃ b < a, stage pairs f b := by
  rw [stage, supTransfiniteIterate_limit _ _ ha]
  ext x
  simp [stage]

end Defs

variable [LinearOrder α] {pairs : Set (F × M)} {f : F × M → α}

/-- The two invariants of the stages against the super-optimal pairs, preserved by one stage. -/
private theorem stageStep_invariant (hf : (f '' pairs).IsWF) {X : Set (F × M)}
    (hX : X ⊆ superoptimalSet pairs (ofHarmony f))
    (hr : superoptimalSet pairs (ofHarmony f) \ X ⊆ remaining pairs X) :
    stageStep pairs f X ⊆ superoptimalSet pairs (ofHarmony f) ∧
      superoptimalSet pairs (ofHarmony f) \ stageStep pairs f X ⊆
        remaining pairs (stageStep pairs f X) := by
  have hmin : ∀ p, MinimalFor (· ∈ remaining pairs X) f p →
      p ∈ superoptimalSet pairs (ofHarmony f) :=
    fun p hp ↦ (mem_superoptimalSet_ofHarmony hf).2 ⟨hp.1.1, fun ⟨e, he, hadj, hlt⟩ ↦ by
      by_cases heX : e ∈ X
      · exact hp.1.2 e heX hadj
      · exact hp.not_prop_of_lt hlt (hr ⟨he, heX⟩)⟩
  refine ⟨Set.union_subset hX hmin, fun p ⟨hpO, hpS⟩ ↦ ?_⟩
  have hp0 : p ∈ remaining pairs X := hr ⟨hpO, fun hpX ↦ hpS (.inl hpX)⟩
  refine ⟨hp0.1, fun q hq ↦ ?_⟩
  obtain hq | hq := hq
  · exact hp0.2 q hq
  · intro hadj
    have hqO := hmin q hq
    have h1 : ¬ f q < f p := fun hlt ↦
      ((mem_superoptimalSet_ofHarmony hf).1 hpO).2 ⟨q, hqO, hadj, hlt⟩
    have h2 : ¬ f p < f q := fun hlt ↦ ((mem_superoptimalSet_ofHarmony hf).1 hqO).2
      ⟨p, hpO, hadj.imp Eq.symm Eq.symm, hlt⟩
    have heq : f p = f q := (not_lt.1 h1).antisymm (not_lt.1 h2)
    exact hpS (.inr (minimalFor_iff_forall_lt.2 ⟨hp0, fun j hj ↦ hq.not_prop_of_lt (heq ▸ hj)⟩))

section Index

variable {J : Type*} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] [NoMaxOrder J]

private theorem stage_invariant (hf : (f '' pairs).IsWF) (a : J) :
    stage pairs f a ⊆ superoptimalSet pairs (ofHarmony f) ∧
      superoptimalSet pairs (ofHarmony f) \ stage pairs f a ⊆
        remaining pairs (stage pairs f a) := by
  induction a using SuccOrder.limitRecOn with
  | isMin a ha =>
    rw [ha.eq_bot, stage_bot]
    exact ⟨Set.empty_subset _,
      fun p hp ↦ ⟨superoptimalSet_subset pairs (ofHarmony f) hp.1, by simp⟩⟩
  | succ a _ ih =>
    rw [stage_succ]
    exact stageStep_invariant hf ih.1 ih.2
  | isSuccLimit a ha ih =>
    rw [stage_of_isSuccLimit pairs f ha]
    refine ⟨Set.iUnion₂_subset fun b hb ↦ (ih b hb).1, fun p ⟨hpO, hpS⟩ ↦
      ⟨superoptimalSet_subset pairs (ofHarmony f) hpO, fun q hq ↦ ?_⟩⟩
    obtain ⟨b, hb, hq⟩ := Set.mem_iUnion₂.1 hq
    exact ((ih b hb).2 ⟨hpO, fun hp ↦ hpS (Set.mem_iUnion₂.2 ⟨b, hb, hp⟩)⟩).2 q hq

/-- Every stage consists of super-optimal pairs. -/
theorem stage_subset_superoptimalSet (hf : (f '' pairs).IsWF) (a : J) :
    stage pairs f a ⊆ superoptimalSet pairs (ofHarmony f) :=
  (stage_invariant hf a).1

/-- A super-optimal pair outside a stage shares no component with it. -/
theorem superoptimalSet_diff_stage_subset_remaining (hf : (f '' pairs).IsWF) (a : J) :
    superoptimalSet pairs (ofHarmony f) \ stage pairs f a ⊆ remaining pairs (stage pairs f a) :=
  (stage_invariant hf a).2

/-- A stage leaving no pair remaining is the set of super-optimal pairs. -/
theorem stage_eq_of_remaining_eq_empty (hf : (f '' pairs).IsWF) {a : J}
    (ha : remaining pairs (stage pairs f a) = ∅) :
    stage pairs f a = superoptimalSet pairs (ofHarmony f) :=
  (stage_subset_superoptimalSet hf a).antisymm fun p hp ↦ by_contra fun hpS ↦
    Set.notMem_empty p (ha ▸ superoptimalSet_diff_stage_subset_remaining hf a ⟨hp, hpS⟩)

end Index

/-- Some stage leaves no pair remaining: otherwise the stages would be strictly increasing, an
injection of the ordinals into a set. -/
theorem exists_remaining_stage_eq_empty (hf : (f '' pairs).IsWF) :
    ∃ a : Ordinal.{max u v}, remaining pairs (stage pairs f a) = ∅ := by
  by_contra! hne
  refine not_injective_of_ordinal.{max u v} (stage pairs f : Ordinal.{max u v} → Set (F × M))
    (.of_lt_imp_ne fun a b hab heq ↦ ?_)
  obtain ⟨p, hp⟩ := Set.IsPWO.exists_minimalFor f _
    (hf.mono (Set.image_mono (Set.sep_subset _ _))).isPWO (hne a)
  refine notMem_of_mem_remaining hp.prop (heq ▸ stage_mono pairs f (Order.succ_le_of_lt hab) ?_)
  rw [stage_succ]
  exact .inr hp

/-- The stages exhaust the super-optimal pairs. -/
theorem iUnion_stage (hf : (f '' pairs).IsWF) :
    ⋃ a : Ordinal.{max u v}, stage pairs f a = superoptimalSet pairs (ofHarmony f) := by
  obtain ⟨a, ha⟩ := exists_remaining_stage_eq_empty hf
  exact (Set.iUnion_subset fun b ↦ stage_subset_superoptimalSet hf b).antisymm
    ((stage_eq_of_remaining_eq_empty hf ha).symm.subset.trans (Set.subset_iUnion _ a))

/-- A pair remaining after stage `n` has at least `n` harmonies below its own. -/
private theorem le_ncard_lt (hV : (f '' pairs).Finite) (n : ℕ) {p : F × M}
    (hp : p ∈ remaining pairs (stage pairs f n)) :
    n ≤ {v ∈ f '' pairs | v < f p}.ncard := by
  induction n generalizing p with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [← Order.succ_eq_add_one, stage_succ] at hp
    have hp0 := remaining_antitone pairs Set.subset_union_left hp
    obtain ⟨q, hq, hqp⟩ : ∃ q ∈ remaining pairs (stage pairs f n), f q < f p := by
      by_contra! hmin
      exact notMem_of_mem_remaining hp (.inr (minimalFor_iff_forall_lt.2
        ⟨hp0, fun j hj hmem ↦ absurd hj (not_lt.2 (hmin j hmem))⟩))
    calc n + 1 ≤ {v ∈ f '' pairs | v < f q}.ncard + 1 := Nat.succ_le_succ (ih hq)
      _ = (insert (f q) {v ∈ f '' pairs | v < f q}).ncard :=
        (Set.ncard_insert_of_notMem (s := {v ∈ f '' pairs | v < f q}) (fun h ↦ lt_irrefl _ h.2)
          (hV.subset (Set.sep_subset _ _))).symm
      _ ≤ {v ∈ f '' pairs | v < f p}.ncard := Set.ncard_le_ncard
        (Set.insert_subset ⟨⟨q, hq.1, rfl⟩, hqp⟩ fun _ hv ↦ ⟨hv.1, hv.2.trans hqp⟩)
        (hV.subset (Set.sep_subset _ _))

/-- When the generator has at most `n` harmonies, stage `n` is the set of super-optimal pairs. -/
theorem stage_eq_superoptimalSet_of_encard_le {n : ℕ} (hn : (f '' pairs).encard ≤ n) :
    stage pairs f n = superoptimalSet pairs (ofHarmony f) := by
  obtain ⟨hV, hn⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hn
  refine stage_eq_of_remaining_eq_empty hV.isWF (Set.eq_empty_of_forall_notMem fun p hp ↦ ?_)
  have hlt : {v ∈ f '' pairs | v < f p}.ncard < (f '' pairs).ncard := Set.ncard_lt_ncard
    ⟨Set.sep_subset _ _, fun h ↦ lt_irrefl _ (h ⟨p, hp.1, rfl⟩).2⟩ hV
  have := le_ncard_lt hV n hp
  omega

end Stages

/-! ### Markedness and the division of labour -/

section Markedness

open Set (univ mem_graphOn)

variable [LinearOrder F] [LinearOrder M] (pairs : Set (F × M))

/-- On a generator well-founded in the two orders and containing the graph of an isomorphism `e`
between them, the super-optimal pairs are exactly that graph. This is the division of pragmatic
labour. -/
theorem superoptimalSet_ofOrders_eq_graphOn (e : F ≃o M) (h : pairs.IsWF)
    (he : univ.graphOn e ⊆ pairs) : superoptimalSet pairs ofOrders = univ.graphOn e := by
  refine (eq_superoptimalSet_of_isFixedPt pairs _ (wellFoundedOn_ofOrders h) ?_).symm
  ext ⟨a, b⟩
  change (a, b) ∈ pairs ∧ ¬ Blocks ofOrders.any (univ.graphOn e) (a, b) ↔ (a, b) ∈ univ.graphOn e
  refine ⟨fun ⟨_, hb⟩ ↦ mem_graphOn.2 ⟨trivial, ?_⟩, fun hab ↦ ⟨he hab, ?_⟩⟩
  · refine not_not.1 fun hne ↦ (lt_or_gt_of_ne hne).elim (fun hlt ↦ ?_) fun hlt ↦ ?_
    · exact hb ⟨(a, e a), ⟨a, trivial, rfl⟩, .inr ⟨rfl, hlt⟩⟩
    · exact hb ⟨(e.symm b, b), ⟨e.symm b, trivial, by simp⟩, .inl ⟨rfl, e.symm_apply_lt.2 hlt⟩⟩
  · obtain ⟨-, rfl⟩ : a ∈ univ ∧ e a = b := mem_graphOn.1 hab
    rintro ⟨_, ⟨c, -, rfl⟩, ⟨hc, hlt⟩ | ⟨hc, hlt⟩⟩
    · obtain rfl : c = a := e.injective hc
      exact lt_irrefl _ hlt
    · obtain rfl : c = a := hc
      exact lt_irrefl _ hlt

/-- The division of pragmatic labour under every harmony strictly monotone in the two orders. -/
theorem superoptimalSet_eq_graphOn [Preorder α] {f : F × M → α} (e : F ≃o M) (hf : StrictMono f)
    (h : pairs.IsWF) (he : univ.graphOn e ⊆ pairs) :
    superoptimalSet pairs (ofHarmony f) = univ.graphOn e := by
  rw [ofHarmony_eq_ofOrders hf, superoptimalSet_ofOrders_eq_graphOn pairs e h he]

end Markedness

/-! ### Computable forms -/

section Finset

variable (pairs : Finset (F × M)) (P : Preferences F M)
  [DecidableRel P.speaker] [DecidableRel P.hearer] {S : Finset (F × M)} {p : F × M}

/-- The pairs of `pairs` that `S` does not block. -/
def unblocked (S : Finset (F × M)) : Finset (F × M) := pairs.filter fun p ↦ ¬ Blocks P.any ↑S p

variable {pairs P} in
@[simp] theorem mem_unblocked : p ∈ unblocked pairs P S ↔ p ∈ pairs ∧ ¬ Blocks P.any ↑S p :=
  Finset.mem_filter

@[simp] theorem coe_unblocked :
    (↑(unblocked pairs P S) : Set (F × M)) = unblockedSet P.any ↑pairs ↑S :=
  Finset.coe_filter _ _

theorem unblocked_subset : unblocked pairs P S ⊆ pairs := Finset.filter_subset _ _

theorem unblocked_antitone : Antitone (unblocked pairs P) := fun _ _ hST _ hp ↦
  mem_unblocked.2 ⟨(mem_unblocked.1 hp).1,
    fun hb ↦ (mem_unblocked.1 hp).2 (hb.mono (Finset.coe_subset.2 hST))⟩

/-- Strong bidirection, computably. -/
def strongOptimal : Finset (F × M) := unblocked pairs P pairs

variable {pairs P} in
@[simp] theorem mem_strongOptimal :
    p ∈ strongOptimal pairs P ↔ p ∈ pairs ∧ ¬ Blocks P.any ↑pairs p :=
  mem_unblocked

theorem coe_strongOptimal : (↑(strongOptimal pairs P) : Set (F × M)) = strongOptimalSet ↑pairs P :=
  coe_unblocked pairs P

variable [DecidableEq F] [DecidableEq M]

/-- The squared blocking step iterated from `S` until it is fixed, at most `n` times; the
computation behind `superoptimal`. -/
def superoptimalAux (S : Finset (F × M)) : ℕ → Finset (F × M)
  | 0 => S
  | n + 1 =>
    if unblocked pairs P (unblocked pairs P S) = S then S
    else superoptimalAux (unblocked pairs P (unblocked pairs P S)) n

private theorem superoptimalAux_spec (S : Finset (F × M)) (n : ℕ) :
    ∃ k ≤ n, superoptimalAux pairs P S n = (unblocked pairs P ∘ unblocked pairs P)^[k] S ∧
      (IsFixedPt (unblocked pairs P ∘ unblocked pairs P) (superoptimalAux pairs P S n) ∨
        k = n) := by
  induction n generalizing S with
  | zero => exact ⟨0, le_rfl, rfl, .inr rfl⟩
  | succ n ih =>
    by_cases h : unblocked pairs P (unblocked pairs P S) = S
    · exact ⟨0, Nat.zero_le _, by simp [superoptimalAux, h],
        .inl (by simp [superoptimalAux, h, IsFixedPt])⟩
    · obtain ⟨k, hk, hT, hfix⟩ := ih (unblocked pairs P (unblocked pairs P S))
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [iterate_succ_apply, comp_apply, ← hT]; simp [superoptimalAux, h]
      · simpa [superoptimalAux, h] using hfix.imp_right fun hk ↦ by omega

/-- The super-optimal pairs, computably: the squared blocking step iterated from `pairs` until
fixed, which happens within `pairs.card` steps. Equality with a literal `Finset` is closed by
`decide`. -/
def superoptimal : Finset (F × M) := superoptimalAux pairs P pairs pairs.card

private theorem isFixedPt_iterate_card {β : Type*} {g : Finset β → Finset β} (hg : Monotone g)
    {s : Finset β} (hs : g s ⊆ s) : IsFixedPt g (g^[s.card] s) := by
  have hdesc : ∀ n, g^[n + 1] s ⊆ g^[n] s := fun n ↦ by
    induction n with
    | zero => exact hs
    | succ n ih =>
      have := hg ih
      rwa [← iterate_succ_apply' g, ← iterate_succ_apply' g] at this
  have key : ∀ n, IsFixedPt g (g^[n] s) ∨ (g^[n] s).card + n ≤ s.card := fun n ↦ by
    induction n with
    | zero => exact .inr (by simp)
    | succ n ih =>
      by_cases hfix : IsFixedPt g (g^[n] s)
      · exact .inl (by rw [iterate_succ_apply', hfix.eq]; exact hfix)
      · have hlt : (g^[n + 1] s).card < (g^[n] s).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hdesc n,
            fun h ↦ hfix (by show g (g^[n] s) = g^[n] s; rw [← iterate_succ_apply' g, h])⟩)
        exact .inr (by have := ih.resolve_left hfix; omega)
  rcases key s.card with h | h
  · exact h
  · have hempty : g^[s.card] s = ∅ := Finset.card_eq_zero.1 (by omega)
    have hsub := hdesc s.card
    rw [iterate_succ_apply', hempty] at hsub
    show g (g^[s.card] s) = g^[s.card] s
    rw [hempty]
    exact Finset.subset_empty.1 hsub

theorem coe_superoptimal : (↑(superoptimal pairs P) : Set (F × M)) = superoptimalSet ↑pairs P := by
  have hcoe : ∀ n, (↑((unblocked pairs P ∘ unblocked pairs P)^[n] pairs) : Set (F × M)) =
      (unblockedSq ↑pairs P)^[n] ↑pairs := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; simp
  have hle : ∀ n, (unblockedSq ↑pairs P).gfp ≤ (unblockedSq ↑pairs P)^[n] ↑pairs := fun n ↦ by
    induction n with
    | zero => exact superoptimalSet_subset _ _
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (unblockedSq ↑pairs P).map_gfp.symm.le.trans ((unblockedSq ↑pairs P).monotone ih)
  obtain ⟨k, -, hT, hfix⟩ := superoptimalAux_spec pairs P pairs pairs.card
  have hfix : IsFixedPt (unblocked pairs P ∘ unblocked pairs P) (superoptimal pairs P) :=
    hfix.elim id fun hk ↦ by
      rw [superoptimal, hT, hk]
      exact isFixedPt_iterate_card ((unblocked_antitone pairs P).comp (unblocked_antitone pairs P))
        (unblocked_subset pairs P (S := unblocked pairs P pairs))
  have hΦ : unblockedSq ↑pairs P ↑(superoptimal pairs P) = ↑(superoptimal pairs P) := by
    simpa using congrArg (fun s : Finset (F × M) ↦ (↑s : Set (F × M))) hfix.eq
  refine le_antisymm (le_gfp _ hΦ.ge) ?_
  rw [superoptimal, hT, hcoe]
  exact hle k

theorem superoptimal_subset : superoptimal pairs P ⊆ pairs := by
  rw [← Finset.coe_subset, coe_superoptimal]
  exact superoptimalSet_subset _ _

theorem strongOptimal_subset_superoptimal : strongOptimal pairs P ⊆ superoptimal pairs P := by
  rw [← Finset.coe_subset, coe_strongOptimal, coe_superoptimal]
  exact strongOptimalSet_subset_superoptimalSet _ _

end Finset

/-- The fixed-point equation of a harmony, computably. A finite set of harmonies is well-founded
once the order is a preorder. -/
theorem mem_superoptimal [Preorder α] [DecidableEq F] [DecidableEq M] [DecidableLT α]
    (pairs : Finset (F × M)) (f : F × M → α) {p : F × M} :
    p ∈ superoptimal pairs (ofHarmony f) ↔
      p ∈ pairs ∧ ¬ Blocks (ofHarmony f).any ↑(superoptimal pairs (ofHarmony f)) p := by
  rw [← Finset.mem_coe, coe_superoptimal,
    mem_superoptimalSet _ _ (wellFoundedOn_ofHarmony (pairs.finite_toSet.image f).isWF),
    Finset.mem_coe]

end BidirectionalOT
