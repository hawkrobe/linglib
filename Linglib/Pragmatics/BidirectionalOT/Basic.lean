module

public import Linglib.Pragmatics.BidirectionalOT.Preferences
public import Mathlib.Order.FixedPoints

/-!
# Strong and weak bidirection

A set of form-meaning pairs blocks a pair when the speaker or the hearer prefers one of its
members to it. Strong bidirection keeps the pairs of a generator that the generator does not
block, so that neither the speaker nor the hearer prefers another pair of the generator. Weak
bidirection keeps a set `S` of pairs with `S = {p ∈ pairs | S does not block p}`, the pairs that
no surviving pair blocks.

The rest of the theory is in the files beside this one: the mutual recursion of the speaker's and
the hearer's side in `Recursion`, the cumulative construction from a harmony in `Stages`, the
division of pragmatic labour in `DivisionOfLabour`, and the two sets as `Finset`s in `Computable`.
`Ranking` relates the two sides to the evaluation of optimality theory, and `Game` strong
bidirection to equilibrium.

## Main definitions

* `BidirectionalOT.strongOptimalSet`: the pairs that the generator does not block.
* `BidirectionalOT.superoptimalSet`: the super-optimal pairs, the greatest fixed point of the
  squared blocking step.

## Main results

* `BidirectionalOT.mem_strongOptimalSet`: a pair is strongly optimal when neither the speaker nor
  the hearer prefers another pair of the generator.
* `BidirectionalOT.eq_superoptimalSet_of_isFixedPt`: when preference is well-founded on the
  generator, the super-optimal pairs are the only fixed point of the blocking step.
* `BidirectionalOT.superoptimalSet_eq_strongOptimalSet`: when preference is transitive as well,
  weak bidirection keeps the strongly optimal pairs only.
* `BidirectionalOT.image_strongOptimalSet`, `BidirectionalOT.image_superoptimalSet`: the two
  versions commute with the image under any map of pairs, for the preferences pulled back along
  it, and `BidirectionalOT.superoptimalSet_union` with the union of generators between which
  there are no preferences.
* `BidirectionalOT.image_strongOptimalSet_eq_self`, `BidirectionalOT.image_superoptimalSet_eq_self`:
  a symmetry of the generator and of the preferences is a symmetry of the strongly optimal and of
  the super-optimal pairs.
* `BidirectionalOT.strongOptimalSet_congr`, `BidirectionalOT.superoptimalSet_congr`: the two
  versions depend on the preferences only between the pairs of the generator.

## Implementation notes

* The union of the two preferences is not transitive when each of them is, since a pair the
  speaker prefers to a pair the hearer prefers to a third need not compete with the third. This
  is where weak bidirection parts from strong.
* The super-optimal pairs are defined as a greatest fixed point of the squared step, which exists
  for every generator, and not as a fixed point of the step, which need not exist when preference
  is not well-founded.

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

/-- A symmetry of the generator and of the preferences is a symmetry of the super-optimal pairs:
weak bidirection singles out no pair that the generator and the preferences do not. -/
theorem image_superoptimalSet_eq_self (g : F × M → F × M) (hpairs : g '' pairs = pairs)
    (hP : P.comap g = P) (hwf : pairs.WellFoundedOn P.any) :
    g '' superoptimalSet pairs P = superoptimalSet pairs P := by
  have h := image_superoptimalSet g pairs P (hpairs.symm ▸ hwf)
  rwa [hP, hpairs] at h

theorem image_strongOptimalSet_eq_self (g : F × M → F × M) (hpairs : g '' pairs = pairs)
    (hP : P.comap g = P) : g '' strongOptimalSet pairs P = strongOptimalSet pairs P := by
  have h := image_strongOptimalSet g pairs P
  rwa [hP, hpairs] at h

/-- Strong bidirection depends on the preferences only between the pairs of the generator. -/
theorem strongOptimalSet_congr {P' : Preferences F M}
    (h : ∀ q ∈ pairs, ∀ p ∈ pairs, P.any q p ↔ P'.any q p) :
    strongOptimalSet pairs P = strongOptimalSet pairs P' :=
  unblockedSet_congr pairs h

/-- Weak bidirection depends on the preferences only between the pairs of the generator. -/
theorem superoptimalSet_congr {P' : Preferences F M}
    (h : ∀ q ∈ pairs, ∀ p ∈ pairs, P.any q p ↔ P'.any q p)
    (hwf : pairs.WellFoundedOn P.any) : superoptimalSet pairs P = superoptimalSet pairs P' := by
  have hrel : (fun a b ↦ P'.any a b ∧ a ∈ pairs ∧ b ∈ pairs) =
      fun a b ↦ P.any a b ∧ a ∈ pairs ∧ b ∈ pairs :=
    funext fun a ↦ funext fun b ↦ propext
      ⟨fun ⟨h₁, ha, hb⟩ ↦ ⟨(h a ha b hb).2 h₁, ha, hb⟩,
        fun ⟨h₁, ha, hb⟩ ↦ ⟨(h a ha b hb).1 h₁, ha, hb⟩⟩
  have hwf' : pairs.WellFoundedOn P'.any := by
    rw [Set.wellFoundedOn_iff, hrel]
    exact Set.wellFoundedOn_iff.1 hwf
  refine eq_superoptimalSet_of_isFixedPt pairs P' hwf' ?_
  rw [IsFixedPt, ← unblockedSet_congr pairs fun q hq p hp ↦
    h q (superoptimalSet_subset pairs P hq) p hp]
  exact isFixedPt_superoptimalSet pairs P hwf

/-- Relabelling forms and meanings injectively relabels the super-optimal pairs of a harmony. -/
theorem superoptimalSet_image [LT α] {f : F × M → α} {F' : Type*} {M' : Type*} {φ : F' → F}
    {ψ : M' → M} (hφ : Injective φ) (hψ : Injective ψ) (pairs : Set (F' × M'))
    (hf : (f '' (Prod.map φ ψ '' pairs)).IsWF) :
    superoptimalSet (Prod.map φ ψ '' pairs) (ofHarmony f) =
      Prod.map φ ψ '' superoptimalSet pairs (ofHarmony (f ∘ Prod.map φ ψ)) := by
  rw [← comap_ofHarmony f hφ hψ, image_superoptimalSet _ _ _ (wellFoundedOn_ofHarmony hf)]

end Step

end BidirectionalOT
