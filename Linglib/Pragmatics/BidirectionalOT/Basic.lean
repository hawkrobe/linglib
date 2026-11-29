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

Read as domination, the preference of either makes the strongly optimal pairs the core of the
generator and a set kept by weak bidirection a stable set of it. A stable set need not exist or
be unique; when preference is well-founded on the generator there is exactly one.

The rest of the theory is in the files beside this one: the mutual recursion of the speaker's and
the hearer's side in `Recursion`, the cumulative construction from a harmony in `Stages`, the
division of pragmatic labour in `DivisionOfLabour`, and the two sets as `Finset`s in `Computable`.

## Main definitions

* `BidirectionalOT.strongOptimalSet`: the pairs that the generator does not block.
* `BidirectionalOT.superoptimalSet`: the super-optimal pairs, the greatest fixed point of the
  squared blocking step.

## Main results

* `BidirectionalOT.mem_strongOptimalSet`: a pair is strongly optimal when neither the speaker nor
  the hearer prefers another pair of the generator.
* `BidirectionalOT.eq_superoptimalSet_of_isStableSet`: when preference is well-founded on the
  generator, the super-optimal pairs are its only stable set.
* `BidirectionalOT.superoptimalSet_eq_strongOptimalSet`: when preference is transitive as well,
  weak bidirection keeps the strongly optimal pairs only.
* `BidirectionalOT.superoptimalSet_union`: generators between which there are no preferences are
  evaluated separately.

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
* Merging two forms of one extension changes the super-optimal pairs, where the listener of
  `RSA.recurse` reads the two forms alike.

## References

* [blutner-2000]
* [jaeger-2002]
* [dekker-van-rooy-2000]
* [horn-1984]
* [atlas-levinson-1981]
-/

@[expose] public section

namespace BidirectionalOT

open Function OrderDual Relation
open OrderHom hiding id

universe u v

variable {X : Type*} {F : Type u} {M : Type v} {α : Type*}

open Preferences

/-! ### The two versions -/

section Step

variable (pairs : Set (F × M)) (P : Preferences F M) {S : Set (F × M)} {p : F × M}

theorem dominates_any_iff :
    Dominates P.any S p ↔ Dominates P.speaker S p ∨ Dominates P.hearer S p := by
  simp only [Dominates, Preferences.any, and_or_left, exists_or]

theorem dominates_any_ofHarmony_iff [LT α] {f : F × M → α} :
    Dominates (ofHarmony f).any S p ↔ ∃ q ∈ S, Competes q p ∧ f q < f p :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ any_ofHarmony_iff

/-- Strong bidirection keeps the pairs that no pair of `pairs` blocks, the core of the generator
under the preference of either. -/
def strongOptimalSet : Set (F × M) := core P.any pairs

variable {pairs P} in
/-- A pair is strongly optimal when neither the speaker nor the hearer prefers another pair of
the generator, the Nash equilibria of the game of the two. -/
theorem mem_strongOptimalSet : p ∈ strongOptimalSet pairs P ↔
    p ∈ pairs ∧ (∀ q ∈ pairs, ¬ P.speaker q p) ∧ ∀ q ∈ pairs, ¬ P.hearer q p := by
  exact ⟨fun h ↦ ⟨h.1, fun q hq hs ↦ h.2 ⟨q, hq, .inl hs⟩, fun q hq hh ↦ h.2 ⟨q, hq, .inr hh⟩⟩,
    fun h ↦ ⟨h.1, fun ⟨q, hq, hc⟩ ↦ hc.elim (h.2.1 q hq) (h.2.2 q hq)⟩⟩

/-- The super-optimal pairs, the greatest fixed point of the squared blocking step. When
preference is well-founded on the generator it is the unique fixed point of the step itself, the
x-optimal pairs of [jaeger-2002]. -/
noncomputable def superoptimalSet : Set (F × M) := (undominatedSq P.any pairs).gfp

theorem superoptimalSet_subset : superoptimalSet pairs P ⊆ pairs := by
  rw [superoptimalSet, ← (undominatedSq P.any pairs).map_gfp]
  exact undominated_subset _ _

/-- Optimal pairs are super-optimal. -/
theorem strongOptimalSet_subset_superoptimalSet :
    strongOptimalSet pairs P ⊆ superoptimalSet pairs P :=
  le_gfp _ (undominated_antitone P.any pairs (undominated_subset P.any pairs))

/-- When preference is well-founded on the generator, the super-optimal pairs are a stable set
of the generator. -/
theorem isStableSet_superoptimalSet (h : pairs.WellFoundedOn P.any) :
    IsStableSet P.any pairs (superoptimalSet pairs P) :=
  isStableSet_gfp P.any pairs h

/-- A pair is super-optimal iff it lies in the generator and no super-optimal pair blocks it. -/
theorem mem_superoptimalSet (h : pairs.WellFoundedOn P.any) :
    p ∈ superoptimalSet pairs P ↔ p ∈ pairs ∧ ¬ Dominates P.any (superoptimalSet pairs P) p := by
  conv_lhs => rw [← isStableSet_superoptimalSet pairs P h]
  exact Iff.rfl

/-- When preference is well-founded on the generator, the super-optimal pairs are its only
stable set. -/
theorem eq_superoptimalSet_of_isStableSet (h : pairs.WellFoundedOn P.any)
    (hS : IsStableSet P.any pairs S) : S = superoptimalSet pairs P :=
  hS.eq_gfp h

variable {pairs P}

/-- When preference is transitive and well-founded on the generator, weak bidirection keeps the
strongly optimal pairs only: a blocker with no pair preferred to it is strongly optimal. -/
theorem superoptimalSet_eq_strongOptimalSet (htrans : ∀ a b c, P.any a b → P.any b c → P.any a c)
    (h : pairs.WellFoundedOn P.any) : superoptimalSet pairs P = strongOptimalSet pairs P := by
  refine (eq_superoptimalSet_of_isStableSet pairs P h ?_).symm
  ext p
  rw [mem_undominated]
  refine ⟨fun ⟨hp, hb⟩ ↦ ⟨hp, fun hG ↦ ?_⟩,
    fun hp ↦ ⟨hp.1, fun hb ↦ hp.2 (hb.mono (undominated_subset ..))⟩⟩
  obtain ⟨q, ⟨hq, hqp⟩, hmin⟩ := h.exists_forall_not (s := {q ∈ pairs | P.any q p})
    (Set.sep_subset _ _) hG
  exact hb ⟨q, ⟨hq, fun ⟨r, hr, hrq⟩ ↦ hmin r ⟨hr, htrans r q p hrq hqp⟩ hrq⟩, hqp⟩

theorem mem_superoptimalSet_ofHarmony [LT α] {f : F × M → α} (h : (f '' pairs).IsWF) :
    p ∈ superoptimalSet pairs (ofHarmony f) ↔
      p ∈ pairs ∧ ¬ ∃ q ∈ superoptimalSet pairs (ofHarmony f), Competes q p ∧ f q < f p := by
  rw [mem_superoptimalSet pairs _ (wellFoundedOn_ofHarmony h), dominates_any_ofHarmony_iff]

/-! ### Locality -/

/-- Generators between which neither the speaker nor the hearer has a preference are evaluated
separately. -/
theorem superoptimalSet_union {A B : Set (F × M)} (hwf : (A ∪ B).WellFoundedOn P.any)
    (h : ∀ p ∈ A, ∀ q ∈ B, ¬ P.any p q ∧ ¬ P.any q p) :
    superoptimalSet (A ∪ B) P = superoptimalSet A P ∪ superoptimalSet B P := by
  have hA := hwf.subset Set.subset_union_left
  have hB := hwf.subset Set.subset_union_right
  have hAB : ∀ {p}, p ∈ A → ¬ Dominates P.any (superoptimalSet B P) p :=
    fun hp ⟨q, hq, hc⟩ ↦ (h _ hp q (superoptimalSet_subset B P hq)).2 hc
  have hBA : ∀ {p}, p ∈ B → ¬ Dominates P.any (superoptimalSet A P) p :=
    fun hp ⟨q, hq, hc⟩ ↦ (h q (superoptimalSet_subset A P hq) _ hp).1 hc
  refine (eq_superoptimalSet_of_isStableSet _ P hwf ?_).symm
  ext p
  simp only [mem_undominated, Set.mem_union, mem_superoptimalSet A P hA,
    mem_superoptimalSet B P hB, dominates_union, not_or]
  constructor
  · rintro ⟨hp | hp, hbA, hbB⟩
    · exact .inl ⟨hp, hbA⟩
    · exact .inr ⟨hp, hbB⟩
  · rintro (⟨hp, hb⟩ | ⟨hp, hb⟩)
    · exact ⟨.inl hp, hb, hAB hp⟩
    · exact ⟨.inr hp, hBA hp, hb⟩

/-- Relabelling forms and meanings injectively relabels the super-optimal pairs of a harmony. -/
theorem superoptimalSet_image [LT α] {f : F × M → α} {F' : Type*} {M' : Type*} {φ : F' → F}
    {ψ : M' → M} (hφ : Injective φ) (hψ : Injective ψ) (pairs : Set (F' × M'))
    (hf : (f '' (Prod.map φ ψ '' pairs)).IsWF) :
    superoptimalSet (Prod.map φ ψ '' pairs) (ofHarmony f) =
      Prod.map φ ψ '' superoptimalSet pairs (ofHarmony (f ∘ Prod.map φ ψ)) := by
  have hf' : ((f ∘ Prod.map φ ψ) '' pairs).IsWF := by rwa [Set.image_comp]
  refine (eq_superoptimalSet_of_isStableSet _ _ (wellFoundedOn_ofHarmony hf) ?_).symm
  ext p
  simp only [mem_undominated, Set.mem_image, dominates_any_ofHarmony_iff]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hb⟩
    exact ⟨p, (mem_superoptimalSet_ofHarmony hf').2 ⟨hp, fun ⟨q, hq, hc, hlt⟩ ↦
      hb ⟨_, ⟨q, hq, rfl⟩, hc.imp (congrArg φ) (congrArg ψ), hlt⟩⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hp, hb⟩ := (mem_superoptimalSet_ofHarmony hf').1 hp
    exact ⟨⟨p, hp, rfl⟩, fun ⟨_, ⟨q, hq, rfl⟩, hc, hlt⟩ ↦
      hb ⟨q, hq, hc.imp (@hφ _ _) (@hψ _ _), hlt⟩⟩

end Step

end BidirectionalOT
