module

public import Linglib.Semantics.Quantifier.Frequency
public import Linglib.Semantics.Quantifier.Generic
public import Linglib.Semantics.Quantifier.Predicative
public import Linglib.Semantics.Exhaustification.Cover
public import Linglib.Logic.Trivalent.Supervaluation
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic.NormNum.Inv

/-!
# Guerrini (2026): Genericity in similarity

[guerrini-2026b] analyses *like* in two layers. The first is a gradable relation between
individuals. Two items with sets `P` and `Q` of relevant properties are alike to the degree
`sim P Q = |P ∩ Q| / max |P| |Q|`, the number of properties they share divided by the larger of
the numbers each has. The degree lies between `0` and `1`. It is `1` when the two have the same
properties, and the positive form is true there, false where they share none, and undefined in
between. That is the degree meeting every threshold up to `1`, or none above `0`, and it is the
supervaluation of "both have it" over the properties either has, so the homogeneity of *like* is
homogeneity in the sense of Križ with properties as the specification points. A *with respect
to* phrase quantifies over respects, each a set of properties, where a scalar modifier bears on
their union; the two agree at the top of the scale and come apart below it.

The second layer is the generic operator, which *like* carries in its lexical entry. The paper
leaves the operator open, and the entry here takes any determiner `G` on cases, pairs of an
individual and an index. The complement is a quantifier `Q`, and an item with properties `P` is
like `Q` to degree `d` when `G`, restricted to the cases of the predicative content of `Q` at
the relevant indices, holds of the cases that the item resembles to degree `d`. The subject
enters by its properties and the complement by its cases, so the entry is not symmetric although
the degree is. For *a lawyer* the restrictor is the lawyers. For a proper name at a single index
the entry is the degree of the first layer whenever `G` on a single case says that the matrix
holds of it, as the GEN of a normality does when the case is normal and a threshold on prevalence
does when the case has positive measure. For *every lawyer* with two lawyers the restrictor is
empty, which leaves only the wide-scope reading. A determiner that weakens with its restrictor
makes *like a lawyer* entail *like a British lawyer*, so the non-monotonicity of the
construction excludes the GEN of a monotone normality, and *like a typical lawyer* is *like a
lawyer* under an idempotent one. A disjunctive complement restricts `G` by a union. The
disjunctive statement then entails that one of the two single statements holds and is entailed
by both together, for a GEN with the unions condition and disjunctive rationality, as that of
a ranked normality, and, when the two complements are disjoint, for a threshold on prevalence.
Exhaustifying it against the two then yields their conjunction.

## Implementation notes

* Properties are indexed by a type `ι`, and an item enters through its finite set of relevant
  properties, so that phrasal *like*, which compares two individuals, and clausal *like*, which
  compares two sets of properties, are one function. Restriction to a set `A` of relevant
  properties is intersection with `A`.
* A degree modifier applies the degree predicate at its degree, so the positive and modified
  forms are written `d ≤ sim P Q`. Degrees are rational, being ratios of cardinalities.
* The degree is `1` when neither item has a relevant property, where the paper leaves it
  undefined, so that having the same properties is degree `1` without exception.
* The paper prints the entry with GEN over individuals, and over pairs of an individual and a
  world or an event in its extensions. Cases here are pairs of an individual and an index
  throughout; the entry over individuals is the case of a single index.
* The propositions of the disjunction results are indexed by worlds, each with its own
  determiner, assignment of properties and subject.
* The alternatives of a disjunctive statement are the two single statements, with or without
  the conjunctive alternative, whose restrictor is the intersection of the two. Exhaustification
  is by innocent exclusion and inclusion, where the paper applies an exhaustivity operator
  recursively. The paper does not say what keeps the two single statements from being excluded
  together; here it is a condition on the generic determiner. [nickel-2010], whose disjunction
  is in the matrix, secures it with a homogeneity principle added to an existential GEN.
* The rigid topic and comment structure that keeps quantificational adverbs from binding the
  complement, the embedding under appearance verbs and the adverbial use over events are not
  formalized.

## References

* [guerrini-2026b]
* [partee-1987]
* [kriz-2016]
* [krifka-etal-1995]
* [cohen-1999a]
* [fox-2007]
* [nickel-2010]
* [kraus-lehmann-magidor-1990]
-/

@[expose] public section

namespace Guerrini2026b

open Finset Quantifier Nonmonotonic Exhaustification MeasureTheory
open scoped ENNReal

variable {ι E T W : Type*} [DecidableEq ι] {P Q : Finset ι}

/-! ### The degree of similarity -/

/-- (23), (68): the degree to which two items with relevant properties `P` and `Q` are alike is
the number of properties they share, divided by the larger of the numbers each has. -/
def sim (P Q : Finset ι) : ℚ := if P ∪ Q = ∅ then 1 else #(P ∩ Q) / (max #P #Q : ℕ)

-- (33)
theorem sim_comm (P Q : Finset ι) : sim P Q = sim Q P := by
  rw [sim, sim, union_comm, inter_comm, max_comm]

theorem sim_nonneg (P Q : Finset ι) : 0 ≤ sim P Q := by
  unfold sim
  split_ifs
  exacts [zero_le_one, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem sim_le_one (P Q : Finset ι) : sim P Q ≤ 1 := by
  unfold sim
  split_ifs
  · exact le_rfl
  · exact div_le_one_of_le₀ (Nat.cast_le.2 <|
      (card_le_card inter_subset_left).trans (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem sim_eq_div {n m : ℕ} (h : P ∪ Q ≠ ∅) (hn : #(P ∩ Q) = n) (hm : max #P #Q = m) :
    sim P Q = n / m := by
  simp only [sim, h, ↓reduceIte, hn, hm]

theorem sim_eq_one_iff : sim P Q = 1 ↔ P = Q := by
  constructor
  · intro h
    by_cases hPQ : P ∪ Q = ∅
    · rw [(union_eq_empty.1 hPQ).1, (union_eq_empty.1 hPQ).2]
    · simp only [sim, hPQ, ↓reduceIte] at h
      have hm : max #P #Q ≠ 0 := fun h0 ↦ by simp [h0] at h
      have hn : #(P ∩ Q) = max #P #Q :=
        Nat.cast_injective (R := ℚ) ((div_eq_one_iff_eq (Nat.cast_ne_zero.2 hm)).1 h)
      have h₁ := eq_of_subset_of_card_le inter_subset_left ((le_max_left _ _).trans_eq hn.symm)
      have h₂ := eq_of_subset_of_card_le inter_subset_right ((le_max_right _ _).trans_eq hn.symm)
      exact h₁.symm.trans h₂
  · rintro rfl
    by_cases hP : P ∪ P = ∅
    · simp only [sim, hP, ↓reduceIte]
    · have hne : #P ≠ 0 := card_ne_zero.2 (nonempty_iff_ne_empty.2 (by simpa using hP))
      simp only [sim, hP, ↓reduceIte, inter_self, max_self]
      exact div_self (Nat.cast_ne_zero.2 hne)

theorem sim_eq_zero_iff : sim P Q = 0 ↔ P ∩ Q = ∅ ∧ (P ∪ Q).Nonempty := by
  by_cases h : P ∪ Q = ∅
  · simp [sim, h]
  · have hm : max #P #Q ≠ 0 := fun h0 ↦ h <| union_eq_empty.2
      ⟨card_eq_zero.1 (Nat.le_zero.1 (h0 ▸ le_max_left _ _)),
        card_eq_zero.1 (Nat.le_zero.1 (h0 ▸ le_max_right _ _))⟩
    simp only [sim, h, ↓reduceIte]
    rw [div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero, card_eq_zero, or_iff_left hm,
      and_iff_left (nonempty_iff_ne_empty.2 h)]

-- (40): *exactly like* over the respects together is *exactly like in every respect*
theorem sim_biUnion_eq_one_iff {D : Finset (Finset ι)} :
    sim (P ∩ D.biUnion id) (Q ∩ D.biUnion id) = 1 ↔ ∀ A ∈ D, sim (P ∩ A) (Q ∩ A) = 1 := by
  simp only [sim_eq_one_iff, Finset.ext_iff, mem_inter, mem_biUnion, id]
  refine ⟨fun h A hA i ↦ ?_, fun h i ↦ ?_⟩
  · have := h i
    grind
  · constructor <;> rintro ⟨hi, A, hA, hiA⟩
    exacts [⟨((h A hA i).1 ⟨hi, hiA⟩).1, A, hA, hiA⟩, ⟨((h A hA i).2 ⟨hi, hiA⟩).1, A, hA, hiA⟩]

/-! ### Homogeneity over properties -/

/-- (52): the positive form of *like* is true when the two items have the same relevant
properties, false when they share none, and undefined otherwise. -/
def posLike (P Q : Finset ι) : Trivalent :=
  if sim P Q = 1 then .true else if sim P Q = 0 then .false else .undefined

theorem posLike_eq_true_iff : posLike P Q = .true ↔ sim P Q = 1 := by
  unfold posLike; split_ifs <;> simp_all

theorem posLike_eq_false_iff : posLike P Q = .false ↔ sim P Q = 0 := by
  unfold posLike; split_ifs <;> simp_all

-- (103): strict truth is meeting every threshold
theorem posLike_eq_true_iff_forall : posLike P Q = .true ↔ ∀ θ ≤ 1, θ ≤ sim P Q :=
  posLike_eq_true_iff.trans
    ⟨fun h _ hθ ↦ h ▸ hθ, fun h ↦ (sim_le_one P Q).antisymm (h 1 le_rfl)⟩

-- (103): strict falsity is meeting no positive threshold
theorem posLike_eq_false_iff_forall : posLike P Q = .false ↔ ∀ θ, 0 < θ → ¬ θ ≤ sim P Q :=
  posLike_eq_false_iff.trans
    ⟨fun h _ hθ ↦ h ▸ hθ.not_ge, fun h ↦ by_contra fun h0 ↦
      h _ ((sim_nonneg P Q).lt_of_ne' h0) le_rfl⟩

/-- The positive form of *like* is the supervaluation, over the relevant properties that either
item has, of the statement that both have the property. -/
theorem posLike_eq_supervaluation :
    posLike P Q = Trivalent.supervaluation (P ∪ Q) (· ∈ P ∩ Q) := by
  rcases hs : Trivalent.supervaluation (P ∪ Q) (· ∈ P ∩ Q) with _ | _ | _
  · rw [Trivalent.supervaluation_eq_false_iff] at hs
    exact posLike_eq_false_iff.2 (sim_eq_zero_iff.2 ⟨eq_empty_of_forall_notMem fun i hi ↦
      hs.2 i (mem_union_left _ (mem_inter.1 hi).1) hi, hs.1⟩)
  · rw [Trivalent.supervaluation_eq_undefined_iff] at hs
    obtain ⟨⟨i, -, hi⟩, j, hj, hjPQ⟩ := hs
    have h₁ : posLike P Q ≠ .true := fun ht ↦ by
      obtain rfl := sim_eq_one_iff.1 (posLike_eq_true_iff.1 ht)
      simp at hj hjPQ
      exact hjPQ hj
    have h₀ : posLike P Q ≠ .false := fun hf ↦ by
      have := (sim_eq_zero_iff.1 (posLike_eq_false_iff.1 hf)).1
      exact notMem_empty i (this ▸ hi)
    exact ((Trivalent.trichotomy _).resolve_left h₀).resolve_right h₁
  · rw [Trivalent.supervaluation_eq_true_iff] at hs
    exact posLike_eq_true_iff.2 (sim_eq_one_iff.2 (Finset.ext fun i ↦
      ⟨fun hi ↦ (mem_inter.1 (hs i (mem_union_left _ hi))).2,
        fun hi ↦ (mem_inter.1 (hs i (mem_union_right _ hi))).1⟩))

/-! ### Lexical genericity -/

section Like

variable (G : Det (E × T)) (F : E × T → Finset ι) (C : Set T) (d : ℚ) (P : Finset ι)
  {Q₁ Q₂ : Quantifier E} {L L' : Set E} {j : E} {t : T}

/-- (101): an item with properties `P` is like the quantifier `Q` to degree `d` when the generic
determiner `G`, restricted to the cases of the predicative content of `Q` at the indices `C`,
holds of the cases that the item resembles to degree `d`. -/
def like (Q : Quantifier E) : Prop := G (BE Q ×ˢ C) {c | d ≤ sim P (F c)}

variable {G F C d P}

-- (104): the general reading
theorem like_some : like G F C d P (Det.some L) ↔ G (L ×ˢ C) {c | d ≤ sim P (F c)} := by
  rw [like, BE_some]

/-- (120): *like John* at a single index is the similarity of the first layer when the generic
determiner on a single case says that the matrix holds of it. -/
theorem like_individual (hG : ∀ S, G {(j, t)} S ↔ (j, t) ∈ S) :
    like G F {t} d P (individual j) ↔ d ≤ sim P (F (j, t)) := by
  rw [like, BE_individual, Set.singleton_prod_singleton]
  exact hG _

theorem like_individual_gen {N : Selection (E × T)} (h : (N.select {(j, t)}).Nonempty) :
    like N.gen F {t} d P (individual j) ↔ d ≤ sim P (F (j, t)) :=
  like_individual fun _ ↦ N.gen_singleton_iff h

theorem like_individual_freq [MeasurableSpace (E × T)] [DiscreteMeasurableSpace (E × T)]
    {μ : Measure (E × T)} [IsFiniteMeasure μ] {θ : ℝ≥0∞} (h : μ {(j, t)} ≠ 0) (hθ : θ < 1) :
    like (freq μ (θ < ·)) F {t} d P (individual j) ↔ d ≤ sim P (F (j, t)) :=
  like_individual fun _ ↦ freq_lt_singleton_iff h hθ

/-- (115a): with two lawyers nobody is every lawyer, so being like *every lawyer* in the scope
of the generic determiner is its verdict on the empty restrictor. -/
theorem like_every (hL : L.Nontrivial) :
    like G F C d P (Det.every L) ↔ G ∅ {c | d ≤ sim P (F c)} := by
  have : BE (Det.every L) = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
    hL.not_subset_singleton hz
  rw [like, this, Set.empty_prod]

/-- (72), (73): under a generic determiner that weakens with its restrictor, *like a lawyer*
entails *like a British lawyer*. -/
theorem like_some_anti (hG : G.RestrictorAntitone) (h : L' ⊆ L)
    (hL : like G F C d P (Det.some L)) : like G F C d P (Det.some L') :=
  like_some.2 (hG _ (Set.prod_mono h subset_rfl) (like_some.1 hL))

-- (83): *like a typical lawyer*
theorem like_some_iff_gen_normal {N : Selection (E × T)} (h : IsIdempotentElem N) :
    like N.gen F C d P (Det.some L) ↔ N.gen (N.select (L ×ˢ C)) {c | d ≤ sim P (F c)} :=
  like_some.trans (N.gen_select_iff h).symm

-- (109): a disjunctive complement restricts the generic determiner by a union
theorem like_sup :
    like G F C d P (Q₁ ⊔ Q₂) ↔ G (BE Q₁ ×ˢ C ∪ BE Q₂ ×ˢ C) {c | d ≤ sim P (F c)} := by
  rw [like, map_sup, Set.union_prod]

end Like

/-! ### Two models -/

private theorem mem_minimals_univ {c : Bool × Unit} :
    c ∈ (inferInstance : Preorder (Bool × Unit)).minimals (.univ ×ˢ .univ) ↔ c.1 = false := by
  obtain ⟨b, u⟩ := c
  refine ⟨fun hc ↦ ?_, ?_⟩
  · have := hc.2 (y := (false, ())) (by simp) (Prod.mk_le_mk.2 ⟨Bool.false_le _, le_rfl⟩)
    cases b
    · rfl
    · exact absurd (show true ≤ false from this.1) (by decide)
  · rintro rfl
    exact ⟨by simp, fun _ _ h ↦ Prod.mk_le_mk.2 ⟨Bool.false_le _, le_rfl⟩⟩

private theorem mem_minimals_true {c : Bool × Unit} :
    c ∈ (inferInstance : Preorder (Bool × Unit)).minimals ({true} ×ˢ .univ) ↔ c.1 = true := by
  obtain ⟨b, u⟩ := c
  refine ⟨fun hc ↦ by simpa using hc.1, ?_⟩
  rintro rfl
  exact ⟨by simp, fun y hy _ ↦ Prod.mk_le_mk.2 ⟨by simp_all, le_rfl⟩⟩

-- (72), (73): with the non-British lawyers the more normal, neither statement entails the other
theorem exists_like_some_not_like_some :
    ∃ (N : Selection (Bool × Unit)) (F : Bool × Unit → Finset Bool) (P P' : Finset Bool),
      (like N.gen F .univ 1 P (Det.some .univ) ∧ ¬ like N.gen F .univ 1 P (Det.some {true})) ∧
        ¬ like N.gen F .univ 1 P' (Det.some .univ) ∧ like N.gen F .univ 1 P' (Det.some {true}) := by
  have h₀ : ¬ (1 : ℚ) ≤ 0 := by norm_num
  have h01 : sim ({false} : Finset Bool) {true} = 0 := sim_eq_zero_iff.2 ⟨by decide, by decide⟩
  have h10 : sim ({true} : Finset Bool) {false} = 0 := sim_eq_zero_iff.2 ⟨by decide, by decide⟩
  refine ⟨.minimals inferInstance, fun c ↦ {c.1}, {false}, {true}, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact like_some.2 fun c hc ↦ (sim_eq_one_iff.2 (by rw [mem_minimals_univ.1 hc])).ge
  · intro h
    have h1 := like_some.1 h ((mem_minimals_true (c := (true, ()))).2 rfl)
    exact h₀ (h1.trans_eq h01)
  · intro h
    have h1 := like_some.1 h ((mem_minimals_univ (c := (false, ()))).2 rfl)
    exact h₀ (h1.trans_eq h10)
  · exact like_some.2 fun c hc ↦ (sim_eq_one_iff.2 (by rw [mem_minimals_true.1 hc])).ge

/-- The properties of John (`false`) and Bob (`true`) now (`false`) and usually (`true`). -/
private def gait : Bool × Bool → Finset (Fin 3)
  | (false, false) => {0}
  | (false, true) => {1}
  | (true, true) => {0}
  | (true, false) => {2}

-- (132): John now is like Bob, who is usually as John is now, and Bob now is not like John
theorem exists_like_not_symm :
    ∃ (N : Selection (Bool × Bool)) (F : Bool × Bool → Finset (Fin 3)),
      like N.gen F .univ 1 (F (false, false)) (individual true) ∧
        ¬ like N.gen F .univ 1 (F (true, false)) (individual false) := by
  refine ⟨.restrict {c | c.2 = true}, gait, ?_, fun h ↦ ?_⟩
  · rw [like, BE_individual]
    rintro ⟨e, t⟩ ⟨ht, he⟩
    obtain rfl : t = true := ht
    obtain rfl : e = true := by simpa using he
    exact (sim_eq_one_iff.2 rfl).ge
  · rw [like, BE_individual] at h
    have h1 : (1 : ℚ) ≤ sim (gait (true, false)) (gait (false, true)) :=
      h ⟨rfl, by simp⟩
    rw [sim_eq_zero_iff.2 ⟨by decide, by decide⟩] at h1
    exact absurd h1 (by norm_num)

/-! ### Disjunction -/

section Disjunction

variable (F : W → E × T → Finset ι) (C : Set T) (d : ℚ) (P : W → Finset ι)
  {Q₁ Q₂ : Quantifier E}

section Normality

variable (N : W → Selection (E × T))

set_option quotPrecheck false in
local notation "𝓛" => fun Q : Quantifier E ↦ {w | like (N w).gen (F w) C d (P w) Q}

variable {F C d P N} (hU : ∀ w, (N w).Unions) (hD : ∀ w, (N w).DisjunctivelyRational)
include hU hD

/-- (110): under a GEN with the unions condition and disjunctive rationality, a disjunctive
*like* statement that entails neither of the two single statements strengthens, exhaustified
against them, to their conjunction. -/
theorem exhII_like_sup_gen (h₁ : ¬ 𝓛 (Q₁ ⊔ Q₂) ⊆ 𝓛 Q₁) (h₂ : ¬ 𝓛 (Q₁ ⊔ Q₂) ⊆ 𝓛 Q₂)
    (h : (𝓛 Q₁ ∩ 𝓛 Q₂).Nonempty) :
    exhᴵᴱ⁺ᴵᴵ {𝓛 (Q₁ ⊔ Q₂), 𝓛 Q₁, 𝓛 Q₂} (𝓛 (Q₁ ⊔ Q₂)) = 𝓛 Q₁ ∩ 𝓛 Q₂ :=
  exhII_eq_inter_of_inter_subset
    (fun w hw ↦ (hD w).gen_or (like_sup.1 hw))
    (fun w hw ↦ like_sup.2 ((hU w).gen_union hw.1 hw.2)) h₁ h₂ h

-- fn. 29: the conjunctive alternative restricts GEN by an intersection and is denied
theorem exhII_like_sup_inf_gen (h₁ : ∃ w ∈ 𝓛 (Q₁ ⊔ Q₂) ∩ 𝓛 Q₁, w ∉ 𝓛 Q₂ ∪ 𝓛 (Q₁ ⊓ Q₂))
    (h₂ : ∃ w ∈ 𝓛 (Q₁ ⊔ Q₂) ∩ 𝓛 Q₂, w ∉ 𝓛 Q₁ ∪ 𝓛 (Q₁ ⊓ Q₂))
    (h : ∃ w ∈ 𝓛 Q₁ ∩ 𝓛 Q₂, w ∉ 𝓛 (Q₁ ⊓ Q₂)) :
    exhᴵᴱ⁺ᴵᴵ {𝓛 (Q₁ ⊔ Q₂), 𝓛 Q₁, 𝓛 Q₂, 𝓛 (Q₁ ⊓ Q₂)} (𝓛 (Q₁ ⊔ Q₂)) =
      (𝓛 Q₁ ∩ 𝓛 Q₂) \ 𝓛 (Q₁ ⊓ Q₂) := by
  have hsub : 𝓛 Q₁ ∩ 𝓛 Q₂ ⊆ 𝓛 (Q₁ ⊔ Q₂) := fun w hw ↦ like_sup.2 ((hU w).gen_union hw.1 hw.2)
  obtain ⟨w, hw, hwc⟩ := h
  rw [exhII_pair (fun w hw ↦ (hD w).gen_or (like_sup.1 hw)) h₁ h₂
    ⟨w, ⟨⟨hsub hw, hw.1⟩, hw.2⟩, hwc⟩, Set.inter_assoc, Set.inter_eq_right.2 hsub]

end Normality

section Frequency

variable [MeasurableSpace (E × T)] [DiscreteMeasurableSpace (E × T)]
  (μ : W → Measure (E × T)) [∀ w, IsFiniteMeasure (μ w)] (θ : ℝ≥0∞)

set_option quotPrecheck false in
local notation "𝓛" => fun Q : Quantifier E ↦ {w | like (freq (μ w) (θ < ·)) (F w) C d (P w) Q}

variable {F C d P μ θ}

-- (110): under a threshold on prevalence, for complements with disjoint predicative contents
theorem exhII_like_sup_freq (hd : Disjoint (BE Q₁) (BE Q₂)) (h₁ : ¬ 𝓛 (Q₁ ⊔ Q₂) ⊆ 𝓛 Q₁)
    (h₂ : ¬ 𝓛 (Q₁ ⊔ Q₂) ⊆ 𝓛 Q₂) (h : (𝓛 Q₁ ∩ 𝓛 Q₂).Nonempty) :
    exhᴵᴱ⁺ᴵᴵ {𝓛 (Q₁ ⊔ Q₂), 𝓛 Q₁, 𝓛 Q₂} (𝓛 (Q₁ ⊔ Q₂)) = 𝓛 Q₁ ∩ 𝓛 Q₂ :=
  have hd' : Disjoint (BE Q₁ ×ˢ C) (BE Q₂ ×ˢ C) := Set.disjoint_prod.2 (.inl hd)
  exhII_eq_inter_of_inter_subset
    (fun _ hw ↦ freq_lt_or_of_union hd' (like_sup.1 hw))
    (fun _ hw ↦ like_sup.2 (freq_lt_union hd' hw.1 hw.2)) h₁ h₂ h

end Frequency

end Disjunction

/-! ### The planets of (36) -/

/-- The substances whose presence makes up the three respects of (36). -/
inductive Substance
  | nitrogen | oxygen | argon | xenon | methane
  | silicateRock | carbonateRock | water
  | iron | nickel | silicateMineral | phosphate
  deriving DecidableEq, Fintype

namespace Substance

/-- Atmosphere composition. -/
def atmosphere : Finset Substance := {nitrogen, oxygen, argon, xenon, methane}

/-- Surface composition. -/
def surface : Finset Substance := {silicateRock, carbonateRock, water}

/-- Subsurface composition. -/
def subsurface : Finset Substance := {iron, nickel, silicateMineral, phosphate}

/-- The respects of (36). -/
def respects : Finset (Finset Substance) := {atmosphere, surface, subsurface}

/-- Earth. -/
def earth : Finset Substance :=
  {nitrogen, oxygen, argon, silicateRock, carbonateRock, water, iron, nickel, silicateMineral}

/-- P1 overlaps partially with Earth in every respect. -/
def p1 : Finset Substance := {oxygen, water, nickel}

/-- P2 overlaps fully with Earth in surface composition and not at all elsewhere. -/
def p2 : Finset Substance := {xenon, methane, silicateRock, carbonateRock, water, phosphate}

-- (16), (17): alike to the same degree overall, but only P2 to a higher degree in some respect
theorem sim_respects :
    sim (p1 ∩ respects.biUnion id) (earth ∩ respects.biUnion id) = 1 / 3 ∧
      sim (p2 ∩ respects.biUnion id) (earth ∩ respects.biUnion id) = 1 / 3 ∧
      (∀ A ∈ respects, sim (p1 ∩ A) (earth ∩ A) = 1 / 3) ∧
      sim (p2 ∩ surface) (earth ∩ surface) = 1 := by
  simp only [respects, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, sim_eq_one_iff.2 (by decide)⟩
  · exact (sim_eq_div (n := 3) (m := 9) (by decide) (by decide) (by decide)).trans (by norm_num)
  · exact (sim_eq_div (n := 3) (m := 9) (by decide) (by decide) (by decide)).trans (by norm_num)
  all_goals
    exact (sim_eq_div (n := 1) (m := 3) (by decide) (by decide) (by decide)).trans (by norm_num)

-- (42)–(44), over one respect
theorem posLike_respects :
    posLike (p2 ∩ surface) (earth ∩ surface) = .true ∧
      posLike (p1 ∩ atmosphere) (earth ∩ atmosphere) = .undefined ∧
      posLike (p2 ∩ atmosphere) (earth ∩ atmosphere) = .false :=
  ⟨posLike_eq_true_iff.2 (sim_eq_one_iff.2 (by decide)),
    by rw [posLike_eq_supervaluation]; decide,
    posLike_eq_false_iff.2 (sim_eq_zero_iff.2 ⟨by decide, by decide⟩)⟩

end Substance

end Guerrini2026b
