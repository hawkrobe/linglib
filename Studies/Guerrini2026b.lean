module

public import Linglib.Semantics.Genericity.Normality
public import Linglib.Semantics.Quantifier.Predicative
public import Linglib.Semantics.Homogeneity.Usable
public import Linglib.Semantics.Exhaustification.Cover
public import Linglib.Semantics.Degree.Boundedness
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic.NormNum.Inv

/-!
# Guerrini (2026): Genericity in similarity

[guerrini-2026b] analyses *like* in two layers. The first is a gradable relation between
individuals. Given a set `A` of relevant properties, the degree to which `x` is like `y` is the
number of properties of `A` that both have, divided by the larger of the numbers each has,
`sim P Q A = |P ∩ Q ∩ A| / max |P ∩ A| |Q ∩ A|` for their property sets `P` and `Q`. The degree
lies between `0` and `1`, a closed scale, which licenses both *completely* and *a bit*. It is `1`
when the two have the same properties of `A` and `0` when they share none, and the positive form
is true in the first case, false in the second and undefined in between. This trivalent positive
form is the supervaluation of "both have it" over the relevant properties that either has, so the
homogeneity of *like* is homogeneity in the sense of Križ with properties as the specification
points: *exactly* removes the gap, a non-maximal use is a use at a gap, and an exception to it
cannot be mentioned. A *with respect to* phrase quantifies over respects, each a set of
properties, where a scalar modifier bears on their union. At the two ends of the scale the two
agree, since the degree over a union of respects is `0` or `1` exactly when it is in every
respect, and in between they come apart.

The second layer is the generic operator, which *like* carries in its lexical entry. The
complement is a quantifier `Q`, and `x` is like `Q` to degree `d` when GEN, restricted to the
predicative content of `Q`, holds of the individuals that `x` resembles to degree `d`. For
*a lawyer* this says that `x` resembles the normal lawyers. For a proper name it reduces to the
first layer exactly when the bearer is a normal case of itself. For *every lawyer* it holds
trivially once there are two lawyers, which leaves only the wide-scope reading. A normality that
selects the cases in a fixed set makes *like a lawyer* entail *like a British lawyer*, so the
non-monotonicity of the construction needs a normality that is not monotone, and *like a typical
lawyer* is equivalent to *like a lawyer* when the normality is idempotent. A disjunctive
complement restricts GEN by a union. Under a rational GEN the disjunctive statement entails that
one of the two single statements holds and is entailed by both together, so exhaustifying it
against the two yields their conjunction.

## Implementation notes

* Properties are indexed by a type `ι`, and an individual enters through its finite set of
  properties, so that phrasal *like*, which compares two individuals, and clausal *like*, which
  compares two sets of properties, are one function.
* A degree modifier applies the degree predicate at its degree, so the positive and modified
  forms are written `d ≤ sim P Q A`. Degrees are rational, being ratios of cardinalities.
* The degree is `0` when neither item has a relevant property, where the paper leaves it
  undefined.
* GEN is that of an arbitrary normality. The propositions of the disjunction result are indexed
  by worlds, each with its own normality and its own assignment of properties.
* The alternatives of the disjunctive statement are the two single statements, with or without
  the conjunctive alternative, whose restrictor is the intersection of the two.
* The rigid topic and comment structure that keeps quantificational adverbs from binding the
  complement, GEN over times, the embedding under appearance verbs and the adverbial use over
  events are not formalized.

## References

* [guerrini-2026b]
* [partee-1987]
* [kriz-2016]
* [krifka-etal-1995]
* [kennedy-mcnally-2005]
* [fox-2007]
* [kraus-lehmann-magidor-1990]
-/

@[expose] public section

namespace Guerrini2026b

open Finset Genericity Quantifier Homogeneity Exhaustification

variable {ι E W : Type*} [DecidableEq ι] {P Q A : Finset ι}

/-! ### The degree of similarity -/

/-- (23), (68): the degree to which two items with properties `P` and `Q` are alike in the
relevant properties `A` is the number of properties of `A` they share, divided by the larger of
the numbers each has. -/
def sim (P Q A : Finset ι) : ℚ := #(P ∩ Q ∩ A) / (max #(P ∩ A) #(Q ∩ A) : ℕ)

-- (33)
theorem sim_comm (P Q A : Finset ι) : sim P Q A = sim Q P A := by
  rw [sim, sim, inter_comm P Q, max_comm]

theorem sim_nonneg (P Q A : Finset ι) : 0 ≤ sim P Q A :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sim_le_one (P Q A : Finset ι) : sim P Q A ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 <|
    (card_le_card (inter_subset_inter_right inter_subset_left)).trans (le_max_left _ _))
    (Nat.cast_nonneg _)

-- (8), (9): the scale is closed, so it licenses maximizers and minimizers
theorem licenses_endpointModifier (m : EndpointModifier) :
    (Boundedness.ofOrder (Set.Icc (0 : ℚ) 1)).Licenses m := by
  rw [Boundedness.ofOrder_Icc zero_le_one]; cases m <;> trivial

private theorem sim_eq_div {n m : ℕ} (hn : #(P ∩ Q ∩ A) = n)
    (hm : max #(P ∩ A) #(Q ∩ A) = m) : sim P Q A = n / m := by
  rw [sim, hn, hm]

theorem sim_eq_zero_iff : sim P Q A = 0 ↔ P ∩ Q ∩ A = ∅ := by
  rw [sim, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero, card_eq_zero]
  refine or_iff_left_of_imp fun h ↦ subset_empty.1 ?_
  have h₀ : #(P ∩ A) = 0 := Nat.le_zero.1 (h ▸ le_max_left _ _)
  exact (inter_subset_inter_right inter_subset_left).trans (card_eq_zero.1 h₀).subset

theorem sim_eq_one_iff : sim P Q A = 1 ↔ P ∩ A = Q ∩ A ∧ (P ∩ A).Nonempty := by
  have hP : P ∩ Q ∩ A ⊆ P ∩ A := inter_subset_inter_right inter_subset_left
  have hQ : P ∩ Q ∩ A ⊆ Q ∩ A := inter_subset_inter_right inter_subset_right
  constructor
  · intro h
    have hm : max #(P ∩ A) #(Q ∩ A) ≠ 0 := fun h0 ↦ by simp [sim, h0] at h
    have hn : #(P ∩ Q ∩ A) = max #(P ∩ A) #(Q ∩ A) :=
      Nat.cast_injective (R := ℚ) ((div_eq_one_iff_eq (Nat.cast_ne_zero.2 hm)).1 h)
    have h₁ := eq_of_subset_of_card_le hP ((le_max_left _ _).trans_eq hn.symm)
    have h₂ := eq_of_subset_of_card_le hQ ((le_max_right _ _).trans_eq hn.symm)
    exact ⟨h₁.symm.trans h₂, card_pos.1 (by rw [← h₁, hn]; exact Nat.pos_of_ne_zero hm)⟩
  · rintro ⟨h, hne⟩
    have hPQ : P ∩ Q ∩ A = P ∩ A := by
      ext i
      have := Finset.ext_iff.1 h i
      simp only [mem_inter] at this ⊢
      tauto
    rw [sim, hPQ, ← h, max_self, div_self (Nat.cast_ne_zero.2 hne.card_pos.ne')]

/-! ### Respects -/

section Respects

variable {D : Finset (Finset ι)}

theorem sim_biUnion_eq_zero_iff : sim P Q (D.biUnion id) = 0 ↔ ∀ A ∈ D, sim P Q A = 0 := by
  simp only [sim_eq_zero_iff, eq_empty_iff_forall_notMem, mem_inter, mem_biUnion, id]
  grind

-- (40): *exactly like* over the respects together is *exactly like in every respect*
theorem sim_biUnion_eq_one_iff (hD : D.Nonempty) (h : ∀ A ∈ D, (P ∩ A).Nonempty) :
    sim P Q (D.biUnion id) = 1 ↔ ∀ A ∈ D, sim P Q A = 1 := by
  obtain ⟨A₀, hA₀⟩ := hD
  simp only [sim_eq_one_iff, Finset.ext_iff, mem_inter, mem_biUnion, id]
  refine ⟨fun ⟨hi, _⟩ A hA ↦ ⟨fun i ↦ ?_, h A hA⟩, fun hi ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · have := hi i
    grind
  · have := fun A hA ↦ (hi A hA).1 i
    grind
  · exact (h A₀ hA₀).mono (inter_subset_inter_left (subset_biUnion_of_mem id hA₀))

end Respects

/-! ### Homogeneity over properties -/

/-- (52): the positive form of *like* is true when the two items share every relevant property
either has, false when they share none, and undefined otherwise. -/
def posLike (P Q A : Finset ι) : Trivalent :=
  if sim P Q A = 1 then .true else if sim P Q A = 0 then .false else .undefined

theorem posLike_eq_true_iff : posLike P Q A = .true ↔ sim P Q A = 1 := by
  unfold posLike; split_ifs <;> simp_all

-- (45b)
theorem posLike_eq_false_iff : posLike P Q A = .false ↔ P ∩ Q ∩ A = ∅ := by
  rw [← sim_eq_zero_iff]
  unfold posLike
  split_ifs with h₁ h₀ <;> simp_all

/-- The positive form of *like* is the supervaluation, over the relevant properties that either
item has, of the statement that both have the property. -/
theorem posLike_eq_supervaluation (h : ((P ∪ Q) ∩ A).Nonempty) :
    posLike P Q A = Trivalent.supervaluation ((P ∪ Q) ∩ A) (· ∈ P ∩ Q) := by
  rcases hs : Trivalent.supervaluation ((P ∪ Q) ∩ A) (· ∈ P ∩ Q) with _ | _ | _
  · rw [Trivalent.supervaluation_eq_false_iff] at hs
    refine posLike_eq_false_iff.2 (eq_empty_of_forall_notMem fun i hi ↦ ?_)
    have := hs.2 i
    grind
  · rw [Trivalent.supervaluation_eq_undefined_iff] at hs
    obtain ⟨⟨i, hi, hiPQ⟩, j, hj, hjPQ⟩ := hs
    have h₁ : posLike P Q A ≠ .true := fun ht ↦ by
      have := (sim_eq_one_iff.1 (posLike_eq_true_iff.1 ht)).1
      rw [Finset.ext_iff] at this
      have := this j
      grind
    have h₀ : posLike P Q A ≠ .false := fun hf ↦ by
      have := posLike_eq_false_iff.1 hf
      rw [Finset.ext_iff] at this
      have := this i
      grind
    exact ((Trivalent.trichotomy _).resolve_left h₀).resolve_right h₁
  · rw [Trivalent.supervaluation_eq_true_iff] at hs
    obtain ⟨k, hk⟩ := h
    have hk' := hs k hk
    refine posLike_eq_true_iff.2 (sim_eq_one_iff.2 ⟨Finset.ext fun i ↦ ?_, k, ?_⟩)
    · have := hs i
      grind
    · grind

section Usable

variable (F : W → E → Finset ι) (q : Setoid W) (x y : E) (A : Finset ι) {w : W}

-- (51): *exactly like* has no non-maximal use
theorem sim_eq_one_of_usable_exactly
    (h : usable q (fun v ↦ .ofProp (posLike (F v x) (F v y) A = .true)) w) :
    sim (F w x) (F w y) A = 1 :=
  posLike_eq_true_iff.1 <| Trivalent.ofProp_eq_true_iff.1 <|
    metaAssert_prevents_nonmax q (fun v ↦ posLike (F v x) (F v y) A) w h

-- (50): where *like* is used non-maximally, *a bit unlike* cannot address the issue
theorem not_addressesIssue_lt_one (h : usable q (fun v ↦ posLike (F v x) (F v y) A) w)
    (hw : sim (F w x) (F w y) A < 1) :
    ¬ addressesIssue q fun v ↦ .ofProp (sim (F v x) (F v y) A < 1) :=
  exception_unaddressable q _ _ w h (Trivalent.ofProp_eq_true_iff.2 hw) fun _ hv ↦
    Trivalent.ofProp_eq_false_iff.2 (posLike_eq_true_iff.1 hv).not_lt

end Usable

/-! ### Lexical genericity -/

section Like

variable (N : Normality E) (F : E → Finset ι) {Q₁ Q₂ : Quantifier E} {L L' : Set E}
  (A : Finset ι) (d : ℚ) (x : E)

/-- (101): `x` is like the quantifier `Q` to degree `d` when GEN, restricted to the predicative
content of `Q`, holds of the individuals that `x` resembles to degree `d`. -/
def like (Q : Quantifier E) : Prop := N.gen (BE Q) {y | d ≤ sim (F x) (F y) A}

variable {N F A d x}

-- (104): the general reading
theorem like_some : like N F A d x (Det.some L) ↔ ∀ y ∈ N.normal L, d ≤ sim (F x) (F y) A := by
  rw [like, BE_some]; rfl

/-- *Like John* is the similarity of the first layer exactly when John is a normal case of
himself. -/
theorem like_individual {j : E} (h : (N.normal {j}).Nonempty) :
    like N F A d x (individual j) ↔ d ≤ sim (F x) (F j) A := by
  rw [like, BE_individual, N.gen_singleton_iff h]; rfl

-- (106): the specific reading
theorem some_like_individual (h : ∀ z, (N.normal {z}).Nonempty) :
    Det.some L {z | like N F A d x (individual z)} ↔ ∃ z ∈ L, d ≤ sim (F x) (F z) A :=
  exists_congr fun z ↦ and_congr_right fun _ ↦ like_individual (h z)

-- (83): *like a typical lawyer*
theorem like_some_normal (h : N.comp N = N) :
    like N F A d x (Det.some (N.normal L)) ↔ like N F A d x (Det.some L) := by
  rw [like, like, BE_some, BE_some, Normality.gen_normal, h]

/-- Under a monotone normality, as when GEN quantifies over the cases in a fixed set, *like a
lawyer* entails *like a British lawyer*. -/
theorem like_some_anti (hN : Monotone N.normal) (h : L' ⊆ L)
    (hL : like N F A d x (Det.some L)) : like N F A d x (Det.some L') :=
  like_some.2 fun y hy ↦ like_some.1 hL y (hN h hy)

-- (72), (73): with the normal lawyers the non-British ones, neither statement entails the other
theorem exists_like_some_not_like_some :
    ∃ (N : Normality Bool) (F : Bool → Finset Bool) (x x' : Bool),
      (like N F univ 1 x (Det.some .univ) ∧ ¬ like N F univ 1 x (Det.some {true})) ∧
        ¬ like N F univ 1 x' (Det.some .univ) ∧ like N F univ 1 x' (Det.some {true}) := by
  refine ⟨⟨fun R ↦ {y | y ∈ R ∧ (false ∈ R → y = false)}, fun _ _ h ↦ h.1⟩, fun b ↦ {b},
    false, true, ?_⟩
  simp only [like_some]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro y ⟨-, hy⟩
    rw [hy (Set.mem_univ _)]
    decide +kernel
  · exact fun h ↦ absurd (h true ⟨rfl, fun h ↦ (Bool.false_ne_true h).elim⟩) (by decide +kernel)
  · exact fun h ↦ absurd (h false ⟨Set.mem_univ _, fun _ ↦ rfl⟩) (by decide +kernel)
  · rintro y ⟨rfl, -⟩
    decide +kernel

/-- (115a): with two lawyers nobody is every lawyer, so being like *every lawyer* holds
trivially in the scope of GEN. -/
theorem like_every (hL : L.Nontrivial) : like N F A d x (Det.every L) := by
  have : BE (Det.every L) = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
    hL.not_subset_singleton hz
  rw [like, this]
  exact (N.normal_subset ∅).trans (Set.empty_subset _)

-- (109): a disjunctive complement restricts GEN by a union
theorem like_sup :
    like N F A d x (Q₁ ⊔ Q₂) ↔ N.gen (BE Q₁ ∪ BE Q₂) {y | d ≤ sim (F x) (F y) A} := by
  rw [like, map_sup]

end Like

/-! ### Disjunction -/

section Disjunction

variable (N : W → Normality E) (F : W → E → Finset ι) (A : Finset ι) (d : ℚ) (x : E)
  {Q₁ Q₂ : Quantifier E}

/-- The proposition that `x` is like `Q` to degree `d`. -/
def likeProp (Q : Quantifier E) : Set W := {w | like (N w) (F w) A d x Q}

local notation "𝓛" => likeProp N F A d x

variable {N F A d x} (hN : ∀ w, Nonmonotonic.IsRational (N w).gen)
include hN

theorem likeProp_sup_subset_union : 𝓛 (Q₁ ⊔ Q₂) ⊆ 𝓛 Q₁ ∪ 𝓛 Q₂ :=
  fun w hw ↦ (hN w).disjunctiveRationality (like_sup.1 hw)

theorem likeProp_inter_subset_sup : 𝓛 Q₁ ∩ 𝓛 Q₂ ⊆ 𝓛 (Q₁ ⊔ Q₂) :=
  fun w hw ↦ like_sup.2 ((hN w).or hw.1 hw.2)

/-- (110): under a rational GEN, a disjunctive *like* statement that entails neither of the two
single statements strengthens, exhaustified against them, to their conjunction. -/
theorem exhII_likeProp_sup (h₁ : ¬ 𝓛 (Q₁ ⊔ Q₂) ⊆ 𝓛 Q₁) (h₂ : ¬ 𝓛 (Q₁ ⊔ Q₂) ⊆ 𝓛 Q₂)
    (h : (𝓛 Q₁ ∩ 𝓛 Q₂).Nonempty) :
    exhᴵᴱ⁺ᴵᴵ {𝓛 (Q₁ ⊔ Q₂), 𝓛 Q₁, 𝓛 Q₂} (𝓛 (Q₁ ⊔ Q₂)) = 𝓛 Q₁ ∩ 𝓛 Q₂ := by
  have hsub : 𝓛 Q₁ ∩ 𝓛 Q₂ ⊆ 𝓛 (Q₁ ⊔ Q₂) := likeProp_inter_subset_sup hN
  rw [exhII_eq_inter_of_subset_union (likeProp_sup_subset_union hN) (Set.sdiff_nonempty.2 h₁)
    (Set.sdiff_nonempty.2 h₂) (by rwa [Set.inter_assoc, Set.inter_eq_right.2 hsub]),
    Set.inter_assoc, Set.inter_eq_right.2 hsub]

-- fn. 29: the conjunctive alternative restricts GEN by an intersection and is denied
theorem exhII_likeProp_sup_inf (h₁ : ∃ w ∈ 𝓛 (Q₁ ⊔ Q₂) ∩ 𝓛 Q₁, w ∉ 𝓛 Q₂ ∪ 𝓛 (Q₁ ⊓ Q₂))
    (h₂ : ∃ w ∈ 𝓛 (Q₁ ⊔ Q₂) ∩ 𝓛 Q₂, w ∉ 𝓛 Q₁ ∪ 𝓛 (Q₁ ⊓ Q₂))
    (h : ∃ w ∈ 𝓛 Q₁ ∩ 𝓛 Q₂, w ∉ 𝓛 (Q₁ ⊓ Q₂)) :
    exhᴵᴱ⁺ᴵᴵ {𝓛 (Q₁ ⊔ Q₂), 𝓛 Q₁, 𝓛 Q₂, 𝓛 (Q₁ ⊓ Q₂)} (𝓛 (Q₁ ⊔ Q₂)) =
      (𝓛 Q₁ ∩ 𝓛 Q₂) \ 𝓛 (Q₁ ⊓ Q₂) := by
  have hsub : 𝓛 Q₁ ∩ 𝓛 Q₂ ⊆ 𝓛 (Q₁ ⊔ Q₂) := likeProp_inter_subset_sup hN
  obtain ⟨w, hw, hwc⟩ := h
  rw [exhII_pair (likeProp_sup_subset_union hN) h₁ h₂ ⟨w, ⟨⟨hsub hw, hw.1⟩, hw.2⟩, hwc⟩,
    Set.inter_assoc, Set.inter_eq_right.2 hsub]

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
    sim p1 earth (respects.biUnion id) = 1 / 3 ∧ sim p2 earth (respects.biUnion id) = 1 / 3 ∧
      (∀ A ∈ respects, sim p1 earth A = 1 / 3) ∧ sim p2 earth surface = 1 := by
  simp only [respects, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, sim_eq_one_iff.2 (by decide)⟩
  · exact (sim_eq_div (n := 3) (m := 9) (by decide) (by decide)).trans (by norm_num)
  · exact (sim_eq_div (n := 3) (m := 9) (by decide) (by decide)).trans (by norm_num)
  all_goals exact (sim_eq_div (n := 1) (m := 3) (by decide) (by decide)).trans (by norm_num)

-- (42)–(44), over one respect
theorem posLike_respects :
    posLike p2 earth surface = .true ∧ posLike p1 earth atmosphere = .undefined ∧
      posLike p2 earth atmosphere = .false := by
  decide +kernel

end Substance

end Guerrini2026b
