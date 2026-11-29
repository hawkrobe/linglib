module

public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases
public import Linglib.Semantics.Alternatives.WithAlternatives
public import Linglib.Semantics.Exhaustification.Basic
public import Linglib.Semantics.Alternatives.WithStrong
public import Studies.KadmonLandman1993
public import Linglib.Data.Examples.Chierchia2004

/-!
# Chierchia (2004): Scalar implicatures, polarity phenomena, and the syntax/pragmatics interface

This file models scalar implicatures computed in parallel with plain meanings. A node's meaning
(`WithStrong`) is a meaning of alternative semantics, a plain value with its scalar alternatives,
together with a strong value. An application's alternatives are the function's alternatives
applied to the argument when the function is a scalar term, and otherwise the function applied to
the argument's alternatives, which is Hamblin application
[whenever one daughter is not scalar](##WithStrong.appAlternatives_eq_seq). At a scope site
Krifka's rule conjoins the strong value with the exclusion of the alternatives that asymmetrically
entail the plain value, which on a scale is
[exhaustification](##WithStrong.lexical_strengthen_strong_eq_exh). Strong Application
passes strong values through a function that is not downward entailing and recalibrates through
one that is: the argument's implicatures are removed and the images of its alternatives compete
again, so that [doubting a conjunction implicates the disjunction](##WithStrong.doubt_conj_strong).

Computed this way, *Mary is either working at her paper or seeing some of her students* denies
*all* inside its second disjunct, where
[a computation at the root alone denies the first](##working_or_seeingSome). The Strength
Condition bars a strong value strictly weaker than the plain one:
[passing an implicature through a strictly antitone function violates
it](##WithStrong.not_strengthCondition_applyRegular), while a non-monotone quantifier
keeps a strong value [independent of the plain one](##exactlyTwoSmokeOrDrink_independent). Since a
context [may truncate a scale](##isScaleSelection_truncated), *I don't have many matches left*
implicates that I have some [on the scale *some, many, all*](##notMany_strong) but
[not on *many, all*](##notMany_truncated_strong).

*Any* is an indefinite whose domain is [universally closed](##universalClosure) over expansions
of a contextual domain. The closure is defined when it entails the competitor with the plain
indefinite, as it does [in every downward-entailing context](##universalClosure_subset_of_antitone)
but not [in a positive one under a proper widening](##not_universalClosure_id_subset); over a single
expansion this is [Kadmon and Landman's condition](##universalClosure_singleton_subset_iff) that
widening strengthen. The revised condition compares the closure with the competitor's strong value
instead. Under *doubt*, a conjunction gives that competitor an indirect implicature, so
[*any* meets the first condition and fails the second](##doubtAnd_any), while under *doubt … or*
[it meets both](##doubtOr_any), [as the paper's judgments of the two sentences
require](##rows_any).

## Implementation notes

* Numbered items follow the circulated manuscript (Bicocca, May 2001, revised May 2002); the
  published chapter may renumber.
* The paper's scalar assertion picks the weakest alternative that asymmetrically entails the
  plain value, and the contradiction when there is none; it is undefined only when those
  alternatives have no weakest member. `WithStrong.strengthen` negates every such alternative, a
  total operation that
  [agrees with negating that member](##WithStrong.strengthen_strong_eq_of_isGreatest)
  wherever it exists.
* The appendix assigns a node the set of its admissible strong values, Krifka's rule being
  optional; `WithStrong.strong` is the strongest of them, the value the paper's computations follow.
* The Strength Condition is stated in the text, not in the appendix's Strong Application. Nodes
  built from monotone and downward-entailing functions have strong values that
  [entail](##WithStrong.applyRegular_strong_subset) their plain values
  ([recalibration](##WithStrong.recalibrate_strong_subset) included), which the
  condition does not require.
* A function is a scalar term when its alternatives are more than its own value
  (`WithAlternatives.Given`). Downward entailing is `Antitone`, so a constant function counts as
  downward entailing.
* *Doubt* is complementation, the paper's *not believe* with belief taken as the identity.
* The computation at the root alone is that of the global view the paper argues against: the
  alternatives of *some* projected to the root through a disjunction whose own scale is ignored.
* An open sentence with a trace is a set of pairs of a value for the trace and a world. The
  quantifier *exactly two* and the indefinite *some coffee* are not given their own scales.
* The closure ranges over the expanded domains rather than over the expansion functions. The
  examples take the single widening to every coffee.

## TODO

* The double-negation contrast between strong values, because-clauses as covert conjunctions,
  the positive implicature of *few*, intervention by numerals through scale truncation, and the
  appendix's *nobody that smokes and drinks* example.

## References

* [chierchia-2004]
* [krifka-1995a]
* [kadmon-landman-1993]
* [rooth-1992]
-/

@[expose] public section

namespace Chierchia2004

open Set
open Exhaustification (excludes exh mem_excludes mem_exh)
open KadmonLandman1993 (Strengthening de_satisfies_strengthening)
open WithStrong

universe u

variable {α β : Type*} {W W' : Type*}

/-! ### Scale selection -/

/-- An admissible choice of scale in context for an uttered scalar term. -/
structure IsScaleSelection (lexicalScale chosen : Set (Set W)) (utt : Set W) : Prop where
  /-- (99a): the chosen scale is a subset of the lexical scale. -/
  chosen_subset : chosen ⊆ lexicalScale
  /-- (99b): the chosen scale has at least two members. -/
  nontrivial : chosen.Nontrivial
  /-- The uttered term belongs to its chosen scale (presupposed by (99)). -/
  utt_mem : utt ∈ chosen
  /-- (99c): the uttered term is not the strongest chosen member whenever the lexical scale offers
  a stronger one, the "if possible" proviso. -/
  not_strongest : (∃ a ∈ lexicalScale, a ⊂ utt) → ∃ a ∈ chosen, a ⊂ utt

-- (99c)
theorem IsScaleSelection.strengthen_ssubset {lex chosen : Set (Set W)} {utt : Set W}
    (h : IsScaleSelection lex chosen utt) (hstr : ∃ a ∈ lex, a ⊂ utt)
    (hne : ∀ a ∈ chosen, a ⊂ utt → a.Nonempty) :
    (WithStrong.lexical utt chosen).strengthen.strong ⊂ utt :=
  let ⟨a, ha, hau⟩ := h.not_strongest hstr
  strengthen_strong_ssubset subset_rfl ⟨a, ha, hau, hne a ha hau⟩

/-! ### The direct implicature of *some* -/

/-- Worlds for *John saw some students*: he saw none, some but not all, or all of them. -/
def sawSome : Set (Fin 3) := {w | w ≠ 0}

/-- *John saw every student*. -/
def sawEvery : Set (Fin 3) := {w | w = 2}

theorem sawEvery_ssubset : sawEvery ⊂ sawSome :=
  (ssubset_iff_of_subset fun w hw ↦ by simp_all [sawEvery, sawSome]).2
    ⟨1, by simp [sawSome], by simp [sawEvery]⟩

-- (74)–(76)
theorem some_not_all_implicature :
    (WithStrong.lexical sawSome {sawSome, sawEvery}).strengthen.strong = sawSome \ sawEvery :=
  strengthen_strong_lexical_pair sawEvery_ssubset

-- (78)–(79)
theorem doubt_some_not_strengthCondition :
    ¬(doubt.applyRegular
      (WithStrong.lexical sawSome {sawSome, sawEvery}).strengthen).StrengthCondition :=
  not_strengthCondition_applyRegular (compl_strictAnti _) rfl <|
    strengthen_strong_ssubset subset_rfl ⟨sawEvery, Or.inr rfl, sawEvery_ssubset, 2, rfl⟩

/-! ### Local and global computation -/

/-- Worlds for *Mary is either working at her paper or seeing some of her students*: whether she
is working, and whether she is seeing none, some but not all, or all of her students. -/
def working : Set (Bool × Fin 3) := {w | w.1}

/-- *Mary is seeing some of her students*. -/
def seeingSome : Set (Bool × Fin 3) := {w | w.2 ≠ 0}

/-- *Mary is seeing all of her students*. -/
def seeingAll : Set (Bool × Fin 3) := {w | w.2 = 2}

/-- The node *Mary is seeing some of her students*, with the scale of *some*. -/
def seeing : WithStrong (Set (Bool × Fin 3)) :=
  .lexical seeingSome {seeingSome, seeingAll}

theorem seeingAll_ssubset : seeingAll ⊂ seeingSome :=
  (ssubset_iff_of_subset fun w hw ↦ by simp_all [seeingAll, seeingSome]).2
    ⟨(true, 1), by simp [seeingSome], by simp [seeingAll]⟩

theorem working_nonempty : working.Nonempty := ⟨(true, 0), rfl⟩

theorem working_ne_univ : working ≠ univ := fun h ↦ by
  simpa [working] using eq_univ_iff_forall.1 h (false, 0)

/-- Computed locally, with Krifka's rule at both scope sites, *Mary is either working at her paper
or seeing some of her students* says that she is either working or seeing some but not all of
them, and not both; computed at the root alone, it says that she is not working ((21)–(22)). -/
theorem working_or_seeingSome :
    ((disj working).strongApply seeing.strengthen).strengthen.strong =
        (working ∪ (seeingSome \ seeingAll)) \ (working ∩ seeingSome) ∧
      ((WithStrong.lexical (working ∪ ·) {(working ∪ ·)}).strongApply seeing).strengthen.strong ⊆
        workingᶜ := by
  constructor
  · rw [disj_strongApply working_nonempty working_ne_univ, strengthen_strong_eq_sdiff]
    · exact congrArg (fun s ↦ (working ∪ s) \ (working ∩ seeingSome))
        (strengthen_strong_lexical_pair seeingAll_ssubset)
    · rw [pair_comm]
      refine pair_inter_Iio ?_
      exact (ssubset_iff_of_subset (inter_subset_left.trans subset_union_left)).2
        ⟨(false, 1), Or.inr (by decide : (1 : Fin 3) ≠ 0), fun h ↦ Bool.false_ne_true h.1⟩
  · rw [strongApply_of_not_antitone (not_antitone_union working_ne_univ),
      strengthen_strong_eq_sdiff (ψ := working ∪ seeingAll)]
    · exact fun _ hv hw ↦ hv.2 (Or.inl hw)
    · have : ((WithStrong.lexical (working ∪ ·) {(working ∪ ·)}).applyRegular seeing).alternatives =
          {working ∪ seeingSome, working ∪ seeingAll} := by
        rw [applyRegular, appAlternatives_of_given
          (F := (WithStrong.lexical (working ∪ ·) {(working ∪ ·)}).toWithAlternatives) rfl]
        exact image_pair _ _ _
      rw [this]
      refine pair_inter_Iio ?_
      exact (ssubset_iff_of_subset (union_subset_union_right _ seeingAll_ssubset.1)).2
        ⟨(false, 1), Or.inr (by simp [seeingSome]), by simp [working, seeingAll]⟩

/-! ### A non-monotone quantifier -/

/-- *`x` smokes*, over pairs of a value for `x` among three students and a world recording
whether each student smokes and whether they drink. -/
def smokes : Set (Fin 3 × (Fin 3 → Bool × Bool)) := {p | (p.2 p.1).1}

/-- *`x` drinks*. -/
def drinks : Set (Fin 3 × (Fin 3 → Bool × Bool)) := {p | (p.2 p.1).2}

/-- *Exactly two students* binding `x`. -/
def exactlyTwo (S : Set (Fin 3 × (Fin 3 → Bool × Bool))) : Set (Fin 3 → Bool × Bool) :=
  {w | {x | (x, w) ∈ S}.ncard = 2}

theorem mem_exactlyTwo {S : Set (Fin 3 × (Fin 3 → Bool × Bool))} {w : Fin 3 → Bool × Bool} :
    w ∈ exactlyTwo S ↔ {x | (x, w) ∈ S}.ncard = 2 :=
  Iff.rfl

theorem not_antitone_exactlyTwo : ¬Antitone exactlyTwo := fun h ↦ by
  have h₂ : {x : Fin 3 | x ≠ 2}.ncard = 2 := by
    rw [show {x : Fin 3 | x ≠ 2} = {0, 1} by ext x; fin_cases x <;> simp]
    exact ncard_pair (by decide)
  have := h (empty_subset {p : Fin 3 × (Fin 3 → Bool × Bool) | p.1 ≠ 2})
    (show (fun _ ↦ (false, false)) ∈ exactlyTwo {p | p.1 ≠ 2} from h₂)
  simp [mem_exactlyTwo] at this

/-- *`x` smokes or drinks*, the disjunction applied to the open sentences. -/
noncomputable def smokesOrDrinks : WithStrong (Set (Fin 3 × (Fin 3 → Bool × Bool))) :=
  (disj smokes).strongApply (.lexical drinks {drinks})

/-- *Exactly two students smoke or drink*, with Krifka's rule applied to the open sentence. -/
noncomputable def exactlyTwoSmokeOrDrink : WithStrong (Set (Fin 3 → Bool × Bool)) :=
  (WithStrong.lexical exactlyTwo {exactlyTwo}).strongApply smokesOrDrinks.strengthen

/-- The strong value of *exactly two students smoke or drink*, that exactly two do one but not
both, and its plain value entail neither the other (95). -/
theorem exactlyTwoSmokeOrDrink_independent :
    ¬exactlyTwoSmokeOrDrink.strong ⊆ exactlyTwoSmokeOrDrink.ordinary ∧
      ¬exactlyTwoSmokeOrDrink.ordinary ⊆ exactlyTwoSmokeOrDrink.strong := by
  have hne : smokes.Nonempty := ⟨(0, fun _ ↦ (true, false)), rfl⟩
  have hne' : smokes ≠ univ := fun h ↦ by
    simpa [smokes] using eq_univ_iff_forall.1 h (0, fun _ ↦ (false, false))
  have hlt : smokes ∩ drinks ⊂ smokes ∪ drinks :=
    (ssubset_iff_of_subset (s := smokes ∩ drinks) fun _ hp ↦ Or.inl hp.1).2
      ⟨(0, fun _ ↦ (true, false)), Or.inl rfl, fun h ↦ Bool.false_ne_true h.2⟩
  have hsd : smokesOrDrinks.strengthen.strong = (smokes ∪ drinks) \ (smokes ∩ drinks) := by
    rw [smokesOrDrinks, disj_strongApply hne hne', strengthen_strong_eq_sdiff]
    · rfl
    · rw [pair_comm]
      exact pair_inter_Iio hlt
  have hs : exactlyTwoSmokeOrDrink.strong = exactlyTwo ((smokes ∪ drinks) \ (smokes ∩ drinks)) := by
    rw [exactlyTwoSmokeOrDrink, strongApply_of_not_antitone not_antitone_exactlyTwo, applyRegular,
      ← hsd]
    rfl
  have hp : exactlyTwoSmokeOrDrink.ordinary = exactlyTwo (smokes ∪ drinks) := by
    rw [exactlyTwoSmokeOrDrink, strongApply_ordinary, smokesOrDrinks]
    exact congrArg exactlyTwo (strongApply_ordinary)
  -- two students only smoke and the third smokes and drinks
  have h₁ : {x | (x, fun i : Fin 3 ↦ (true, i == 2)) ∈ (smokes ∪ drinks) \ (smokes ∩ drinks)} =
      ({0, 1} : Set (Fin 3)) := by
    ext x; fin_cases x <;> simp [smokes, drinks]
  have h₁' : {x | (x, fun i : Fin 3 ↦ (true, i == 2)) ∈ smokes ∪ drinks} = univ := by
    ext x; simp [smokes]
  -- two students smoke and drink and the third does neither
  have h₂ : {x | (x, fun i : Fin 3 ↦ (i != 2, i != 2)) ∈ smokes ∪ drinks} =
      ({0, 1} : Set (Fin 3)) := by
    ext x; fin_cases x <;> simp [smokes, drinks]
  have h₂' : {x | (x, fun i : Fin 3 ↦ (i != 2, i != 2)) ∈ (smokes ∪ drinks) \ (smokes ∩ drinks)} =
      ∅ := by
    ext x; simp [smokes, drinks]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h (by rw [hs, mem_exactlyTwo, h₁]; exact ncard_pair (by decide))
    rw [hp, mem_exactlyTwo, h₁', ncard_univ] at this
    simp at this
  · have := h (by rw [hp, mem_exactlyTwo, h₂]; exact ncard_pair (by decide))
    rw [hs, mem_exactlyTwo, h₂'] at this
    simp at this

-- (95)
theorem exactlyTwoSmokeOrDrink_strengthCondition : exactlyTwoSmokeOrDrink.StrengthCondition :=
  fun h ↦ exactlyTwoSmokeOrDrink_independent.2 h.1

/-! ### Scale truncation -/

/-- Worlds for *I have many matches left*: none, a few, many, or all of the box. -/
def haveSome : Set (Fin 4) := {n | 1 ≤ n}

/-- *I have many matches left*. -/
def haveMany : Set (Fin 4) := {n | 2 ≤ n}

/-- *I have all the matches left*. -/
def haveAll : Set (Fin 4) := {n | n = 3}

theorem haveMany_ssubset_haveSome : haveMany ⊂ haveSome :=
  (ssubset_iff_of_subset (s := haveMany) (t := haveSome)
    fun _ (hn : (2 : Fin 4) ≤ _) ↦ (by decide : (1 : Fin 4) ≤ 2).trans hn).2
    ⟨1, show (1 : Fin 4) ≤ 1 from le_rfl, show ¬(2 : Fin 4) ≤ 1 by decide⟩

theorem haveAll_ssubset_haveMany : haveAll ⊂ haveMany :=
  (ssubset_iff_of_subset fun n hn ↦ by simp_all [haveAll, haveMany]).2
    ⟨2, by simp [haveMany], by simp [haveAll]⟩

-- (99), (100)
theorem isScaleSelection_truncated :
    IsScaleSelection {haveSome, haveMany, haveAll} {haveMany, haveAll} haveMany where
  chosen_subset := subset_insert _ _
  nontrivial := nontrivial_pair haveAll_ssubset_haveMany.ne'
  utt_mem := Or.inl rfl
  not_strongest _ := ⟨haveAll, Or.inr rfl, haveAll_ssubset_haveMany⟩

-- (98)
theorem not_isScaleSelection_some_many :
    ¬IsScaleSelection {haveSome, haveMany, haveAll} {haveSome, haveMany} haveMany := fun h ↦ by
  obtain ⟨a, ha, hlt⟩ := h.not_strongest ⟨haveAll, Or.inr (Or.inr rfl), haveAll_ssubset_haveMany⟩
  rcases ha with rfl | rfl
  exacts [haveMany_ssubset_haveSome.2 hlt.1, hlt.2 hlt.1]

-- (100)
theorem notMany_strong :
    (doubt.strongApply (.lexical haveMany {haveSome, haveMany, haveAll})).strong =
      haveManyᶜ ∩ haveSome := by
  ext n
  rw [mem_doubt_strongApply_strong]
  simp only [lexical, forall_mem_insert, mem_singleton_iff, forall_eq]
  exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂ haveMany_ssubset_haveSome⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ ↦ h₂,
    fun h ↦ (h.2 h.1).elim, fun h ↦ (haveAll_ssubset_haveMany.2 h.1).elim⟩⟩

-- (100)
theorem notMany_truncated_strong :
    (doubt.strongApply (.lexical haveMany {haveMany, haveAll})).strong = haveManyᶜ := by
  ext n
  rw [mem_doubt_strongApply_strong]
  simp only [lexical, forall_mem_insert, mem_singleton_iff, forall_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ (h'.2 h'.1).elim,
    fun h' ↦ (haveAll_ssubset_haveMany.2 h'.1).elim⟩⟩

/-! ### *Any* -/

section Closure

variable {E : Type*} {C : Set W → Set W} {Δ : Set (Set E)} {D D' : Set E} {P : E → Set W}

/-- The universal closure of a sentence `C (∃ x ∈ D', P x)` with *any* over the expansions
`D' ∈ Δ` of its domain. -/
def universalClosure (C : Set W → Set W) (Δ : Set (Set E)) (P : E → Set W) : Set W :=
  ⋂ D' ∈ Δ, C (⋃ x ∈ D', P x)

@[simp]
theorem universalClosure_singleton : universalClosure C {D'} P = C (⋃ x ∈ D', P x) :=
  biInter_singleton _ _

theorem universalClosure_subset (h : D' ∈ Δ) :
    universalClosure C Δ P ⊆ C (⋃ x ∈ D', P x) :=
  biInter_subset_of_mem h

theorem universalClosure_singleton_subset_iff :
    universalClosure C {D'} P ⊆ C (⋃ x ∈ D, P x) ↔ Strengthening C D D' P := by
  rw [universalClosure_singleton, Strengthening]

-- (115), (116)
theorem universalClosure_subset_of_antitone (hC : Antitone C) (hΔ : ∀ D' ∈ Δ, D ⊆ D')
    (hne : Δ.Nonempty) : universalClosure C Δ P ⊆ C (⋃ x ∈ D, P x) :=
  let ⟨_, hD'⟩ := hne
  (universalClosure_subset hD').trans (de_satisfies_strengthening hC _ _ P (hΔ _ hD'))

end Closure

/-- Worlds for *I doubt that John ate the cake and drank any coffee*: whether John ate the cake
and which of two coffees he drank. -/
def ateCake : Set (Bool × (Bool → Bool)) := {w | w.1}

/-- *John drank coffee `c`*. -/
def drank (c : Bool) : Set (Bool × (Bool → Bool)) := {w | w.2 c}

/-- *John drank some coffee*, over the contextual domain of the first coffee. -/
def someCoffee : Set (Bool × (Bool → Bool)) :=
  ⋃ c ∈ ({false} : Set Bool), drank c

/-- *I doubt that John ate the cake and drank `X`*. -/
def doubtAnd (X : Set (Bool × (Bool → Bool))) : Set (Bool × (Bool → Bool)) :=
  (ateCake ∩ X)ᶜ

/-- *I doubt that John ate the cake or drank `X`*. -/
def doubtOr (X : Set (Bool × (Bool → Bool))) : Set (Bool × (Bool → Bool)) :=
  (ateCake ∪ X)ᶜ

theorem antitone_doubtAnd : Antitone doubtAnd := fun _ _ h ↦
  compl_subset_compl.2 (inter_subset_inter_right _ h)

theorem antitone_doubtOr : Antitone doubtOr := fun _ _ h ↦
  compl_subset_compl.2 (union_subset_union_right _ h)

/-- The competitor *I doubt that John ate the cake and drank some coffee*. -/
noncomputable def doubtAndSome : WithStrong (Set (Bool × (Bool → Bool))) :=
  doubt.strongApply ((conj ateCake).strongApply (.lexical someCoffee {someCoffee}))

/-- The competitor *I doubt that John ate the cake or drank some coffee*. -/
noncomputable def doubtOrSome : WithStrong (Set (Bool × (Bool → Bool))) :=
  doubt.strongApply ((disj ateCake).strongApply (.lexical someCoffee {someCoffee}))

theorem ateCake_nonempty : ateCake.Nonempty := ⟨(true, fun _ ↦ false), rfl⟩

theorem ateCake_ne_univ : ateCake ≠ univ := fun h ↦ by
  simpa [ateCake] using eq_univ_iff_forall.1 h (false, fun _ ↦ false)

-- (129b)
theorem doubtAndSome_strong :
    doubtAndSome.strong = (ateCake ∩ someCoffee)ᶜ ∩ (ateCake ∪ someCoffee) :=
  doubt_conj_strong ateCake_nonempty <|
    (ssubset_iff_of_subset (inter_subset_left.trans subset_union_left)).2
      ⟨(true, fun _ ↦ false), Or.inl rfl, fun h ↦ by simp [someCoffee, drank] at h⟩

-- (130)
theorem doubtOrSome_strong : doubtOrSome.strong = (ateCake ∪ someCoffee)ᶜ :=
  doubt_disj_strong ateCake_nonempty ateCake_ne_univ

-- (114)
theorem not_universalClosure_id_subset : ¬universalClosure id {univ} drank ⊆ someCoffee := by
  intro h
  have := h (a := (false, id)) (by simp [drank])
  simp [someCoffee, drank] at this

/-- Under *doubt … and*, the closure of *any* entails the competitor's plain value but not its
strong value ((116), (127)–(129)). -/
theorem doubtAnd_any :
    universalClosure doubtAnd {univ} drank ⊆ doubtAndSome.ordinary ∧
      ¬universalClosure doubtAnd {univ} drank ⊆ doubtAndSome.strong := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [universalClosure_singleton, doubtAndSome, strongApply_ordinary, strongApply_ordinary]
    exact antitone_doubtAnd (biUnion_subset_biUnion_left (subset_univ _))
  · have hw : ((false, fun _ ↦ false) : Bool × (Bool → Bool)) ∈
        universalClosure doubtAnd {univ} drank := by
      simp [doubtAnd, ateCake]
    have := (doubtAndSome_strong ▸ h hw).2
    simp [ateCake, someCoffee, drank] at this

-- (130)
theorem doubtOr_any : universalClosure doubtOr {univ} drank ⊆ doubtOrSome.strong := by
  rw [universalClosure_singleton, doubtOrSome_strong]
  exact antitone_doubtOr (biUnion_subset_biUnion_left (subset_univ _))

/-- The model of a row of *I doubt that John ate the cake … drank any coffee*, read from its
connective: the context of *any* and the competitor with *some*. -/
noncomputable def doubtAny? (e : Datum) :
    Option ((Set (Bool × (Bool → Bool)) → Set (Bool × (Bool → Bool))) ×
      WithStrong (Set (Bool × (Bool → Bool)))) :=
  match e.feature? "connective" with
  | some "and" => some (doubtAnd, doubtAndSome)
  | some "or" => some (doubtOr, doubtOrSome)
  | _ => none

-- (128a), (130a)
theorem rows_any : ∀ e ∈ Examples.all, ∀ p ∈ doubtAny? e,
    (e.judgment.band = .accepted ↔ universalClosure p.1 {univ} drank ⊆ p.2.strong) := by
  simp only [Examples.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain rfl : (doubtAnd, doubtAndSome) = p := Option.some_injective _ hp
    exact iff_of_false (by decide) doubtAnd_any.2
  · obtain rfl : (doubtOr, doubtOrSome) = p := Option.some_injective _ hp
    exact iff_of_true rfl doubtOr_any

theorem readCount_doubtAny : Datum.ReadCount doubtAny? Examples.all 2 := by
  decide

end Chierchia2004
