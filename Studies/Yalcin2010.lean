module

public import Linglib.Logic.ComparativeProbability.Patterns
public import Linglib.Semantics.Modality.ComparativeLikelihood
public import Linglib.Logic.ComparativeProbability.Content
public import Linglib.Core.Probability.UniformOn
public import Linglib.Semantics.Modality.Necessity
public import Linglib.Data.Examples.Yalcin2010
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.UnitInterval
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases

/-!
# Yalcin (2010): Probability operators

Yalcin compares three semantics for *probably*, *likely* and the comparative *at least as likely
as* on a list of inference patterns: V1–V12, I1–I3 and Conjunctivitis E1. Each semantics measures
a proposition and compares the measures. Kratzer's relative likelihood account lifts the preorder
`v ≤[O] u` that an ordering source `O` induces on worlds, `v` at least as high as `u`, by Lewis's
clause: `A` is at least as likely as `B` when every world of `B` is matched by an at least as high
world of `A`. Hamblin's possibility space account measures a proposition by a possibility measure,
a function `Poss` into `[0, 1]` with `Poss ∅ = 0`, `Poss W = 1` and
`Poss (U ∪ V) = max (Poss U) (Poss V)`. The probability space account measures it by a finitely
additive probability `Pr` that gives a set `E` of accessible worlds probability `1`.

Kratzer's account validates V6–V10 for her necessity, possibility and restricted necessity. It
validates the union property I1, hence I2 and complement transfer V12. Two tied worlds refute
positive form transfer V11 and four worlds in two incomparable pairs refute E1, which holds
whenever the ordering source ranks any two worlds. Every possibility measure with linearly ordered
values validates I1–I3, V12 and E1, and V6 and V7 for the quantifiers over worlds; three worlds
refute V11. The probability space account validates V6–V10, with *must* and *might* quantifying
over `E` and *if* restricting `E` to the antecedent, and a fair coin and fair dice refute I1–I3
and E1. When *probably* compares `Pr A` with a contextual threshold `n`, V1 holds on every space
if `1 / 2 ≤ n` and fails on a fair coin otherwise.

## Implementation notes

* Each account is a likelihood relation on `Set W` with the comparative probability mixins. A
  pattern that follows from the mixins alone is not restated: V1–V5 for all three accounts, and
  V11 and V12 for the probability space account, whose order is a qualitative probability.
* Kratzer's modal base is the whole space and her ordering source is constant, so the world
  argument of her modals is idle.
* A possibility measure is a `SupBotHom (Set W) β`. The paper's are those with `β` the unit
  interval that send `Set.univ` to `1`; only V6 reads the value at `Set.univ`.
* The paper's conditional shifts the space `⟨E, Pr⟩` to `⟨E ∩ A, Pr (· | A)⟩`. The bare
  conditional, with its tacit *must*, reads the first component only.
* Section numbers and example labels follow the author's June 2010 draft in Zotero and are
  unverified against the Philosophy Compass pagination.

## References

* [yalcin-2010]
* [kratzer-1991]
* [lewis-1973b]
* [hamblin-1959]
* [halpern-2003]
-/

@[expose] public section

open scoped PremiseOrdering

namespace Yalcin2010

open ComparativeProbability ComparativePossibility Modality MeasureTheory ProbabilityTheory

/-! ### §3: the relative likelihood approach

The ordering source `O` induces the preorder `v ≤[O] u`, `v` at least as high as `u`; the
comparative is Lewis's lift of it. -/

section Kratzer

variable {W : Type*} (O : Set (Set W))

instance : IsPreorder W (≤[O]).le where
  refl := (≤[O]).le_refl
  trans _ _ _ := (≤[_]).le_trans _ _ _

/-- On Kratzer's account `A` is at least as likely as `B` when every world of `B` is matched by
an at least as high world of `A`. -/
abbrev likelihood : Set W → Set W → Prop := Lewis (≤[O]).le

/-- Epistemic *must* at `w` is Kratzer's necessity over the whole space. -/
def must (A : Set W) (w : W) : Prop :=
  A ∈ Background.necessity ⊥ (fun _ ↦ O) w

/-- Epistemic *might* at `w` is possibility, the dual of `must`. -/
def might (A : Set W) (w : W) : Prop :=
  Background.possibility ⊥ (fun _ ↦ O) w A

/-- The indicative *if A, B*, with its tacit *must*, is necessity over the base
restricted by the antecedent, as in Kratzer's restrictor analysis. -/
def ifThen (A B : Set W) (w : W) : Prop :=
  B ∈ (Background.restrict ⊥ A).necessity (fun _ ↦ O) w

theorem must_iff (A : Set W) (w : W) :
    must O A w ↔ ∀ u, ∃ v, (v ≤[O] u) ∧ ∀ z, (z ≤[O] v) → z ∈ A := by
  simp [must, Background.mem_necessity, Background.accessibleWorlds_bot]

theorem ifThen_iff (A B : Set W) (w : W) :
    ifThen O A B w ↔
      ∀ u ∈ A, ∃ v ∈ A, (v ≤[O] u) ∧ ∀ z ∈ A, (z ≤[O] v) → z ∈ B := by
  simp only [ifThen, Background.mem_necessity, Background.mem_accessibleWorlds_restrict,
    Background.accessibleWorlds_bot, Set.mem_univ, true_and]

theorem kratzer_V6 (w : W) : MustToProbably (likelihood O) (must O · w) := by
  intro A hA
  rw [must_iff] at hA
  refine ⟨fun u _ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, hvu, hv⟩ := hA u
    exact ⟨v, hv v ((≤[O]).le_refl v), hvu⟩
  · obtain ⟨v, -, hv⟩ := hA w
    obtain ⟨u, hu, huv⟩ := h (hv v ((≤[O]).le_refl v))
    exact hu (hv u huv)

theorem kratzer_V7 (w : W) : ProbablyToMight (likelihood O) (might O · w) :=
  fun A hA hmust ↦ hA.not_compl (kratzer_V6 O w Aᶜ hmust)

theorem kratzer_V10 (w : W) : ConditionalToComparative (likelihood O) (ifThen O · · w) := by
  intro A B hAB u hu
  obtain ⟨v, hvA, hvu, hall⟩ := (ifThen_iff O A B w).1 hAB u hu
  exact ⟨v, hall v hvA ((≤[O]).le_refl v), hvu⟩

theorem kratzer_V8 (w : W) : ChancyModusPonens (likelihood O) (ifThen O · · w) := by
  intro A B hAB ⟨hA, hAnot⟩
  rw [ifThen_iff] at hAB
  refine ⟨fun u hu ↦ ?_, fun h ↦ ?_⟩
  · by_cases huA : u ∈ A
    · obtain ⟨v, hvA, hvu, hall⟩ := hAB u huA
      exact ⟨v, hall v hvA ((≤[O]).le_refl v), hvu⟩
    · obtain ⟨a, ha, hau⟩ := hA huA
      obtain ⟨v, hvA, hva, hall⟩ := hAB a ha
      exact ⟨v, hall v hvA ((≤[O]).le_refl v),
        (≤[_]).le_trans _ _ _ hva hau⟩
  · apply hAnot
    by_contra hcon
    have hex : ∃ a ∈ A, ∀ u ∈ Aᶜ, ¬(u ≤[O] a) := by
      by_contra hall
      push Not at hall
      exact hcon fun a ha ↦ hall a ha
    obtain ⟨a, ha, hnone⟩ := hex
    obtain ⟨v, hvA, hva, hall⟩ := hAB a ha
    obtain ⟨u, hu, huv⟩ := h (hall v hvA ((≤[O]).le_refl v))
    have huA : u ∈ A := by
      by_contra huA
      exact hnone u huA ((≤[_]).le_trans _ _ _ huv hva)
    exact hu (hall u huA huv)

theorem kratzer_V9 (w : W) : ChancyModusTollens (likelihood O) (ifThen O · · w) :=
  chancyModusTollens_iff.2 (kratzer_V8 O w)

theorem kratzer_I1 : RightUnion (likelihood O) := rightUnion_lewis

theorem kratzer_I2 : EquiprobabilityCollapse (likelihood O) :=
  equiprobabilityCollapse_of_rightUnion (kratzer_I1 O)

/-- Kratzer's account validates complement transfer V12 for every ordering source. -/
theorem kratzer_V12 : ComplementTransfer (likelihood O) :=
  complementTransfer_of_equiprobabilityCollapse (kratzer_I2 O)

/-- Kratzer's account validates Conjunctivitis when the ordering source ranks any two worlds. -/
theorem kratzer_E1 [Std.Total (≤[O]).le] : Conjunctivitis (likelihood O) :=
  conjunctivitis_of_rightUnion (kratzer_I1 O)

end Kratzer

-- footnote 8, with two tied worlds
theorem kratzer_refutes_V11 : ¬PositiveFormTransfer (likelihood (∅ : Set (Set (Fin 2)))) := by
  intro h
  have hbot (a b : Fin 2) : a ≤[(∅ : Set (Set (Fin 2)))] b :=
    (Preorder.ofLowerSets_le_iff _ _ _).2 fun _ h ↦ h.elim
  exact (h Set.univ {0} (fun _ _ ↦ ⟨0, rfl, hbot _ _⟩) probably_top).2
    fun _ _ ↦ ⟨1, by simp, hbot _ _⟩

theorem kratzer_refutes_E1 :
    ¬Conjunctivitis (likelihood ({{0, 1}, {2, 3}} : Set (Set (Fin 4)))) := by
  intro h
  have hle : ∀ v u : Fin 4, (v ≤[({{0, 1}, {2, 3}} : Set (Set (Fin 4)))] u)
      ↔ (u ∈ ({0, 1} : Set (Fin 4)) → v ∈ ({0, 1} : Set (Fin 4))) ∧
        (u ∈ ({2, 3} : Set (Fin 4)) → v ∈ ({2, 3} : Set (Fin 4))) := fun v u ↦ by
    simp [Preorder.ofLowerSets_le_iff]
  have hφ : Probably (likelihood ({{0, 1}, {2, 3}} : Set (Set (Fin 4))))
      {0, 2, 3} := by
    refine ⟨fun u hu ↦ ⟨0, by simp, ?_⟩, fun hc ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [hle]
      have : u = 1 := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
        omega
      subst this; simp
    · obtain ⟨u, hu, hu2⟩ := @hc 2 (by simp)
      simp only [Set.mem_ofPred_eq] at hu2
      rw [hle] at hu2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
      have : u = 1 := by omega
      subst this; simp at hu2
  have hψ : Probably (likelihood ({{0, 1}, {2, 3}} : Set (Set (Fin 4))))
      {1, 2, 3} := by
    refine ⟨fun u hu ↦ ⟨1, by simp, ?_⟩, fun hc ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [hle]
      have : u = 0 := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
        omega
      subst this; simp
    · obtain ⟨u, hu, hu2⟩ := @hc 2 (by simp)
      simp only [Set.mem_ofPred_eq] at hu2
      rw [hle] at hu2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
      have : u = 0 := by omega
      subst this; simp at hu2
  have hinter : ({0, 2, 3} : Set (Fin 4)) ∩ {1, 2, 3} = {2, 3} := by
    ext x; fin_cases x <;> simp
  have := (h _ _ hφ hψ).1
  simp only [hinter] at this
  obtain ⟨a, ha, ha0⟩ := @this 0 (by simp)
  simp only [Set.mem_ofPred_eq] at ha0
  rw [hle] at ha0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl <;> simp at ha0

/-! ### §4: the possibility space approach -/

section Hamblin

variable {W β : Type*}

section Linear

variable [LinearOrder β] [OrderBot β] (poss : SupBotHom (Set W) β)

instance : IsLikelihoodMono (poss ⁻¹'o (· ≥ ·)) :=
  isLikelihoodMono_preimage_ge_iff.2 (OrderHomClass.mono poss)

theorem hamblin_I1 : RightUnion (poss ⁻¹'o (· ≥ ·)) :=
  (rightUnion_preimage_ge_iff (OrderHomClass.mono poss)).2 (map_sup poss)

theorem hamblin_I2 : EquiprobabilityCollapse (poss ⁻¹'o (· ≥ ·)) :=
  equiprobabilityCollapse_of_rightUnion (hamblin_I1 poss)

theorem hamblin_I3 : HamblinCollapse (poss ⁻¹'o (· ≥ ·)) :=
  hamblinCollapse_of_equiprobabilityCollapse (hamblin_I2 poss)

theorem hamblin_V12 : ComplementTransfer (poss ⁻¹'o (· ≥ ·)) :=
  complementTransfer_of_equiprobabilityCollapse (hamblin_I2 poss)

/-- Hamblin's account validates Conjunctivitis for every possibility measure. -/
theorem hamblin_E1 : Conjunctivitis (poss ⁻¹'o (· ≥ ·)) :=
  conjunctivitis_of_rightUnion (hamblin_I1 poss)

theorem hamblin_V6 (h : poss ⊤ ≠ ⊥) : MustToProbably (poss ⁻¹'o (· ≥ ·)) (· = ⊤) :=
  haveI : IsNontrivial (poss ⁻¹'o (· ≥ ·)) :=
    isNontrivial_preimage_ge_iff.2 (map_bot poss ▸ bot_lt_iff_ne_bot.2 h)
  mustToProbably_eq_top_iff.2 probably_top

theorem hamblin_V7 : ProbablyToMight (poss ⁻¹'o (· ≥ ·)) (· ≠ ⊥) :=
  probablyToMight_ne_bot_iff.2 not_probably_bot

end Linear

/-- The possibility measure with possibility `p w` at the world `w`, on which a proposition is as
possible as its most possible world. -/
def possOfWorlds [CompleteLattice β] (p : W → β) : SupBotHom (Set W) β where
  toFun A := ⨆ w ∈ A, p w
  map_sup' _ _ := iSup_union
  map_bot' := by simp

/-- `threeWorlds` makes the first two of three worlds fully possible and the third half
possible. -/
noncomputable def threeWorlds : SupBotHom (Set (Fin 3)) unitInterval :=
  possOfWorlds ![1, 1, ⟨2⁻¹, by norm_num, by norm_num⟩]

/-- Hamblin's account refutes positive form transfer V11 on `threeWorlds`: `{0, 1}` is probable
and `{0, 2}` is as possible, but the complement `{1}` of `{0, 2}` is fully possible. -/
theorem hamblin_refutes_V11 : ¬PositiveFormTransfer (threeWorlds ⁻¹'o (· ≥ ·)) := by
  intro h
  have hc01 : ({0, 1} : Set (Fin 3))ᶜ = {2} := by ext x; fin_cases x <;> simp
  have hc02 : ({0, 2} : Set (Fin 3))ᶜ = {1} := by ext x; fin_cases x <;> simp
  have hlt : (⟨2⁻¹, by norm_num, by norm_num⟩ : unitInterval) < 1 := by
    rw [← Subtype.coe_lt_coe]; norm_num
  refine (h {0, 1} {0, 2} ?_ ⟨?_, ?_⟩).2 ?_ <;>
    simp [Order.Preimage, hc01, hc02, threeWorlds, possOfWorlds, hlt, hlt.le]

end Hamblin

/-! ### §5: semantics with probability spaces

An epistemic probability space is a measure `μ` with a set `E` of accessible worlds of probability
`1`. *Must* and *might* quantify over `E`, and *if `A`* shifts the space to `E ∩ A` with `μ`
conditioned on `A`. -/

section Probability

variable {W : Type*} [MeasurableSpace W] [DiscreteMeasurableSpace W] (μ : Measure W)
  [IsProbabilityMeasure μ] {E A B : Set W}

theorem prob_V6 (hE : μ E = 1) : MustToProbably (μ ⁻¹'o (· ≥ ·)) (E ⊆ ·) := fun A hA ↦ by
  have h1 : μ A = 1 := le_antisymm prob_le_one (hE ▸ measure_mono hA)
  have h0 : μ Aᶜ = 0 := (prob_compl_eq_zero_iff .of_discrete).2 h1
  simp [Probably, AsymmRel, Order.Preimage, h0, h1]

theorem prob_V7 (hE : μ E = 1) : ProbablyToMight (μ ⁻¹'o (· ≥ ·)) fun A ↦ (E ∩ A).Nonempty := by
  intro A hA
  by_contra hne
  have hsub : A ⊆ Eᶜ := fun w hw hwE ↦ hne ⟨w, hwE, hw⟩
  have h0 : μ A = 0 := measure_mono_null hsub ((prob_compl_eq_zero_iff .of_discrete).2 hE)
  exact hA.2 (by simp [Order.Preimage, h0])

theorem prob_V10 (hE : μ E = 1) :
    ConditionalToComparative (μ ⁻¹'o (· ≥ ·)) fun A B ↦ E ∩ A ⊆ B := fun A B hAB ↦
  calc μ A ≤ μ (B ∪ Eᶜ) := measure_mono fun w hw ↦ (em (w ∈ E)).imp (hAB ⟨·, hw⟩) id
    _ ≤ μ B + μ Eᶜ := measure_union_le _ _
    _ = μ B := by rw [(prob_compl_eq_zero_iff .of_discrete).2 hE, add_zero]

theorem prob_V8 (hE : μ E = 1) :
    ChancyModusPonens (μ ⁻¹'o (· ≥ ·)) fun A B ↦ E ∩ A ⊆ B :=
  chancyModusPonens_of_conditionalToComparative (prob_V10 μ hE) positiveFormTransfer

theorem prob_V9 (hE : μ E = 1) :
    ChancyModusTollens (μ ⁻¹'o (· ≥ ·)) fun A B ↦ E ∩ A ⊆ B :=
  chancyModusTollens_iff.2 (prob_V8 μ hE)

theorem cond_inter_eq_one (hE : μ E = 1) (hA : μ A ≠ 0) : μ[E ∩ A | A] = 1 := by
  have := cond_isProbabilityMeasure hA
  refine le_antisymm prob_le_one ?_
  calc (1 : ENNReal) = μ[A | A] := (cond_apply_self hA (measure_ne_top μ A)).symm
    _ ≤ μ[E ∩ A | A] + μ[Eᶜ | A] := by
        refine (measure_mono fun w hw ↦ ?_).trans (measure_union_le _ _)
        exact (em (w ∈ E)).imp (⟨·, hw⟩) id
    _ = μ[E ∩ A | A] := by
        rw [(cond_absolutelyContinuous (μ := μ) (s := A))
          ((prob_compl_eq_zero_iff .of_discrete).2 hE), add_zero]

theorem probably_cond_of_ifThen (hE : μ E = 1) (hA : μ A ≠ 0) (h : E ∩ A ⊆ B) :
    Probably (μ[|A] ⁻¹'o (· ≥ ·)) B :=
  haveI := cond_isProbabilityMeasure hA
  prob_V6 μ[|A] (cond_inter_eq_one μ hE hA) B h

end Probability

private theorem uniform_preimage_ge_iff {n : ℕ} [NeZero n] {A B : Set (Fin n)} :
    (uniformOn (Set.univ : Set (Fin n)) ⁻¹'o (· ≥ ·)) A B ↔ B.ncard ≤ A.ncard :=
  uniformOn_univ_le_iff

theorem prob_refutes_I1_I2 :
    ¬RightUnion (uniformOn (Set.univ : Set (Fin 2)) ⁻¹'o (· ≥ ·)) ∧
      ¬EquiprobabilityCollapse (uniformOn (Set.univ : Set (Fin 2)) ⁻¹'o (· ≥ ·)) := by
  have hc : ({0} : Set (Fin 2))ᶜ = {1} := by ext x; fin_cases x <;> simp
  have hu : ({1} : Set (Fin 2)) ⊔ {0} = Set.univ := by ext x; fin_cases x <;> simp
  constructor
  · intro h
    have := h {0} {1} {0} (by simp [uniformOn_univ_le_iff]) (by simp)
    rw [hu, uniform_preimage_ge_iff] at this
    simp at this
  · intro h
    have := h {0} Set.univ (by simp [hc, uniformOn_univ_le_iff])
    rw [uniform_preimage_ge_iff] at this
    simp at this

theorem prob_refutes_I3 : ¬HamblinCollapse (uniformOn (Set.univ : Set (Fin 3)) ⁻¹'o (· ≥ ·)) := by
  intro h
  have hA : ({0, 1} : Set (Fin 3)).ncard = 2 := Set.ncard_pair (by decide)
  have hc : ({0, 1} : Set (Fin 3))ᶜ = {2} := by ext x; fin_cases x <;> simp
  have := h {0, 1} Set.univ ⟨by rw [uniform_preimage_ge_iff, hc, hA, Set.ncard_singleton]; omega,
    by rw [uniform_preimage_ge_iff, hc, hA, Set.ncard_singleton]; omega⟩
  rw [uniform_preimage_ge_iff, hA] at this
  simp at this

/-! #### The twelve-sided die

The face numbered `k + 1` is `k : Fin 12`, so *below 9* is `k < 8` and *above 4* is `4 ≤ k`. -/

private theorem probably_die_iff (A : Set (Fin 12)) :
    Probably (uniformOn (Set.univ : Set (Fin 12)) ⁻¹'o (· ≥ ·)) A ↔ 6 < A.ncard := by
  have : A.ncard + Aᶜ.ncard = 12 := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Probably, AsymmRel, uniform_preimage_ge_iff, uniform_preimage_ge_iff]
  omega

/-- On the fair twelve-sided die (P1) and (P2) are true and (C) is false. -/
theorem die_rows :
    (Probably (uniformOn (Set.univ : Set (Fin 12)) ⁻¹'o (· ≥ ·)) {k | k.val < 8} ↔
      Examples.die_p1.verdict = some true) ∧
    (Probably (uniformOn (Set.univ : Set (Fin 12)) ⁻¹'o (· ≥ ·)) {k | 4 ≤ k.val} ↔
      Examples.die_p2.verdict = some true) ∧
    (Probably (uniformOn (Set.univ : Set (Fin 12)) ⁻¹'o (· ≥ ·)) {k | 4 ≤ k.val ∧ k.val < 8} ↔
      Examples.die_c.verdict = some true) := by
  have h8 : ({k : Fin 12 | k.val < 8} : Set (Fin 12)).ncard = 8 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]; decide
  have h8' : ({k : Fin 12 | 4 ≤ k.val} : Set (Fin 12)).ncard = 8 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]; decide
  have h4 : ({k : Fin 12 | 4 ≤ k.val ∧ k.val < 8} : Set (Fin 12)).ncard = 4 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]; decide
  simp [probably_die_iff, h8, h8', h4, Examples.die_p1, Examples.die_p2, Examples.die_c]

theorem prob_refutes_E1 : ¬Conjunctivitis (uniformOn (Set.univ : Set (Fin 12)) ⁻¹'o (· ≥ ·)) := by
  intro h
  have hint : ({k : Fin 12 | k.val < 8} ⊓ {k : Fin 12 | 4 ≤ k.val} : Set (Fin 12)) =
      {k : Fin 12 | 4 ≤ k.val ∧ k.val < 8} := by
    ext k; simp [and_comm]
  have hc := h _ _ (die_rows.1.2 rfl) (die_rows.2.1.2 rfl)
  rw [hint] at hc
  exact absurd (die_rows.2.2.1 hc) (by decide)

/-! ### §6: scales

*Probably* as a relative adjective compares the probability with a contextual threshold `n`. -/

section Threshold

variable {W : Type*} [MeasurableSpace W] (P : Measure W)

/-- *Probably* with threshold `n` holds of `A` when `Pr A > n`. -/
def probablyAt (n : ℝ) (A : Set W) : Prop := n < P.real A

theorem probablyAt_V1 [DiscreteMeasurableSpace W] [IsProbabilityMeasure P] {n : ℝ}
    (hn : 1 / 2 ≤ n) (A : Set W) : probablyAt P n A → ¬probablyAt P n Aᶜ := by
  intro hA hAc
  have := probReal_add_probReal_compl (μ := P) (.of_discrete : MeasurableSet A)
  simp only [probablyAt] at hA hAc
  linarith

end Threshold

theorem probablyAt_coin_V1_iff (n : ℝ) :
    (∀ A : Set (Fin 2), probablyAt (uniformOn Set.univ) n A →
      ¬probablyAt (uniformOn Set.univ) n Aᶜ) ↔ 1 / 2 ≤ n := by
  refine ⟨fun h ↦ not_lt.1 fun hn ↦ ?_, fun hn ↦ probablyAt_V1 _ hn⟩
  have hc : ({0} : Set (Fin 2))ᶜ = {1} := by ext x; fin_cases x <;> simp
  have h0 := h {0}
  simp only [probablyAt, hc, uniformOn_univ_real_singleton, Fintype.card_fin] at h0
  norm_num at h0
  linarith [h0 hn]

end Yalcin2010
