module

public import Mathlib.Order.Hom.Bounded
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Linglib.Semantics.Degree.Comparison
public import Linglib.Semantics.Embedding.Preference.ExpectedValue
public import Linglib.Core.Probability.UniformOn
public import Linglib.Languages.English.Adjectives
public import Studies.Lassiter2015
public import Linglib.Core.MeasureTheory.Measure.Dirac

/-!
# Lassiter (2017): Graded Modality

This file formalizes chapters 4 to 8 of Lassiter.

Chapters 4 to 6 place the epistemic adjectives and auxiliaries on one scale. *Likely* and
*probable* measure a proposition by its probability, on a scale bounded below by the likelihood
of a contradiction and above by that of a tautology (`likelihood_univ`, `ofOrder_probability`),
and they are relative adjectives on it. *Certain* takes the scale's maximum as its standard and
*possible* its minimum, so the three are the positive forms of likelihood at Kennedy's three
standards on one closed scale (`likely_eq_preimage`, `certain_eq_preimage`,
`possible_eq_preimage`). A relative adjective on a closed scale is what Kennedy's
Interpretive Economy excludes, `Boundedness.Admits`, and what the book's own typology
(4.58) allows: *likely* is the counter-example of p. 82
(`coherent_and_not_admits_contextual_probability`). The distribution of *completely* and
*slightly*, which Kennedy reads off the scale, the book reads off the positive form (§4.2.9);
Kennedy's licensing is the book's quantified over the standards Interpretive Economy admits
(`licenses_iff_exists_admits`), so the two disagree exactly on adjectives like *likely*, which
license neither (`not_licensesPos_contextual`).

The auxiliaries are thresholds on the same scale (6.29), Lassiter 2015's `probMust` and
`probMight`, and at threshold one they are the adjectives *certain* and *possible*
(`mem_possible_iff_not_mem_certain_compl`). The ordering of the five thresholds of p. 152 makes
every item entail every weaker one (`antitone_pos`), and the strong theory, a *must* at
probability one, conflicts with that ordering (`not_strictMono_of_strong`), as does a *might* at
probability zero (`not_strictMono_of_might_zero`); with a positive threshold *might* is strictly
stronger than *possible* (`exists_mem_possible_not_mem_might`).

Chapters 7 and 8 give the scalar semantics of *good* and *ought*. Goodness is expected value, the
probability-weighted average of world values over a proposition, which is an intermediate measure
of propositions. *Ought* is constrained rather than defined: Sloman's Principle relates it to
goodness (an obligatory proposition is strictly better than each of its alternatives, after
Sloman), the Smith Principle restricts agglomeration to exhaustive pairs, and Weakening closes
obligation under disjunction. Sloman's Principle alone excludes conflicting oughts, `ought φ`
together with `ought ¬φ`, and the Smith Principle carries the Smith argument from `ought (M ∨ S)`
and `ought ¬M` to `ought S`, on a sample model that meets the Sloman requirements of all three. On
Cariani's four-world counter-model to Weakening, where `A` and `B` each beat their negations in
expected value but `A ∨ B` ties with its negation, Sloman's Principle and Weakening together make
`ought A` and `ought B` incompatible.

Read as the positive form of a measure of obligation, *ought* takes its logic from that measure.
If the measure is intermediate, obligation is closed under the disjunction of disjoint
propositions, and it satisfies the Smith Principle when no proposition is obligatory together with
its negation, which Sloman's Principle ensures over polar alternatives. The positive form of
expected value carries the Smith argument on the sample model in this way. It is not closed under
disjunction in general, since on Cariani's model a threshold from 0 up to 25 lies below the
expected values of `A` and of `B` and not below that of `A ∨ B`, and it can hold of a proposition
and its negation, as a threshold below −25 does there.

## Implementation notes

Probabilities are probability measures read on their real values, as in Lassiter 2015, and
the probability scale is the closed real unit interval. The p. 82 claim that the likelihood
scale, if connected, is isomorphic to a finitely additive probability holds of these measures by
construction; its measurement-theoretic direction, from the axioms listed on p. 97 to a measure,
is not formalized, and the tower's own representation theorem uses Scott's cancellation
condition rather than those axioms. The book states the threshold ordering twice: strictly on
p. 152, θ_possible < θ_might < θ_likely < θ_must < θ_certain, which `StrictMono` records, and on
p. 156 with θ_possible = θ_might. That the Disjunctive Inference fails on the probability scale,
and that *more likely than* does not entail *might*, are Lassiter 2015's
`Lassiter2015.prob_refutes_rightUnion` and `Lassiter2015.weak_refutes_moreLikely_might`.

For chapters 7 and 8, the goodness scale and the alternative sets of the constraint set are
parameters; the consequences take the needed alternative memberships as hypotheses, the polar
sets `{φ, ¬φ}` being the book's weakest choice. The counter-model instantiates the scale by
expected value over an equiprobable domain of four worlds indexed by the truth values of `A` and
`B`. Intermediacy is `MeasurementTheory.IsIntermediate`, which constrains the join of disjoint
propositions, the case of the book's formula for the expected value of a disjunction; the
derivation of Weakening from intermediacy is stated for disjoint propositions accordingly.

## TODO

* The measurement-theoretic representation of p. 82 and p. 97, and its generalization to sets of
  measures when connectedness fails.
* The certainty scales of Analyses 2 and 3 (§5.1.6, §5.1.7), the first a half-open interval
  (`Boundedness.ofOrder_Ioc`) or a log transform.
* The experiment of §6.5 as `Data/Statistics`, and the modifier judgments of §4.2 as examples.

## References

* [lassiter-2017]
* [kennedy-2007]
* [lassiter-2015]
* [scott-1964]
* [cariani-2016]
* [sloman-1970]
-/

@[expose] public section

namespace Lassiter2017

open MeasureTheory

/-! ### Chapter 4: the likelihood scale -/

/-- The probability scale, the closed unit interval, on which *likely* and *probable* measure
propositions (§4.1). -/
abbrev Probability : Type := Set.Icc (0 : ℝ) 1

section Scale

open ComparativeProbability

variable {W : Type*} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]

/-- A proposition's degree of likelihood is its probability. -/
noncomputable def likelihood (A : Set W) : Probability :=
  ⟨P.real A, measureReal_nonneg, measureReal_le_one⟩

@[simp] theorem coe_likelihood (A : Set W) : (likelihood P A : ℝ) = P.real A := rfl

/-- Nothing is likelier than a tautology (p. 84). -/
@[simp] theorem likelihood_univ : likelihood P Set.univ = ⊤ := Subtype.ext (by simp)

-- p. 84
@[simp] theorem likelihood_empty : likelihood P ∅ = ⊥ := Subtype.ext (by simp)

/-- Likelihood as a bounded order homomorphism from propositions to the probability scale. -/
noncomputable def likelihoodHom : BoundedOrderHom (Set W) Probability where
  toFun := likelihood P
  monotone' _ _ h := Subtype.mk_le_mk.2 (measureReal_mono h)
  map_top' := likelihood_univ P
  map_bot' := likelihood_empty P

@[simp] theorem coe_likelihoodHom : ⇑(likelihoodHom P) = likelihood P := rfl

end Scale

/-- The probability scale is totally closed (p. 82, p. 97). -/
theorem ofOrder_probability : Boundedness.ofOrder Probability = .closed :=
  Boundedness.ofOrder_Icc zero_le_one

/-! ### Two typologies of standards (§4.2.4–§4.2.6) -/

section Typology


/-- A positive standard admits a scale as in (4.58), where a minimum or maximum standard needs its
endpoint and a contextual standard fits any scale. Interpretive Economy, `Boundedness.Admits`,
is (4.59), which confines the contextual standard to open scales. -/
def Coherent (b : Boundedness) (s : PositiveStandard) : Prop := s = .contextual ∨ b.Admits s

theorem coherent_of_admits {b : Boundedness} {s : PositiveStandard} (h : b.Admits s) :
    Coherent b s :=
  .inr h

theorem coherent_and_not_admits_contextual {b : Boundedness} (hb : b ≠ .open_) :
    Coherent b .contextual ∧ ¬ b.Admits .contextual :=
  ⟨.inl rfl, Boundedness.not_admits_contextual_of_ne_open hb⟩

/-- On the probability scale a contextual standard is coherent and Interpretive Economy excludes
it, so a relative *likely* is the counter-example of p. 82. -/
theorem coherent_and_not_admits_contextual_probability :
    Coherent (Boundedness.ofOrder Probability) .contextual ∧
      ¬ (Boundedness.ofOrder Probability).Admits .contextual :=
  coherent_and_not_admits_contextual (by rw [ofOrder_probability]; decide)

-- §4.2.6, (0, 1)
theorem ofOrder_Ioo_zero_one :
    Boundedness.ofOrder (Set.Ioo (0 : ℝ) 1) = .open_ ∧ (1 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 :=
  ⟨Boundedness.ofOrder_Ioo, fun h ↦ lt_irrefl _ h.2⟩

/-- As the book licenses maximizers and minimizers (§4.2.9), *completely* takes the positive
form of a maximum adjective and *slightly* that of a minimum adjective, whatever the scale. -/
def LicensesPos : EndpointModifier → PositiveStandard → Prop
  | .maximizer, s => s = .maxEndpoint
  | .minimizer, s => s = .minEndpoint

instance : ∀ m s, Decidable (LicensesPos m s)
  | .maximizer, s => inferInstanceAs (Decidable (s = .maxEndpoint))
  | .minimizer, s => inferInstanceAs (Decidable (s = .minEndpoint))

theorem licenses_iff_exists_admits (m : EndpointModifier) (b : Boundedness) :
    b.Licenses m ↔ ∃ s, b.Admits s ∧ LicensesPos m s := by
  cases m <;> cases b <;> simp [Boundedness.Licenses, LicensesPos, Boundedness.HasMin,
    Boundedness.HasMax]

/-- A relative adjective licenses neither endpoint modifier, so *completely likely* and *slightly
likely* lack a degree reading ((4.62), (4.63)). -/
theorem not_licensesPos_contextual (m : EndpointModifier) :
    ¬ LicensesPos m .contextual := by
  cases m <;> simp [LicensesPos]

end Typology

/-! ### The epistemic adjectives on one scale (§4.2.2, §5.1.5, §5.2.5) -/

section Adjectives

open ComparativeProbability

variable {W : Type*} [MeasurableSpace W] (P : Measure W) {A : Set W} {θ : ℝ}

/-- *Likely* and *probable* are relative adjectives, true above a contextual threshold. -/
def likely (θ : ℝ) : Set (Set W) := P.real ⁻¹' Set.Ioi θ

/-- *Certain* and *sure* take the maximum standard of the probability scale (§5.1.5). -/
def certain : Set (Set W) := P.real ⁻¹' Set.Ici 1

/-- *Possible* takes the minimum standard of the probability scale (§5.2.5). -/
def possible : Set (Set W) := P.real ⁻¹' Set.Ioi 0

theorem mem_possible_iff : A ∈ possible P ↔ 0 < P.real A := Iff.rfl

-- §5.1.4
theorem certain_subset_likely (hθ : θ < 1) : certain P ⊆ likely P θ :=
  fun _ h ↦ lt_of_lt_of_le hθ h

-- §5.2.3
theorem likely_subset_possible (hθ : 0 ≤ θ) : likely P θ ⊆ possible P :=
  fun _ h ↦ lt_of_le_of_lt hθ h

variable [IsProbabilityMeasure P]

theorem mem_certain_iff : A ∈ certain P ↔ P.real A = 1 :=
  ⟨fun h ↦ le_antisymm measureReal_le_one h, fun h ↦ h.ge⟩

/-- A measurable proposition is certain exactly when it holds almost surely, so the certainties are
closed under conjunction and consequence as the sets of a filter are. -/
theorem mem_certain_iff_mem_ae (hA : MeasurableSet A) : A ∈ certain P ↔ A ∈ ae P := by
  rw [mem_certain_iff, measureReal_def, ENNReal.toReal_eq_one_iff, mem_ae_iff_prob_eq_one hA]

theorem likely_eq_preimage (θ : Probability) : likely P θ = likelihood P ⁻¹' Set.Ioi θ :=
  rfl

theorem certain_eq_preimage : certain P = likelihood P ⁻¹' Set.Ici ⊤ := by
  ext A
  rw [mem_certain_iff, Set.mem_preimage, Set.mem_Ici, top_le_iff, Subtype.ext_iff,
    coe_likelihood, Set.Icc.coe_top]

theorem possible_eq_preimage : possible P = likelihood P ⁻¹' Set.Ioi ⊥ := by
  ext A
  rw [mem_possible_iff, Set.mem_preimage, Set.mem_Ioi, ← Subtype.coe_lt_coe, coe_likelihood,
    Set.Icc.coe_bot]

/-- The English language file agrees, since its *possible* takes the minimum standard and its
*impossible* the maximum of the dual (§5.2.5). The language file's possibility scale is only lower
closed; the maximum of the probability scale is the book's claim that *possible* shares the scale
of *likely*. -/
example : English.Adjectives.possible.standard = some .minEndpoint ∧
    English.Adjectives.impossible.standard = some .maxEndpoint := by
  decide

/-- *Certain* and *possible* are [lassiter-2015]'s strong *must* and *might* at threshold one (p.
156), and so duals. -/
theorem mem_possible_iff_not_mem_certain_compl [DiscreteMeasurableSpace W] :
    A ∈ possible P ↔ Aᶜ ∉ certain P := by
  have h := Lassiter2015.probMight_iff_not_probMust_compl P 1 A
  rwa [Lassiter2015.probMight, sub_self] at h

/-- *n percent A* compares the degree with the scale's maximum (4.51b). -/
def percent (n : ℝ) : Set (Set W) := {A | P.real A / P.real Set.univ = n / 100}

-- p. 121–122
theorem mem_percent_iff (n : ℝ) : A ∈ percent P n ↔ P.real A = n / 100 := by
  simp [percent]

-- p. 103
theorem mem_percent_fifty_iff [DiscreteMeasurableSpace W] :
    A ∈ percent P 50 ↔ P.real A = P.real Aᶜ := by
  rw [mem_percent_iff]
  have := probReal_add_probReal_compl (μ := P) (.of_discrete : MeasurableSet A)
  constructor <;> intro h <;> linarith

end Adjectives

/-! ### Chapter 6: the thresholds -/

/-- The five epistemic items of the ordering on p. 152, weakest first. -/
inductive EpistemicItem
  | possible | might | likely | must | certain
  deriving DecidableEq

namespace EpistemicItem

/-- The rank of an item in the strength ordering. -/
def rank : EpistemicItem → Fin 5
  | .possible => 0 | .might => 1 | .likely => 2 | .must => 3 | .certain => 4

theorem rank_injective : Function.Injective rank := fun a b h ↦ by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

instance : LinearOrder EpistemicItem := LinearOrder.lift' rank rank_injective

/-- The rank as an order embedding into `Fin 5`. -/
def rankOrderEmbedding : EpistemicItem ↪o Fin 5 := .ofMapLEIff rank fun _ _ ↦ Iff.rfl

@[simp] theorem coe_rankOrderEmbedding : ⇑rankOrderEmbedding = rank := rfl

/-- *Must* and *certain* compare the probability weakly with their thresholds, *might*, *likely*
and *possible* strictly (6.29). -/
def comparison : EpistemicItem → Comparison
  | .must | .certain => .ge
  | .possible | .might | .likely => .gt

end EpistemicItem

section Thresholds

open ComparativeProbability

variable {W : Type*} [MeasurableSpace W] (P : Measure W) (θ : EpistemicItem → ℝ) {A : Set W}

/-- The positive form of an item under a profile of thresholds. -/
def pos (i : EpistemicItem) : Set (Set W) := P.real ⁻¹' i.comparison.interval (θ i)

theorem mem_pos_iff (i : EpistemicItem) : A ∈ pos P θ i ↔ i.comparison.Rel (P.real A) (θ i) :=
  Comparison.mem_interval _ _ _

-- (6.29a) [lassiter-2015]
theorem mem_pos_must_iff : A ∈ pos P θ .must ↔ Lassiter2015.probMust P (θ .must) A := Iff.rfl

-- (6.29b), p. 156 [lassiter-2015]
theorem mem_pos_might_iff [DiscreteMeasurableSpace W] [IsProbabilityMeasure P]
    (hdual : θ .might = 1 - θ .must) :
    A ∈ pos P θ .might ↔ Aᶜ ∉ pos P θ .must := by
  have h := Lassiter2015.probMight_iff_not_probMust_compl P (θ .must) A
  rw [Lassiter2015.probMight, ← hdual] at h
  exact h

theorem pos_certain (h : θ .certain = 1) : pos P θ .certain = certain P := by
  simp [pos, EpistemicItem.comparison, certain, h]

theorem pos_possible (h : θ .possible = 0) : pos P θ .possible = possible P := by
  simp [pos, EpistemicItem.comparison, possible, h]

/-- The positive forms are antitone in strength, so *certain*, *must*, *likely*, *might*, *possible*
each entail the next (p. 152, §6.1, (6.14), (6.18), §6.5). -/
theorem antitone_pos (hθ : StrictMono θ) : Antitone (pos P θ) := by
  -- each item's interval lies between the strict and the weak bound at its threshold
  have hI (i : EpistemicItem) (x : ℝ) : i.comparison.interval x ⊆ Set.Ici x := by
    cases i <;> first | exact subset_rfl | exact Set.Ioi_subset_Ici_self
  have hO (i : EpistemicItem) (x : ℝ) : Set.Ioi x ⊆ i.comparison.interval x := by
    cases i <;> first | exact subset_rfl | exact Set.Ioi_subset_Ici_self
  intro i j hij
  rcases hij.lt_or_eq with h | rfl
  · exact Set.preimage_mono <| (hI j _).trans <| (Set.Ici_subset_Ioi.2 (hθ h)).trans (hO i _)
  · exact le_rfl

-- (6.16) says *much* more likely; a threshold above one half gives only *more* likely
theorem compl_lt_of_mem_must [DiscreteMeasurableSpace W] [IsProbabilityMeasure P] {θ' : ℝ}
    (hθ : 1 / 2 < θ') (h : A ∈ P.real ⁻¹' Set.Ici θ') : P.real Aᶜ < P.real A := by
  have := probReal_add_probReal_compl (μ := P) (.of_discrete : MeasurableSet A)
  change θ' ≤ P.real A at h
  linarith

-- (6.19)
theorem mem_might_of_compl_lt [DiscreteMeasurableSpace W] [IsProbabilityMeasure P] {θ' : ℝ}
    (hθ : θ' ≤ 1 / 2) (h : P.real Aᶜ < P.real A) : A ∈ P.real ⁻¹' Set.Ioi θ' := by
  have := probReal_add_probReal_compl (μ := P) (.of_discrete : MeasurableSet A)
  change θ' < P.real A
  linarith

-- p. 164
theorem must_lt_certain_iff_possible_lt_might (hmm : θ .might = 1 - θ .must)
    (hcp : θ .possible = 1 - θ .certain) : θ .must < θ .certain ↔ θ .possible < θ .might := by
  constructor <;> intro h <;> linarith

/-- A *must* at probability one conflicts with the ordering of p. 152 when no threshold exceeds the
tautology's degree (§6.1). -/
theorem not_strictMono_of_strong (h : θ .must = 1) (hc : θ .certain ≤ 1) : ¬ StrictMono θ :=
  fun hθ ↦ (hθ (show EpistemicItem.must < .certain by decide)).not_ge (h ▸ hc)

/-- Likewise a *might* at probability zero cannot be stronger than *possible* (p. 152). -/
theorem not_strictMono_of_might_zero (h : θ .might = 0) (hp : 0 ≤ θ .possible) :
    ¬ StrictMono θ :=
  fun hθ ↦ (hθ (show EpistemicItem.possible < .might by decide)).not_ge (h ▸ hp)

end Thresholds

/-- With a positive threshold, *might* is strictly stronger than *possible* (§6.5), since a
proposition of probability exactly `θ` is possible and not a *might*. -/
theorem exists_mem_possible_not_mem_might {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    ∃ P : Measure (Fin 2), IsProbabilityMeasure P ∧ ∃ A : Set (Fin 2),
      A ∈ possible P ∧ A ∉ P.real ⁻¹' Set.Ioi θ := by
  have hw (i : Fin 2) : 0 ≤ (![θ, 1 - θ] : Fin 2 → ℝ) i := by
    fin_cases i <;> simp <;> linarith
  set P : Measure (Fin 2) :=
    ∑ i, ENNReal.ofReal (![θ, 1 - θ] i) • Measure.dirac i with hP
  have hP0 : P.real {0} = θ := by
    rw [hP, Measure.finsetSum_ofReal_smul_dirac_real_singleton hw]
    simp
  refine ⟨P, Measure.isProbabilityMeasure_finsetSum_ofReal_smul_dirac hw
      (by simp [Fin.sum_univ_two]),
    {0}, ?_, ?_⟩
  · rwa [mem_possible_iff, hP0]
  · simp only [Set.mem_preimage, Set.mem_Ioi, hP0, lt_irrefl, not_false_eq_true]

open Desire MeasurementTheory

section Constraints

variable {W : Type*} {μ : Set W → ℝ} {ought : Set W → Prop} {alt : Set W → Set (Set W)}

/-- The constraints on *ought* relative to a goodness scale `μ` and alternative sets `alt` are
Sloman's Principle, the Smith Principle, and Weakening. -/
structure Constraints (μ : Set W → ℝ) (ought : Set W → Prop) (alt : Set W → Set (Set W)) :
    Prop where
  sloman : ∀ ⦃φ⦄, ought φ → ∀ ψ ∈ alt φ, ψ ≠ φ → μ ψ < μ φ
  smith : ∀ ⦃φ ψ⦄, φ ∪ ψ = Set.univ → ought φ → ought ψ → ought (φ ∩ ψ)
  weakening : ∀ ⦃φ ψ⦄, ought φ → ought ψ → ought (φ ∪ ψ)

variable [Nonempty W] (h : Constraints μ ought alt) {φ ψ : Set W}
include h

theorem Constraints.not_compl (hφ : φᶜ ∈ alt φ) (hφ' : φ ∈ alt φᶜ) (h₁ : ought φ) :
    ¬ ought φᶜ := fun h₂ ↦
  lt_asymm (h.sloman h₁ _ hφ ne_compl_self.symm) (h.sloman h₂ _ hφ' ne_compl_self)

theorem Constraints.not_and_of_le (hne : (φ ∪ ψ)ᶜ ∈ alt (φ ∪ ψ))
    (hle : μ (φ ∪ ψ) ≤ μ (φ ∪ ψ)ᶜ) : ¬ (ought φ ∧ ought ψ) := fun ⟨h₁, h₂⟩ ↦
  (h.sloman (h.weakening h₁ h₂) _ hne ne_compl_self.symm).not_ge hle

end Constraints

/-! ### *Ought* as a positive form (§8.14) -/

section Scalar

variable {W α : Type*} [LinearOrder α] {m : Set W → α} {θ : α} {φ ψ : Set W}

-- (8.78)
theorem weakening_of_isIntermediate (hm : IsIntermediate m) (hd : Disjoint φ ψ) (hφ : θ < m φ)
    (hψ : θ < m ψ) : θ < m (φ ∪ ψ) :=
  hm.sup_mem (s := Set.Ioi θ) hd hφ hψ

/-- The positive form of an intermediate measure satisfies the Smith Principle when it holds of no
proposition together with its negation (8.79). -/
theorem smith_of_isIntermediate (hm : IsIntermediate m) (hex : ∀ ⦃χ⦄, θ < m χ → ¬ θ < m χᶜ)
    (h : φ ∪ ψ = Set.univ) (hφ : θ < m φ) (hψ : θ < m ψ) : θ < m (φ ∩ ψ) :=
  hm.inf_mem (s := Set.Ioi θ) (.Ioi θ) h hφ (hex hψ)

-- §8.9, §8.11: with polar alternatives Sloman's Principle supplies the exclusivity
theorem smith_of_sloman {μ : Set W → ℝ} {alt : Set W → Set (Set W)} [Nonempty W]
    (hm : IsIntermediate m) (hs : ∀ ⦃χ⦄, θ < m χ → ∀ ξ ∈ alt χ, ξ ≠ χ → μ ξ < μ χ)
    (halt : ∀ χ, χᶜ ∈ alt χ) (h : φ ∪ ψ = Set.univ) (hφ : θ < m φ) (hψ : θ < m ψ) :
    θ < m (φ ∩ ψ) :=
  smith_of_isIntermediate hm (fun χ h₁ h₂ ↦ lt_asymm (hs h₁ _ (halt χ) ne_compl_self.symm)
    (hs h₂ _ (by simpa using halt χᶜ) ne_compl_self)) h hφ hψ

end Scalar

attribute [local simp] expectedValue_eq_sum Finset.sum_filter Fintype.sum_prod_type
  Fintype.sum_bool ProbabilityTheory.uniformOn_univ_real_singleton

/-! ### The Smith scenario -/

/-- Smith can do military service, alternative service, or neither. -/
inductive Smith
  | military
  | service
  | neither
  deriving DecidableEq

namespace Smith

instance : Fintype Smith := ⟨{military, service, neither}, fun w ↦ by cases w <;> simp⟩

instance : MeasurableSpace Smith := ⊤

instance : DiscreteMeasurableSpace Smith := ⟨fun _ ↦ trivial⟩

/-- Smith serves in the military. -/
def M : Set Smith := {military}

/-- Smith performs alternative service. -/
def S : Set Smith := {service}

/-- The sample model's prior makes the three options equiprobable. -/
noncomputable abbrev prior : MeasureTheory.Measure Smith :=
  ProbabilityTheory.uniformOn Set.univ

/-- In the sample model only alternative service is worth anything. -/
def value : Smith → ℝ := fun w ↦ if w = service then 1 else 0

private theorem card_eq : Fintype.card Smith = 3 := rfl

attribute [local simp] M S value card_eq Finset.univ Fintype.elems Finset.sum_insert

theorem sloman :
    expectedValue prior value (M ∪ S)ᶜ < expectedValue prior value (M ∪ S) ∧
      expectedValue prior value M < expectedValue prior value Mᶜ ∧
      expectedValue prior value Sᶜ < expectedValue prior value S := by
  classical norm_num [-Finset.sum_const]

private theorem inter_compl : (M ∪ S) ∩ Mᶜ = S := by ext w; cases w <;> simp

private theorem union_compl : M ∪ S ∪ Mᶜ = Set.univ := by ext w; cases w <;> simp

theorem ought_S {μ : Set Smith → ℝ} {ought : Set Smith → Prop} {alt : Set Smith → Set (Set Smith)}
    (h : Constraints μ ought alt) (h₁ : ought (M ∪ S)) (h₂ : ought Mᶜ) : ought S :=
  inter_compl ▸ h.smith union_compl h₁ h₂

-- Figure 8.4 under the derivation (8.79)
theorem lt_expectedValue_S {θ : ℝ} (h₀ : 0 ≤ θ) (h : θ < expectedValue prior value (M ∪ S)) :
    θ < expectedValue prior value S := by
  have hM : expectedValue prior value Mᶜᶜ = 0 := by classical norm_num [-Finset.sum_const]
  exact inter_compl ▸ (isIntermediate_expectedValue .of_finite).inf_mem (.Ioi θ)
    union_compl h (hM ▸ h₀.not_gt)

end Smith

/-! ### Cariani's counter-model to Weakening -/

namespace Cariani

/-- Four equiprobable worlds, indexed by the truth values of `A` and `B`. -/
abbrev World := Bool × Bool

/-- The uniform prior. -/
noncomputable abbrev prior : MeasureTheory.Measure World := ProbabilityTheory.uniformOn Set.univ

/-- A world is worth `100` at `A ∧ B`, `-50` at `A ∧ ¬B` and `¬A ∧ B`, and `0` at `¬A ∧ ¬B`. -/
def value : World → ℝ
  | (true, true) => 100
  | (true, false) => -50
  | (false, true) => -50
  | (false, false) => 0

/-- The proposition `A`. -/
def A : Set World := {w | w.1 = true}

/-- The proposition `B`. -/
def B : Set World := {w | w.2 = true}

attribute [local simp] A B value

theorem expectedValue_A : expectedValue prior value A = 25 := by
  classical norm_num [-Finset.sum_const]

theorem expectedValue_compl_A : expectedValue prior value Aᶜ = -25 := by
  classical norm_num [-Finset.sum_const]

theorem expectedValue_B : expectedValue prior value B = 25 := by
  classical norm_num [-Finset.sum_const]

theorem expectedValue_compl_B : expectedValue prior value Bᶜ = -25 := by
  classical norm_num [-Finset.sum_const]

theorem expectedValue_A_union_B : expectedValue prior value (A ∪ B) = 0 := by
  classical norm_num [-Finset.sum_const]

theorem expectedValue_compl_A_union_B : expectedValue prior value (A ∪ B)ᶜ = 0 := by
  classical norm_num [-Finset.sum_const]

theorem sloman :
    expectedValue prior value Aᶜ < expectedValue prior value A ∧
      expectedValue prior value Bᶜ < expectedValue prior value B := by
  rw [expectedValue_A, expectedValue_compl_A, expectedValue_B, expectedValue_compl_B]; norm_num

-- Table 8.4: the positive form of expected value is not closed under disjunction
theorem lt_and_lt_and_not_lt_union {θ : ℝ} (h₀ : 0 ≤ θ) (h : θ < 25) :
    θ < expectedValue prior value A ∧ θ < expectedValue prior value B ∧
      ¬ θ < expectedValue prior value (A ∪ B) := by
  rw [expectedValue_A, expectedValue_B, expectedValue_A_union_B]
  exact ⟨h, h, h₀.not_gt⟩

-- p. 255: the positive form of expected value can hold of a proposition and its negation
theorem lt_and_lt_compl {θ : ℝ} (h : θ < -25) :
    θ < expectedValue prior value A ∧ θ < expectedValue prior value Aᶜ := by
  rw [expectedValue_A, expectedValue_compl_A]
  exact ⟨h.trans (by norm_num), h⟩

theorem not_ought_and {ought : Set World → Prop} {alt : Set World → Set (Set World)}
    (h : Constraints (expectedValue prior value) ought alt) (halt : (A ∪ B)ᶜ ∈ alt (A ∪ B)) :
    ¬ (ought A ∧ ought B) :=
  h.not_and_of_le halt (expectedValue_compl_A_union_B ▸ expectedValue_A_union_B ▸ le_rfl)

end Cariani

end Lassiter2017
