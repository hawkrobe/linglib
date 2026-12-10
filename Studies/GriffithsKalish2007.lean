module

public import Linglib.Core.Order.Argmax
public import Linglib.Core.Probability.Kernel.Composition.Lemmas
public import Linglib.Core.Probability.Kernel.Invariance
public import Linglib.Core.Probability.Kernel.Posterior
public import Linglib.Core.Probability.UniformOn
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Griffiths and Kalish (2007): Language Evolution by Iterated Learning With Bayesian Agents

In iterated learning each learner sees data produced by the previous learner and adopts a
language. With a production kernel $\kappa$ from languages to data and a learning kernel $L$ from
data to languages, the languages of successive learners form a Markov chain with transition
$L \circ \kappa$.

A learner who samples from the posterior under a prior $\mu$ has $L = \kappa^\dagger_\mu$, and the
chain keeps $\mu$ stationary. On a finite set of languages, each of positive prior mass and any
two joined by a chain of languages that share a datum, $\mu$ is the only stationary distribution
and the chain converges to it from any start. A learner who takes a language of greatest
posterior mass, choosing uniformly among ties, is the MAP learner.

Both chains are worked out for two languages $L_1$ and $L_2$. A datum is an object $x$ drawn
from a fixed distribution $P$ together with a speaker's answer to whether $x$ elicits the
utterance; a speaker of $L_i$ answers as $L_i$ does with probability $1 - \varepsilon$. The prior
gives $L_1$ probability $\alpha$, and $s$ is the mass of the objects on which the two languages
agree. Unless $s = 0$ and $\varepsilon = 0$, the sampling chain has the prior as its only
stationary distribution and converges to it from any start. For $\alpha > 1/2$ and
$\varepsilon < 1/2$ the MAP chain moves from $L_1$ to $L_2$ with probability
$(1 - s)\,\varepsilon\,\rho$ and stays at $L_2$ with probability $(1 - s)(1 - \varepsilon)\,\rho$,
where $\rho$ is $1$, $1/2$ or $0$ as $\varepsilon$ is below, at or above $1 - \alpha$. Below
$1 - \alpha$ its only stationary distribution gives $L_1$ probability
$(s + (1 - s)\varepsilon) / (s + 2 (1 - s)\varepsilon)$, whatever the value of $\alpha$, and the
chain converges to it at rate $(1 - s)(1 - 2\varepsilon)$; above $1 - \alpha$ the chain is
absorbed in $L_1$.

## Implementation notes

* Stationarity is mathlib's `Kernel.Invariant`, and the chains are compositions of kernels, so
  they get no definitions. The results on sampling that do not involve the two-language model are
  stated with the posterior: `ProbabilityTheory.invariant_posterior_comp` for any likelihood on a
  standard Borel space of languages, and `ProbabilityTheory.invariant_posterior_comp_iff` and
  `ProbabilityTheory.tendsto_pow_posterior_comp_real_singleton` for a finite set of languages.
* The sampling learner is mathlib's posterior `κ†μ`, which is determined only up to a null set of
  data. The chain's steps from a language of positive prior mass do not depend on the version.
* On a datum no language produces, every language ties and the MAP learner chooses uniformly.
* The prior is mathlib's Bernoulli measure `Ber(one, two, α)` and the speaker's answer is
  `Ber(b, !b, σ ε)` at the language's answer `b`, with `α` and `ε` in the unit interval, so the
  kernels are Markov kernels with no side conditions.
* The stationary distribution of a chain on the two languages is given by its mass at `L₁`.

## TODO

* Convergence of a finite chain is proved for chains with a language that can follow itself and
  that every language reaches, which covers sampling learners on any finite set of languages. An
  aperiodic chain with no such language is not covered.
* The compositionality simulations and the population dynamics are not formalized.

## References

* [griffiths-kalish-2007]
-/

@[expose] public section

namespace GriffithsKalish2007

open MeasureTheory ProbabilityTheory Finset Filter unitInterval
open scoped ENNReal Topology

/-! ### The MAP learner -/

section MAP

variable {H D : Type*} [MeasurableSpace H] [MeasurableSpace D] [Fintype H] [Countable D]
  [MeasurableSingletonClass D]

/-- Eq. (41): the MAP learner chooses uniformly among the languages that maximize prior times
likelihood. -/
noncomputable def mapLearner (κ : Kernel H D) (μ : Measure H) : Kernel D H :=
  Kernel.ofFunOfCountable fun d ↦ uniformOn ↑(univ.argmax fun h ↦ μ {h} * κ h {d})

theorem mapLearner_apply (κ : Kernel H D) (μ : Measure H) (d : D) :
    mapLearner κ μ d = uniformOn ↑(univ.argmax fun h ↦ μ {h} * κ h {d}) := rfl

instance [MeasurableSingletonClass H] [Nonempty H] (κ : Kernel H D) (μ : Measure H) :
    IsMarkovKernel (mapLearner κ μ) :=
  ⟨fun _ ↦ isProbabilityMeasure_uniformOn (finite_toSet _)
    (coe_nonempty.2 (argmax_nonempty univ_nonempty))⟩

end MAP

/-! ### Two languages -/

/-- The two languages `L₁` and `L₂` of §2.3. -/
inductive Language
  | one
  | two
  deriving DecidableEq, Fintype, Inhabited

namespace Language

instance : MeasurableSpace Language := ⊤

instance : DiscreteMeasurableSpace Language := ⟨fun _ ↦ trivial⟩

theorem univ_eq : (univ : Finset Language) = {one, two} := by decide

theorem argmax_eq (v : Language → ℝ≥0∞) :
    univ.argmax v = if v two < v one then {one} else if v one < v two then {two} else univ := by
  ext i
  simp only [mem_argmax, univ_eq, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  split_ifs with h₁ h₂
  · cases i <;> simp [h₁.le, not_le.2 h₁]
  · cases i <;> simp [h₂.le, not_le.2 h₂]
  · cases i <;> simp [not_lt.1 h₁, not_lt.1 h₂]

theorem eq_one_or_eq_two (c : Language) : c = one ∨ c = two := by
  cases c <;> simp

end Language

open Language

-- Between two languages the MAP learner takes the one of greater prior times likelihood and
-- splits a tie evenly.
theorem mapLearner_real_two {D : Type*} [MeasurableSpace D] [Countable D]
    [MeasurableSingletonClass D] (κ : Kernel Language D) [IsFiniteKernel κ] (μ : Measure Language)
    [IsFiniteMeasure μ] (d : D) :
    (mapLearner κ μ d).real {two} =
      if μ.real {one} * (κ one).real {d} < μ.real {two} * (κ two).real {d} then 1
      else if μ.real {two} * (κ two).real {d} < μ.real {one} * (κ one).real {d} then 0
      else 2⁻¹ := by
  have h (i j : Language) : μ {i} * κ i {d} < μ {j} * κ j {d} ↔
      μ.real {i} * (κ i).real {d} < μ.real {j} * (κ j).real {d} := by
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    exact (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).symm
  rw [mapLearner_apply, Language.argmax_eq, uniformOn_finset_real_singleton]
  simp only [h]
  by_cases h₁ : μ.real {one} * (κ one).real {d} < μ.real {two} * (κ two).real {d}
  · simp [h₁, lt_asymm h₁]
  by_cases h₂ : μ.real {two} * (κ two).real {d} < μ.real {one} * (κ one).real {d}
  · simp [h₁, h₂]
  · simp [h₁, h₂, univ_eq]

private theorem real_one_add_real_two (μ : Measure Language) [IsProbabilityMeasure μ] :
    μ.real {one} + μ.real {two} = 1 :=
  measureReal_singleton_add_singleton_of_pair μ (by decide) fun c _ ↦ eq_one_or_eq_two c

-- On the two languages, invariance is the balance of the flows between them.
private theorem invariant_iff_real_one (κ : Kernel Language Language) [IsMarkovKernel κ]
    (ν : Measure Language) [IsProbabilityMeasure ν] :
    κ.Invariant ν ↔
      ν.real {one} * (κ one).real {two} = (1 - ν.real {one}) * (κ two).real {one} := by
  have hν := real_one_add_real_two ν
  have h₁ := real_one_add_real_two (κ one)
  have h₂ := real_one_add_real_two (κ two)
  rw [Kernel.invariant_iff_forall_real_singleton]
  simp only [univ_eq, sum_pair (show one ≠ two by decide)]
  refine ⟨fun h ↦ ?_, fun h b ↦ ?_⟩
  · linear_combination ν.real {one} * h₁ + (κ two).real {one} * hν - h one
  · cases b
    · linear_combination ν.real {one} * h₁ + (κ two).real {one} * hν - h
    · linear_combination h + ν.real {two} * h₂ - (κ two).real {one} * hν

/-! #### The two-language model

The learners see one object `x`, drawn from `P` whatever the language, and a speaker's answer to
whether it elicits the utterance. Language `i` elicits the utterance on the objects of `G i`, and
a speaker answers as the language does with probability `1 - ε`. -/

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  (P : Measure X) (G : Language → Set X) [∀ i, DecidablePred (· ∈ G i)] (ε : I)

/-- §3.2: a speaker of language `i` says whether an object elicits the utterance, and answers as
the language does with probability `1 - ε`. -/
noncomputable def answer [Countable X] (i : Language) : Kernel X Bool :=
  Kernel.ofFunOfCountable fun x ↦ Ber(decide (x ∈ G i), !decide (x ∈ G i), σ ε)

/-- Eq. (20): a speaker produces an object drawn from `P` and an answer for it. -/
noncomputable def produce [Countable X] : Kernel Language (X × Bool) :=
  Kernel.ofFunOfCountable fun i ↦ P ⊗ₘ answer G ε i

/-- §4.3: the agreement `s` of the two languages, the mass of the objects that elicit the
utterance in both or in neither. -/
noncomputable abbrev agreement : ℝ := P.real {x | x ∈ G one ↔ x ∈ G two}

variable [Fintype X]

theorem answer_apply (i : Language) (x : X) :
    answer G ε i x = Ber(decide (x ∈ G i), !decide (x ∈ G i), σ ε) := rfl

theorem produce_apply (i : Language) : produce P G ε i = P ⊗ₘ answer G ε i := rfl

variable [IsProbabilityMeasure P]

instance (i : Language) : IsMarkovKernel (answer G ε i) :=
  ⟨fun x ↦ by rw [answer_apply]; infer_instance⟩

instance : IsMarkovKernel (produce P G ε) :=
  ⟨fun i ↦ by rw [produce_apply]; infer_instance⟩

theorem answer_real_singleton (i : Language) (x : X) (y : Bool) :
    (answer G ε i x).real {y} = if y = decide (x ∈ G i) then 1 - (ε : ℝ) else ε := by
  rw [answer_apply]
  by_cases h : x ∈ G i <;> cases y <;> simp [h, coe_symm_eq]

theorem produce_real_singleton (i : Language) (d : X × Bool) :
    (produce P G ε i).real {d} =
      P.real {d.1} * if d.2 = decide (d.1 ∈ G i) then 1 - (ε : ℝ) else ε := by
  rw [produce_apply, Measure.compProd_real_singleton,
    answer_real_singleton]

private theorem ber_real_one (α : I) : Ber(one, two, α).real {one} = α := by simp

private theorem ber_real_two (α : I) : Ber(one, two, α).real {two} = 1 - α := by simp

private theorem ber_one_ne_zero {α : I} (h : 0 < α) : Ber(one, two, α) {one} ≠ 0 := fun h₀ ↦ by
  have := ber_real_one α
  rw [measureReal_def, h₀, ENNReal.toReal_zero] at this
  exact h.ne' (Subtype.ext this.symm)

private theorem ber_two_ne_zero {α : I} (h : α < 1) : Ber(one, two, α) {two} ≠ 0 := fun h₀ ↦ by
  have := ber_real_two α
  rw [measureReal_def, h₀, ENNReal.toReal_zero] at this
  exact h.ne (Subtype.ext (show (α : ℝ) = 1 by linarith))

variable {P G ε}

-- Unless the languages agree nowhere and there is no noise, some datum can come from a speaker
-- of either language.
private theorem exists_produce_ne_zero (hε : ε < 1) (h : 0 < ε ∨ 0 < agreement P G) :
    ∃ d, produce P G ε one {d} ≠ 0 ∧ produce P G ε two {d} ≠ 0 := by
  have hε₁ : (0 : ℝ) < 1 - ε := sub_pos.2 hε
  have key (d : X × Bool) (hd : ∀ i, 0 < (produce P G ε i).real {d}) :
      produce P G ε one {d} ≠ 0 ∧ produce P G ε two {d} ≠ 0 :=
    ⟨fun h₀ ↦ (hd one).ne' (by rw [measureReal_def, h₀]; rfl),
      fun h₀ ↦ (hd two).ne' (by rw [measureReal_def, h₀]; rfl)⟩
  rcases h with h | h
  · obtain ⟨x, hx⟩ := Measure.exists_measure_singleton_ne_zero P
    refine ⟨(x, true), key _ fun i ↦ ?_⟩
    rw [produce_real_singleton]
    exact mul_pos (ENNReal.toReal_pos hx (measure_ne_top _ _)) (by split_ifs <;> assumption)
  · obtain ⟨x, hxS, hx⟩ : ∃ x ∈ {x | x ∈ G one ↔ x ∈ G two}, P {x} ≠ 0 := by
      by_contra! h₀
      exact h.ne' (by
        rw [agreement, measureReal_def, (measure_null_iff_singleton (Set.to_countable _)).2 h₀]
        rfl)
    refine ⟨(x, decide (x ∈ G one)), key _ fun i ↦ ?_⟩
    rw [produce_real_singleton]
    have : decide (x ∈ G one) = decide (x ∈ G i) := by
      cases i
      · rfl
      · exact decide_eq_decide.2 hxS
    simp only [this, ↓reduceIte]
    exact mul_pos (ENNReal.toReal_pos hx (measure_ne_top _ _)) hε₁

/-! #### Sampling from the posterior with two languages -/

private theorem ber_ne_zero {α : I} (hα₀ : 0 < α) (hα₁ : α < 1) (i : Language) :
    Ber(one, two, α) {i} ≠ 0 := by
  cases i
  exacts [ber_one_ne_zero hα₀, ber_two_ne_zero hα₁]

-- Unless the two languages agree nowhere and there is no noise, a shared datum links them.
private theorem reflTransGen_produce (hε : ε < 1) (h : 0 < ε ∨ 0 < agreement P G)
    (i j : Language) :
    Relation.ReflTransGen
      (fun i j ↦ ∃ d, produce P G ε i {d} ≠ 0 ∧ produce P G ε j {d} ≠ 0) i j := by
  obtain ⟨d, hd₁, hd₂⟩ := exists_produce_ne_zero hε h
  cases i <;> cases j
  exacts [.refl, .single ⟨d, hd₁, hd₂⟩, .single ⟨d, hd₂, hd₁⟩, .refl]

/-- §4.3: unless the two languages agree nowhere and there is no noise, the prior is the only
stationary distribution of learners who sample from the posterior. -/
theorem invariant_posterior_comp_produce_iff {α : I} (hα₀ : 0 < α) (hα₁ : α < 1) (hε : ε < 1)
    (h : 0 < ε ∨ 0 < agreement P G) (ν : Measure Language) [IsProbabilityMeasure ν] :
    ((produce P G ε)†Ber(one, two, α) ∘ₖ produce P G ε).Invariant ν ↔ ν = Ber(one, two, α) :=
  invariant_posterior_comp_iff (ber_ne_zero hα₀ hα₁) (reflTransGen_produce hε h) ν

/-- §4.3: unless the two languages agree nowhere and there is no noise, the probability that a
learner who samples from the posterior speaks `L₁` converges to its prior probability from any
start. -/
theorem tendsto_pow_posterior_comp_produce {α : I} (hα₀ : 0 < α) (hα₁ : α < 1) (hε : ε < 1)
    (h : 0 < ε ∨ 0 < agreement P G) (ν : Measure Language) [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦
      ((((produce P G ε)†Ber(one, two, α) ∘ₖ produce P G ε) ^ n) ∘ₘ ν).real {one}) atTop
      (𝓝 α) := by
  have h := tendsto_pow_posterior_comp_real_singleton (ber_ne_zero hα₀ hα₁)
    (reflTransGen_produce hε h) ν one
  rwa [ber_real_one] at h

/-! #### MAP estimation with two languages -/

-- The MAP choices at one object: `b₁` and `b₂` are the answers of the two languages, and the
-- speaker's language is `i`.
private theorem sum_bool_mul_ite {α ε p : ℝ} (hα : 1 / 2 < α) (hε : 0 ≤ ε)
    (hε' : ε < 1 / 2) (hp : 0 ≤ p) (i : Language) (b₁ b₂ : Bool) :
    ∑ y : Bool, (p * if y = (if i = two then b₂ else b₁) then 1 - ε else ε) *
      (if α * (p * if y = b₁ then 1 - ε else ε) < (1 - α) * (p * if y = b₂ then 1 - ε else ε)
        then 1
      else if (1 - α) * (p * if y = b₂ then 1 - ε else ε) < α * (p * if y = b₁ then 1 - ε else ε)
        then 0
      else 2⁻¹) =
      p * if b₁ = b₂ then 0 else (if i = two then 1 - ε else ε) *
        if ε < 1 - α then 1 else if 1 - α < ε then 0 else 2⁻¹ := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have k₁ (u v : ℝ) : α * (p * u) < (1 - α) * (p * v) ↔ α * u < (1 - α) * v := by
    rw [← sub_pos, show (1 - α) * (p * v) - α * (p * u) = p * ((1 - α) * v - α * u) by ring,
      mul_pos_iff_of_pos_left hp, sub_pos]
  have k₂ (u v : ℝ) : (1 - α) * (p * v) < α * (p * u) ↔ (1 - α) * v < α * u := by
    rw [← sub_pos, show α * (p * u) - (1 - α) * (p * v) = p * (α * u - (1 - α) * v) by ring,
      mul_pos_iff_of_pos_left hp, sub_pos]
  have f₁ : (1 - α) * ε < α * (1 - ε) := by linarith
  have f₂ : α * ε < (1 - α) * (1 - ε) ↔ ε < 1 - α := by constructor <;> intro h <;> linarith
  have f₃ : (1 - α) * (1 - ε) < α * ε ↔ 1 - α < ε := by constructor <;> intro h <;> linarith
  have f₄ : (1 - α) * (1 - ε) < α * (1 - ε) := by nlinarith
  have f₅ : ¬ α * ε < (1 - α) * ε := not_lt.2 (by nlinarith)
  have f₇ : α * ε ≤ (1 - α) * ε ↔ ε = 0 :=
    ⟨fun h ↦ le_antisymm (le_of_not_gt fun h' ↦ absurd
      (mul_pos (by linarith : 0 < 2 * α - 1) h') (by linarith)) hε, fun h ↦ by simp [h]⟩
  simp only [k₁, k₂]
  cases i <;> cases b₁ <;> cases b₂ <;>
    simp +contextual [f₁, f₁.not_gt, f₂, f₃, f₄, f₄.not_gt, f₅, f₇, mul_assoc]

private theorem sum_mul_ite_agree (a b : ℝ) :
    ∑ x : X, P.real {x} * (if decide (x ∈ G one) = decide (x ∈ G two) then a else b) =
      agreement P G * a + (1 - agreement P G) * b := by
  simp only [decide_eq_decide, mul_ite, sum_ite, ← sum_mul, sum_measureReal_singleton]
  rw [agreement, ← probReal_compl_eq_one_sub .of_discrete, coe_filter, coe_filter]
  simp [Set.compl_ofPred]

-- Table 1, the transitions in all three rows: the MAP chain reaches `L₂` only from a datum on
-- which the languages disagree and which `L₂` fits, and then by the comparison of `ε` with
-- `1 - α`.
theorem mapLearner_comp_produce_real_two {α : I} (hα : 1 / 2 < (α : ℝ)) (hε : (ε : ℝ) < 1 / 2)
    (i : Language) :
    ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) i).real {two} =
      (1 - agreement P G) * ((if i = two then 1 - (ε : ℝ) else ε) *
        if (ε : ℝ) < 1 - α then 1 else if 1 - (α : ℝ) < ε then 0 else 2⁻¹) := by
  rw [Kernel.comp_real_singleton]
  simp_rw [mapLearner_real_two, produce_real_singleton, ber_real_one, ber_real_two,
    Fintype.sum_prod_type]
  have key (x : X) := sum_bool_mul_ite hα ε.2.1 hε (measureReal_nonneg (μ := P) (s := {x}))
    i (decide (x ∈ G one)) (decide (x ∈ G two))
  cases i
  · simp only [reduceCtorEq, ↓reduceIte] at key ⊢
    rw [sum_congr rfl fun x _ ↦ key x, sum_mul_ite_agree]
    ring
  · simp only [↓reduceIte] at key ⊢
    rw [sum_congr rfl fun x _ ↦ key x, sum_mul_ite_agree]
    ring

-- Table 1, `ε < 1 - α`: `q₂₁ = (1 - s) ε`.
theorem mapLearner_comp_produce_real_one_two {α : I} (hα : 1 / 2 < (α : ℝ))
    (hαε : (ε : ℝ) < 1 - α) :
    ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) one).real {two} =
      (1 - agreement P G) * ε := by
  rw [mapLearner_comp_produce_real_two hα (by linarith)]
  simp [hαε]

-- Table 1, `ε < 1 - α`: `q₁₂ = s + (1 - s) ε`.
theorem mapLearner_comp_produce_real_two_one {α : I} (hα : 1 / 2 < (α : ℝ))
    (hαε : (ε : ℝ) < 1 - α) :
    ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) two).real {one} =
      agreement P G + (1 - agreement P G) * ε := by
  have h := mapLearner_comp_produce_real_two (P := P) (G := G) (ε := ε) hα (by linarith) two
  simp only [↓reduceIte, hαε] at h
  linarith [real_one_add_real_two
    ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) two)]

omit [MeasurableSingletonClass X] [∀ i, DecidablePred (· ∈ G i)] [Fintype X] in
private theorem pos_of_or (h : 0 < ε ∨ 0 < agreement P G) (hε : (ε : ℝ) < 1 / 2) :
    0 < agreement P G + (1 - agreement P G) * ε ∧
      0 < agreement P G + 2 * (1 - agreement P G) * ε := by
  have h₀ : 0 ≤ agreement P G := measureReal_nonneg
  have h₁ : agreement P G ≤ 1 := measureReal_le_one
  have hε₀ : (0 : ℝ) ≤ ε := ε.2.1
  rcases h with h | h
  · have : (0 : ℝ) < ε := h
    constructor <;> nlinarith [mul_nonneg h₀ (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]
  · constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h₁) hε₀]

/-- Table 1, `ε < 1 - α`: unless the languages agree nowhere and there is no noise, MAP learners
have exactly one stationary distribution. It gives `L₁` probability
`(s + (1 - s) ε) / (s + 2 (1 - s) ε)`, which does not depend on the prior `α`. -/
theorem invariant_mapLearner_comp_produce_iff {α : I} (hα : 1 / 2 < (α : ℝ))
    (hαε : (ε : ℝ) < 1 - α) (h : 0 < ε ∨ 0 < agreement P G) (ν : Measure Language)
    [IsProbabilityMeasure ν] :
    (mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε).Invariant ν ↔
      ν.real {one} = (agreement P G + (1 - agreement P G) * ε) /
        (agreement P G + 2 * (1 - agreement P G) * ε) := by
  rw [invariant_iff_real_one, mapLearner_comp_produce_real_one_two hα hαε,
    mapLearner_comp_produce_real_two_one hα hαε, eq_div_iff (pos_of_or h (by linarith)).2.ne']
  constructor <;> intro h' <;> linarith

-- Table 1, `ε < 1 - α`: the total distance of the chain from a stationary distribution shrinks
-- by `λ₂ = (1 - s) (1 - 2 ε)` at each generation.
theorem sum_abs_pow_mapLearner_comp_produce_sub_le {α : I} (hα : 1 / 2 < (α : ℝ))
    (hαε : (ε : ℝ) < 1 - α) {μ : Measure Language} [IsProbabilityMeasure μ]
    (hμ : (mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε).Invariant μ)
    (ν : Measure Language) [IsProbabilityMeasure ν] (n : ℕ) :
    ∑ i, |(((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) ^ n) ∘ₘ ν).real {i} -
        μ.real {i}| ≤
      ((1 - agreement P G) * (1 - 2 * ε)) ^ n * ∑ i, |ν.real {i} - μ.real {i}| := by
  have h₁ : agreement P G ≤ 1 := measureReal_le_one
  have hnn := mul_nonneg (sub_nonneg.2 h₁) (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)
  have q₂₁ := mapLearner_comp_produce_real_one_two (P := P) (G := G) hα hαε
  have q₁₂ := mapLearner_comp_produce_real_two_one (P := P) (G := G) hα hαε
  have q₁₁ := real_one_add_real_two
    ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) one)
  have q₂₂ := real_one_add_real_two
    ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) two)
  have hm : ∀ a b, (if b = one then agreement P G + (1 - agreement P G) * ε
      else (1 - agreement P G) * ε) ≤
        ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) a).real {b} := by
    rintro (_ | _) (_ | _) <;> simp only [reduceCtorEq, ↓reduceIte] <;> linarith
  have h := hμ.sum_abs_pow_comp_real_singleton_sub_le ν hm n
  rwa [show (1 : ℝ) - ∑ b : Language, (if b = one then agreement P G + (1 - agreement P G) * ε
      else (1 - agreement P G) * ε) = (1 - agreement P G) * (1 - 2 * ε) by
    simp only [univ_eq, sum_pair (show one ≠ two by decide), reduceCtorEq, ↓reduceIte]
    ring] at h

/-- Table 1, `ε < 1 - α`: the MAP chain on two languages converges from any start to its
stationary probability of `L₁`, which does not involve the prior. -/
theorem tendsto_pow_mapLearner_comp_produce {α : I} (hα : 1 / 2 < (α : ℝ))
    (hαε : (ε : ℝ) < 1 - α) (h : 0 < ε ∨ 0 < agreement P G) (ν : Measure Language)
    [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦
      (((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) ^ n) ∘ₘ ν).real {one})
      atTop (𝓝 ((agreement P G + (1 - agreement P G) * ε) /
        (agreement P G + 2 * (1 - agreement P G) * ε))) := by
  have h₀ : 0 ≤ agreement P G := measureReal_nonneg
  have h₁ : agreement P G ≤ 1 := measureReal_le_one
  have hε₀ : (0 : ℝ) ≤ ε := ε.2.1
  have q₂₁ := mapLearner_comp_produce_real_one_two (P := P) (G := G) hα hαε
  have q₁₂ := mapLearner_comp_produce_real_two_one (P := P) (G := G) hα hαε
  have q₁₁ := real_one_add_real_two
    ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) one)
  have hb : ∀ i, (mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) i {one} ≠ 0 := by
    have key (i : Language)
        (hi : 0 < ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) i).real {one}) :
        (mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) i {one} ≠ 0 :=
      fun h₀ ↦ hi.ne' (by rw [measureReal_def, h₀]; rfl)
    rintro (_ | _)
    · exact key _ (by nlinarith [mul_nonneg (sub_nonneg.2 h₁) hε₀])
    · exact key _ (by rw [q₁₂]; exact (pos_of_or h (by linarith)).1)
  obtain ⟨μ, hμp, hμ⟩ := Kernel.exists_isProbabilityMeasure_invariant
    (mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε)
  rw [← (invariant_mapLearner_comp_produce_iff hα hαε h μ).1 hμ]
  exact hμ.tendsto_pow_comp_real_singleton_of_forall_ne_zero ν hb one

-- Table 1, `ε = 1 - α`: a datum that fits `L₂` alone ties, and the stationary probability of
-- `L₁` is `(s + (1 - s) (1 + ε) / 2) / (s + (1 - s) (1 + 2 ε) / 2)`.
theorem invariant_mapLearner_comp_produce_iff_of_eq {α : I} (hα : 1 / 2 < (α : ℝ))
    (hαε : (ε : ℝ) = 1 - α) (ν : Measure Language) [IsProbabilityMeasure ν] :
    (mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε).Invariant ν ↔
      ν.real {one} = (agreement P G + (1 - agreement P G) * (1 + ε) / 2) /
        (agreement P G + (1 - agreement P G) * (1 + 2 * ε) / 2) := by
  have h₀ : 0 ≤ agreement P G := measureReal_nonneg
  have h₁ : agreement P G ≤ 1 := measureReal_le_one
  have hε₀ : (0 : ℝ) ≤ ε := ε.2.1
  have q₂₁ := mapLearner_comp_produce_real_two (P := P) (G := G) (ε := ε) hα (by linarith) one
  have q₂₂ := mapLearner_comp_produce_real_two (P := P) (G := G) (ε := ε) hα (by linarith) two
  simp only [reduceCtorEq, ↓reduceIte, hαε.not_lt, hαε.not_gt] at q₂₁ q₂₂
  have q₁₂ : ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) two).real {one} =
      agreement P G + (1 - agreement P G) * (1 + ε) / 2 := by
    linarith [real_one_add_real_two
      ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) two)]
  rw [invariant_iff_real_one, q₁₂, q₂₁,
    eq_div_iff (by nlinarith [mul_nonneg (sub_nonneg.2 h₁) hε₀] :
      agreement P G + (1 - agreement P G) * (1 + 2 * ε) / 2 ≠ 0)]
  constructor <;> intro h' <;> linarith

/-- Table 1, `ε > 1 - α`: when the noise exceeds the prior of `L₂`, MAP learners always choose
`L₁`, which is then their only stationary distribution. -/
theorem invariant_mapLearner_comp_produce_iff_of_lt {α : I} (hα : 1 / 2 < (α : ℝ))
    (hαε : 1 - (α : ℝ) < ε) (hε : (ε : ℝ) < 1 / 2) (ν : Measure Language)
    [IsProbabilityMeasure ν] :
    (mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε).Invariant ν ↔
      ν = Measure.dirac one := by
  have q₂₁ := mapLearner_comp_produce_real_two (P := P) (G := G) hα hε one
  have q₂₂ := mapLearner_comp_produce_real_two (P := P) (G := G) hα hε two
  simp only [hαε, hαε.not_gt, ↓reduceIte, mul_zero] at q₂₁ q₂₂
  have q₁₂ : ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) two).real {one} =
      1 := by
    linarith [real_one_add_real_two
      ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε) two)]
  rw [invariant_iff_real_one, q₁₂, q₂₁, mul_zero, mul_one, eq_comm, sub_eq_zero, eq_comm]
  exact ⟨fun h ↦ Measure.ext_of_measureReal_singleton_of_pair (by decide) eq_one_or_eq_two
    (by simpa using h), fun h ↦ by simp [h]⟩

/-- When the languages agree on no object, sampling learners keep the prior `α`, while MAP
learners with `ε < 1 - α` spread over both languages evenly, whatever the bias toward `L₁`. -/
example {α : I} (hα : 1 / 2 < (α : ℝ)) (hαε : (ε : ℝ) < 1 - α) (hε : 0 < ε)
    (hG : ∀ x, x ∈ G one ↔ x ∉ G two) (ν : Measure Language) [IsProbabilityMeasure ν] :
    (((produce P G ε)†Ber(one, two, α) ∘ₖ produce P G ε).Invariant ν ↔ ν.real {one} = α) ∧
      ((mapLearner (produce P G ε) Ber(one, two, α) ∘ₖ produce P G ε).Invariant ν ↔
        ν.real {one} = 1 / 2) := by
  have hs : agreement P G = 0 := by
    rw [agreement, show {x | x ∈ G one ↔ x ∈ G two} = ∅ by ext x; simp [hG x]]
    simp
  have hε₀ : (0 : ℝ) < ε := hε
  have hα₁ : α < 1 := by
    have : (α : ℝ) < 1 := by linarith
    exact_mod_cast this
  have hε₁ : ε < 1 := by
    have : (ε : ℝ) < 1 := by linarith
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · rw [invariant_posterior_comp_produce_iff (by
      have : (0 : ℝ) < α := by linarith
      exact_mod_cast this) hα₁ hε₁ (.inl hε)]
    exact ⟨fun h ↦ by rw [h, ber_real_one], fun h ↦
      Measure.ext_of_measureReal_singleton_of_pair (by decide) eq_one_or_eq_two
        (by rw [h, ber_real_one])⟩
  · rw [invariant_mapLearner_comp_produce_iff hα hαε (.inl hε), hs]
    have : (0 + (1 - 0) * (ε : ℝ)) / (0 + 2 * (1 - 0) * ε) = 1 / 2 := by
      field_simp
      ring
    rw [this]

/-- One object, which `L₁` names and `L₂` does not, with prior `3/5` on `L₁`. At noise `1/20` MAP
learners are stationary exactly at probability `1/2` for `L₁`; at noise `9/20`, above the prior
`2/5` of `L₂`, exactly at `L₁` alone. -/
example (ν : Measure Language) [IsProbabilityMeasure ν] :
    ((mapLearner (produce (Measure.dirac ()) (fun i ↦ {_x : Unit | i = one}) ⟨1 / 20, by norm_num,
        by norm_num⟩) Ber(one, two, ⟨3 / 5, by norm_num, by norm_num⟩) ∘ₖ
      produce (Measure.dirac ()) (fun i ↦ {_x : Unit | i = one}) ⟨1 / 20, by norm_num,
        by norm_num⟩).Invariant ν ↔ ν.real {one} = 1 / 2) ∧
    ((mapLearner (produce (Measure.dirac ()) (fun i ↦ {_x : Unit | i = one}) ⟨9 / 20, by norm_num,
        by norm_num⟩) Ber(one, two, ⟨3 / 5, by norm_num, by norm_num⟩) ∘ₖ
      produce (Measure.dirac ()) (fun i ↦ {_x : Unit | i = one}) ⟨9 / 20, by norm_num,
        by norm_num⟩).Invariant ν ↔ ν = Measure.dirac one) := by
  have hs : agreement (Measure.dirac ()) (fun i ↦ {_x : Unit | i = one}) = 0 := by simp [agreement]
  refine ⟨?_, invariant_mapLearner_comp_produce_iff_of_lt (by norm_num) (by norm_num)
    (by norm_num) ν⟩
  rw [invariant_mapLearner_comp_produce_iff (by norm_num) (by norm_num)
    (.inl (Subtype.mk_lt_mk.2 (by norm_num))), hs]
  norm_num

end GriffithsKalish2007
