module

public import Studies.CremersWilcoxSpector2023
public import Linglib.Logic.Aristotelian.Triangle
public import Linglib.Logic.Trivalent.Deployment
public import Linglib.Logic.Propositional.Trivalent
public import Linglib.Semantics.Exhaustification.Presuppositional
public import Linglib.Semantics.Presupposition.Context
public import Linglib.Semantics.Composition.PredicateAbstraction
public import Linglib.Semantics.Composition.Sorts
public import Linglib.Semantics.Composition.Interpret
public import Linglib.Semantics.Composition.Rules
public import Linglib.Data.Examples.Spector2025
public import Linglib.Semantics.Composition.Interpret
public import Linglib.Pragmatics.RSA.Maximin

/-!
# Spector (2025): Supervaluationist RSA

Spector argues against reading exhaustification as presuppositional, Bassi, Del Pinal and
Sauerland's trivalent `pex` under Strong Kleene projection with Doron and Wehbe's
Post-Accommodation Informativity. In the marbles context of (11), where the marbles are expected
to behave alike, *some of the marbles sank* passes that constraint yet is odd, while *some but not
all of the marbles sank* is fine. He replaces `pex` by a bivalent exhaustivity operator and lets
every sentence be underspecified between a parse with the operator and one without. A speaker who
is maximally averse to the risk of being misread values a message at a world by its least utility
over its parses, the log of the literal listener's probability of the world less the message's
cost (the MaxiMin rule (28)), and chooses by a softmax of that value.

The parse of a scalar item with the operator is the K3 reading of its `pex` meaning and the parse
without it the LP reading, and Strong Kleene logic is supervaluation over these readings, each
occurrence read at its own standard. So the model is the MaxiMin speaker over the two readings of
a trivalent meaning. She uses a message exactly where it is true, its K3 reading, and she ranks the
messages true at a world by the surprisal of their LP reading less the cost, the LP reading being
the weaker, whatever the world and the rationality. Silence beats a message whose LP reading is
too probable, and where some but not all is improbable *some but not all* beats *some* and *not
all*.

## Implementation notes

* The speaker is `RSA.maximinSpeaker` against the literal listeners of the parses, taken as one
  listener on pairs of a parse and a world, entertaining every parse of her world; her weight is
  the least literal-listener mass over the parses, to the power of the rationality, times the cost
  weight (`speaker_eq_ofWeights`). The speaker takes any finite family of parses; the model's
  parses are the readings of the `pex` meaning at the two designation standards.
* The worlds are the vertices of the triangle of opposition, no marble, some but not all, or all of
  them sank, and the literal meanings of the quantifiers are corners of the square. *Some* is
  exhaustified against *all* and *not all* against *no*; the other messages have no other
  alternatives.
* Priors, rationality and costs are arguments, of which the paper's tables are instances.

## TODO

* Under a downward-entailing operator the least informative parse reads the item with the
  operator ((22), (25)): the weakest bivalent variant of a sentence reads each occurrence by its
  polarity. The Magri effects (18) and (26) fit a three-world model of *no*, *one* and *several*
  pets or hats; (17) needs a quantifier, and the gradience of (29) a model with degrees.
* Footnote 12 also says that the expected-utility speaker makes the other predictions less robust:
  she ranks by a geometric mean of the parses' probabilities, which depends on the prior over the
  parses (`speaker_eq_maximinSpeaker`: the MaxiMin speaker does not).
* The contrast of (11a) with *only some*, (11c), and the QUD-sensitive refinement of §8.

## References

* [spector-2025]
* [spector-2017]
* [cremers-wilcox-spector-2023]
* [bassi-delpinal-sauerland-2021]
* [doron-wehbe-2022]
* [wehbe-doron-2025]
* [degen-etal-2015]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory RSA Exhaustification Presupposition
open scoped ENNReal

namespace Spector2025

/-! ### Readings of a trivalent meaning -/

section Readings

variable {W U : Type*}

/-- The reading of a trivalent meaning at a designation standard: where a message is true, at K3,
or not false, at LP. -/
def readings (m : U → W → Trivalent) (d : Trivalent.Designation) (σ : U) : Set W :=
  {w | d.threshold ≤ m σ w}

instance (m : U → W → Trivalent) (d : Trivalent.Designation) (σ : U) :
    DecidablePred (· ∈ readings m d σ) :=
  fun w ↦ inferInstanceAs (Decidable (d.threshold ≤ m σ w))

variable {m : U → W → Trivalent} {w : W} {σ : U}

theorem forall_mem_readings_iff : (∀ d, w ∈ readings m d σ) ↔ m σ w = .true := by
  cases h : m σ w <;> simp only [readings, Set.mem_ofPred_eq, h] <;> decide

theorem readings_lp : readings m .lp σ = {w | m σ w ≠ .false} := by
  ext; simp [readings]

theorem readings_k3_subset_lp : readings m .k3 σ ⊆ readings m .lp σ := fun _ h ↦
  (show Trivalent.Designation.lp.threshold ≤ Trivalent.Designation.k3.threshold by decide).trans h

/-- The trivalent `pex` of [bassi-delpinal-sauerland-2021] with every alternative relevant is true
where the exhaustified prejacent is true and false where the prejacent is false. -/
noncomputable def pex (ALT : Set (Set W)) (φ : Set W) : W → Trivalent :=
  Trivalent.ofIcc (exhᴵᴱ ALT φ) φ

theorem pex_eq_true_iff {ALT : Set (Set W)} {φ : Set W} :
    pex ALT φ w = .true ↔ w ∈ exhᴵᴱ ALT φ :=
  Trivalent.ofIcc_eq_true_iff

theorem pex_eq_false_iff {ALT : Set (Set W)} {φ : Set W} : pex ALT φ w = .false ↔ w ∉ φ :=
  Trivalent.ofIcc_eq_false_iff (exhIE_subset _ _)

variable {ALT : U → Set (Set W)} {lit : U → Set W}

theorem readings_pex_k3 :
    readings (fun σ ↦ pex (ALT σ) (lit σ)) .k3 σ = exhᴵᴱ (ALT σ) (lit σ) := by
  have h1 (a : Trivalent) : .true ≤ a ↔ a = .true := by cases a <;> decide
  ext; simp [readings, h1, pex_eq_true_iff]

theorem readings_pex_lp :
    readings (fun σ ↦ pex (ALT σ) (lit σ)) .lp σ = lit σ := by
  ext; simp [readings, pex_eq_false_iff]

/-- A sentence whose scalar items are read by `pex` is true by Strong Kleene exactly where each of
its bivalent variants is true, the variant reading each item at its own standard, by its parse with
the operator at K3 (`readings_pex_k3`) and without it at LP (`readings_pex_lp`) (§5)
((21), (24)). -/
theorem eval_strongKleene_pex_eq_true_iff [DecidableEq U]
    (φ : Propositional.Formula Propositional.Connective U) :
    Propositional.Formula.eval .strongKleene (fun σ ↦ pex (ALT σ) (lit σ) w) φ = .true ↔
      ∀ ψ ∈ φ.bivalentVariants, Propositional.Formula.evalBool (fun x ↦
        decide (w ∈ readings (fun σ ↦ pex (ALT σ) (lit σ)) x.2 x.1)) ψ = true := by
  rw [Propositional.Formula.eval_strongKleene_eq_supervaluation,
    Trivalent.supervaluation_eq_true_iff]
  rfl

end Readings

/-! ### Quantifiers (§5)

Spector says that Truth on all parses extends to quantifiers. A parse resolves each occurrence of
a word before interpretation, so a raised quantifier's parses read its scalar predicate at one
standard for every entity it ranges over. Strong Kleene reads each entity at a standard of its
own. The two agree under a monotone or antitone quantifier and come apart under *exactly two*. -/

section Quantifiers

open Interpreter PhraseStructure
open Trivalent (Designation)

/-- The words of a sentence whose quantifier is raised over a scalar predicate. -/
inductive QWord
  | quant
  | scalar
  deriving DecidableEq

variable {E : Type} (Q : (E → Prop) → Prop) (p : E → Trivalent)

/-- The domains of the model: the entities `E`. -/
abbrev domains (E : Type) : Domains := { entity := E }

/-- The quantifier, and the trivalent scalar predicate read at either standard. -/
def lexicon : QWord → Set (Σ a : Ty Base, a.Dom (domains E).Dom)
  | .quant => {⟨(Ty.e ⇒ .t) ⇒ .t, Q⟩}
  | .scalar => Set.range fun d : Designation ↦ ⟨Ty.e ⇒ .t, fun x ↦ d.threshold ≤ p x⟩

/-- The quantifier raised over the scalar predicate, `[Q [λ₁ [t₁ scalar]]]`. -/
def raised : Tree Unit QWord := .bin (.leaf .quant) (.binder 1 (.bin (.tr 1) (.leaf .scalar)))

/-- The parses of a sentence: its truth values, by Functional Application and abstraction, when
each occurrence of a word is resolved to one of its readings. -/
def parses (g : ℕ → E) (t : Tree Unit QWord) : Set Prop :=
  {b | ∃ f : (ℕ → E) → Prop, (⟨.t, f⟩ : Σ a : Ty Base, (ℕ → E) → a.Dom (domains E).Dom) ∈
    t.interpretations application (domains E).Dom (fun _ ↦ Ty.e) (fun x _ ↦ x) (lexicon Q p) ∧
      f g = b}

/-- The values of the raised sentence with each entity read at a standard of its own. -/
def entitywise : Set Prop := Set.range fun c : E → Designation ↦ Q fun x ↦ (c x).threshold ≤ p x

theorem parses_raised (g : ℕ → E) :
    parses Q p g raised = Set.range fun d : Designation ↦ Q fun x ↦ d.threshold ≤ p x := by
  ext b
  simp only [parses, raised, Tree.mem_interpretations_phrase_binary,
    Tree.mem_interpretations_bind, Tree.interpretations_terminal, Tree.interpretations_trace,
    lexicon, Set.mem_ofPred_eq, Set.mem_range, Set.mem_image, Set.mem_singleton_iff,
    exists_exists_eq_and, exists_eq_left]
  constructor
  · rintro ⟨f, ⟨_, rfl, _, ⟨_, ⟨d, u, m, rfl⟩, rfl⟩, u', m', h⟩, rfl⟩
    cases m
    cases m'
    cases h
    exact ⟨d, rfl⟩
  · rintro ⟨d, rfl⟩
    exact ⟨_, ⟨_, rfl, _, ⟨_, ⟨d, _, .ba, rfl⟩, rfl⟩, _, .fa, rfl⟩, rfl⟩

/-- Under the universal, reading each entity at a standard of its own is the Strong Kleene
universal. -/
example [Fintype E] [DecidableEq E] :
    Trivalent.supervaluationOn (entitywise (fun P ↦ ∀ x, P x) p) id = Trivalent.forallStrong p := by
  rw [entitywise, ← Set.image_univ, Trivalent.supervaluationOn_image, Function.id_comp,
    ← Finset.coe_univ, Trivalent.supervaluationOn_coe_finset,
    Trivalent.forallStrong_eq_supervaluation]

variable {Q}

/-- Under a raised monotone quantifier, truth on all parses is the Strong Kleene value. -/
theorem supervaluationOn_parses_eq_of_monotone (hQ : Monotone Q) (g : ℕ → E) :
    Trivalent.supervaluationOn (parses Q p g raised) id =
      Trivalent.supervaluationOn (entitywise Q p) id := by
  rw [parses_raised, entitywise, ← Set.image_univ, ← Set.image_univ,
    Trivalent.supervaluationOn_image, Trivalent.supervaluationOn_image]
  exact (Trivalent.supervaluationOn_pi_eq_const_of_monotone p hQ).symm

theorem supervaluationOn_parses_eq_of_antitone (hQ : Antitone Q) (g : ℕ → E) :
    Trivalent.supervaluationOn (parses Q p g raised) id =
      Trivalent.supervaluationOn (entitywise Q p) id := by
  rw [parses_raised, entitywise, ← Set.image_univ, ← Set.image_univ,
    Trivalent.supervaluationOn_image, Trivalent.supervaluationOn_image]
  exact (Trivalent.supervaluationOn_pi_eq_const_of_antitone p hQ).symm

end Quantifiers

/-! ### The MaxiMin speaker (§6) -/

local instance : MeasurableSpace Trivalent.Designation := ⊤
local instance : DiscreteMeasurableSpace Trivalent.Designation := ⟨fun _ ↦ trivial⟩

section Speaker

variable {W U ι : Type*} [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W] [Fintype U]
  [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι]

/-- The MaxiMin speaker (28) addresses the literal listeners of the parses and entertains every
parse at the world she is in. -/
noncomputable def speaker (μ : Measure W) (α : ℝ) (C : U → ℝ) (parse : ι → U → Set W) :
    Kernel W U :=
  maximinSpeaker α C (parseListener fun i ↦ literalListener μ (parse i))
    fun w ↦ Measure.count.prod (Measure.dirac w)

instance (μ : Measure W) (α : ℝ) (C : U → ℝ) (parse : ι → U → Set W) :
    IsFiniteKernel (speaker μ α C parse) :=
  inferInstanceAs (IsFiniteKernel (maximinSpeaker _ _ _ _))

variable {μ : Measure W} {α : ℝ} {C : U → ℝ} {parse : ι → U → Set W} {w : W} {σ τ : U}

-- (28)
theorem speaker_eq_ofWeights : speaker μ α C parse = Kernel.ofWeights fun w σ ↦
    (⨅ i, literalListener μ (parse i) σ {w}) ^ α * ENNReal.ofReal (Real.exp (-(α * C σ))) := by
  simp [speaker, maximinSpeaker_eq_ofWeights, essInf_prod_dirac_parseListener]

omit [Fintype ι] in
theorem speaker_eq_maximinSpeaker (ν : Measure ι) (hν : ∀ i, ν {i} ≠ 0) :
    speaker μ α C parse = maximinSpeaker α C (parseListener fun i ↦ literalListener μ (parse i))
      fun w ↦ ν.prod (Measure.dirac w) := by
  have h : ae (Measure.count : Measure ι) = ae ν := by
    rw [ae_eq_top.2 hν, ae_eq_top.2 (by simp)]
  exact Kernel.ext fun w ↦ maximinSpeaker_congr_belief <| le_antisymm
    (Measure.AbsolutelyContinuous.prod h.le.absolutelyContinuous_of_ae .rfl).ae_le
    (Measure.AbsolutelyContinuous.prod h.ge.absolutelyContinuous_of_ae .rfl).ae_le

variable [IsFiniteMeasure μ]

theorem speaker_apply_singleton_eq_zero (hα : 0 < α) {i : ι} (h : w ∉ parse i σ) :
    speaker μ α C parse w {σ} = 0 := by
  have : Nonempty ι := ⟨i⟩
  rw [speaker, maximinSpeaker_parseListener_apply_singleton_eq_zero_iff _ hα]
  exact ⟨i, by simp, not_not.1 fun hL ↦
    h ((literalListener_apply_singleton_ne_zero_iff μ (parse i) σ w).1 hL).1⟩

variable [Nonempty ι]

theorem speaker_apply_singleton_ne_zero_iff (hα : 0 < α) (hw : μ {w} ≠ 0) :
    speaker μ α C parse w {σ} ≠ 0 ↔ ∀ i, w ∈ parse i σ := by
  rw [speaker, ne_eq, maximinSpeaker_parseListener_apply_singleton_eq_zero_iff _ hα]
  simp only [Measure.count_singleton, ne_eq, one_ne_zero, not_false_eq_true, true_and, not_exists]
  exact forall_congr' fun i ↦ by
    rw [← ne_eq, literalListener_apply_singleton_ne_zero_iff, and_iff_left hw]

theorem listener_apply_singleton_ne_zero_iff_forall_mem (hα : 0 < α) :
    listener μ (speaker μ α C parse) σ {w} ≠ 0 ↔ μ {w} ≠ 0 ∧ ∀ i, w ∈ parse i σ := by
  rw [RSA.listener_apply_singleton_ne_zero_iff]
  exact and_congr_right fun hw ↦ speaker_apply_singleton_ne_zero_iff hα hw

omit [Fintype W] [DiscreteMeasurableSpace W] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [IsFiniteMeasure μ] in
private theorem weight_ne_top (hα : 0 ≤ α) (w : W) (σ : U) :
    (⨅ i, literalListener μ (parse i) σ {w}) ^ α * ENNReal.ofReal (Real.exp (-(α * C σ))) ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα
    (ne_top_of_le_ne_top (measure_ne_top _ _) (iInf_le _ (Classical.arbitrary ι))))
    ENNReal.ofReal_ne_top

omit [Fintype W] [DiscreteMeasurableSpace W] [Fintype U] [MeasurableSpace U]
  [MeasurableSingletonClass U] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem toReal_iSup_pos (hw : μ {w} ≠ 0) (h : ∀ i, w ∈ parse i σ) :
    0 < (⨆ i, μ (parse i σ)).toReal :=
  ENNReal.toReal_pos ((pos_iff_ne_zero.2 hw).trans_le ((measure_mono (Set.singleton_subset_iff.2
    (h (Classical.arbitrary ι)))).trans (le_iSup (fun i ↦ μ (parse i σ)) _))).ne'
    (ne_top_of_le_ne_top (measure_ne_top μ Set.univ)
      (iSup_le fun _ ↦ measure_mono (Set.subset_univ _)))

omit [Fintype W] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem weight_toReal (hw : μ {w} ≠ 0) (h : ∀ i, w ∈ parse i σ) :
    ((⨅ i, literalListener μ (parse i) σ {w}) ^ α *
        ENNReal.ofReal (Real.exp (-(α * C σ)))).toReal =
      Real.exp (α * (Real.log (μ.real {w}) - Real.log (⨆ i, μ (parse i σ)).toReal - C σ)) := by
  have hM := toReal_iSup_pos hw h
  have hμw : 0 < μ.real {w} := ENNReal.toReal_pos hw (measure_ne_top _ _)
  rw [iInf_congr fun i ↦ literalListener_apply_singleton μ (parse i) (h i),
    ← ENNReal.iInf_mul fun h ↦ absurd h (measure_ne_top _ _), ← ENNReal.inv_iSup,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def,
    Real.rpow_def_of_pos (mul_pos (inv_pos.2 hM) hμw), ← Real.exp_add,
    Real.log_mul (inv_pos.2 hM).ne' hμw.ne', Real.log_inv]
  ring_nf

theorem speaker_real_lt_iff (hα : 0 < α) (hw : μ {w} ≠ 0) (hσ : ∀ i, w ∈ parse i σ)
    (hτ : ∀ i, w ∈ parse i τ) :
    (speaker μ α C parse w).real {σ} < (speaker μ α C parse w).real {τ} ↔
      -Real.log (⨆ i, μ (parse i σ)).toReal - C σ <
        -Real.log (⨆ i, μ (parse i τ)).toReal - C τ := by
  rw [speaker, maximinSpeaker_real_singleton_lt_iff
    (b := fun w ↦ Measure.count.prod (Measure.dirac w)) hα.le]
  simp only [essInf_prod_dirac_parseListener, essInf_count]
  rw [← ENNReal.toReal_lt_toReal (weight_ne_top hα.le w _) (weight_ne_top hα.le w _),
    weight_toReal hw hσ, weight_toReal hw hτ, Real.exp_lt_exp, mul_lt_mul_iff_of_pos_left hα]
  constructor <;> intro h <;> linarith

-- §6
theorem speaker_real_lt_null_iff [IsProbabilityMeasure μ] {ν : U} (hν : ∀ i, parse i ν = .univ)
    (hCν : C ν = 0) (hα : 0 < α) (hw : μ {w} ≠ 0) (hσ : ∀ i, w ∈ parse i σ) :
    (speaker μ α C parse w).real {σ} < (speaker μ α C parse w).real {ν} ↔
      Real.exp (-C σ) < (⨆ i, μ (parse i σ)).toReal := by
  rw [speaker_real_lt_iff hα hw hσ fun i ↦ by rw [hν]; trivial]
  simp only [hν, measure_univ, iSup_const, ENNReal.toReal_one, Real.log_one, hCν, neg_zero,
    sub_zero]
  rw [← Real.lt_log_iff_exp_lt (toReal_iSup_pos hw hσ)]
  constructor <;> intro h <;> linarith

omit [IsFiniteMeasure μ] in
-- footnote 12 [spector-2017] [cremers-wilcox-spector-2023]
theorem speaker_apply_singleton_eq_zero_iff_speaker (ν : Measure ι) [IsFiniteMeasure ν]
    (hν : ∀ i, ν {i} ≠ 0) (hα : 0 < α) :
    speaker μ α C parse w {σ} = 0 ↔ RSA.speaker α C (parseListener fun i ↦
      literalListener μ (parse i)) (fun w ↦ ν.prod (Measure.dirac w)) w {σ} = 0 := by
  rw [speaker_parseListener_apply_singleton_eq_zero_iff _ hα, speaker,
    maximinSpeaker_parseListener_apply_singleton_eq_zero_iff _ hα]
  simp [hν]

/-! #### The readings of a trivalent meaning as the parses -/

variable {m : U → W → Trivalent}

theorem speaker_readings_ne_zero_iff (hα : 0 < α) (hw : μ {w} ≠ 0) :
    speaker μ α C (readings m) w {σ} ≠ 0 ↔ m σ w = .true := by
  rw [speaker_apply_singleton_ne_zero_iff hα hw, forall_mem_readings_iff]

theorem listener_readings_ne_zero_iff (hα : 0 < α) :
    listener μ (speaker μ α C (readings m)) σ {w} ≠ 0 ↔ μ {w} ≠ 0 ∧ m σ w = .true := by
  rw [listener_apply_singleton_ne_zero_iff_forall_mem hα, forall_mem_readings_iff]

omit [Fintype W] [DiscreteMeasurableSpace W] [Fintype U] [MeasurableSpace U]
  [MeasurableSingletonClass U] [IsFiniteMeasure μ] in
theorem iSup_measure_readings (σ : U) : ⨆ d, μ (readings m d σ) = μ (readings m .lp σ) :=
  le_antisymm (iSup_le fun d ↦ by cases d; exacts [measure_mono readings_k3_subset_lp, le_rfl])
    (le_iSup (fun d ↦ μ (readings m d σ)) .lp)

/-- Among the messages true at a world, the speaker ranks by the surprisal of their LP reading less
the cost. -/
theorem speaker_readings_real_lt_iff (hα : 0 < α) (hw : μ {w} ≠ 0) (hσ : m σ w = .true)
    (hτ : m τ w = .true) :
    (speaker μ α C (readings m) w).real {σ} < (speaker μ α C (readings m) w).real {τ} ↔
      -Real.log (μ.real (readings m .lp σ)) - C σ <
        -Real.log (μ.real (readings m .lp τ)) - C τ := by
  rw [speaker_real_lt_iff hα hw (forall_mem_readings_iff.2 hσ) (forall_mem_readings_iff.2 hτ),
    iSup_measure_readings, iSup_measure_readings, ← measureReal_def, ← measureReal_def]

end Speaker

private theorem neg_log_sub_lt_iff {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -Real.log b - c < -Real.log a - d ↔ a * Real.exp (d - c) < b := by
  rw [← Real.log_lt_log_iff (mul_pos ha (Real.exp_pos _)) hb,
    Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
  constructor <;> intro h <;> linarith

/-! ### The model of §6 -/

section Model

open Aristotelian (Triangle)
open Aristotelian.Triangle (corners)

scoped instance : MeasurableSpace Triangle := ⊤
scoped instance : DiscreteMeasurableSpace Triangle := ⟨fun _ ↦ trivial⟩

/-- The messages: *some*, *all*, *some but not all*, *not all*, *no* and silence. -/
inductive Message
  | some | all | someButNotAll | notAll | no | null
  deriving DecidableEq, Repr, Fintype

instance : MeasurableSpace Message := ⊤
instance : DiscreteMeasurableSpace Message := ⟨fun _ ↦ trivial⟩

/-- The literal meanings: *some but not all* holds at the middle vertex, and the other
quantifiers denote the corners of the square. -/
def literal : Message → Set Triangle
  | .some => corners.I
  | .all => corners.A
  | .someButNotAll => {.someNotAll}
  | .notAll => corners.O
  | .no => corners.E
  | .null => .univ

/-- *Some* is exhaustified against *all* and *not all* against *no*. -/
def alternatives : Message → Set (Set Triangle)
  | .some => {literal .some, literal .all}
  | .notAll => {literal .notAll, literal .no}
  | σ => {literal σ}

/-- The `pex` meaning of a message. -/
noncomputable def meaning (σ : Message) : Triangle → Trivalent :=
  pex (alternatives σ) (literal σ)

theorem readings_lp_meaning (σ : Message) : readings meaning .lp σ = literal σ :=
  readings_pex_lp

private theorem exhIE_singleton {σ : Message} (h : alternatives σ = {literal σ}) :
    exhᴵᴱ (alternatives σ) (literal σ) = literal σ := by
  rw [h]
  exact exhIE_eq_self_of_forall _ _ fun a ha _ ↦ (Set.mem_singleton_iff.1 ha).ge

theorem meaning_eq_true_iff {σ : Message} {w : Triangle} :
    meaning σ w = .true ↔ w ∈ exhᴵᴱ (alternatives σ) (literal σ) :=
  pex_eq_true_iff

theorem meaning_some_eq_true_iff {w : Triangle} :
    meaning .some w = .true ↔ w = .someNotAll := by
  rw [meaning_eq_true_iff]
  change w ∈ exhᴵᴱ {literal .some, literal .all} (literal .some) ↔ _
  rw [exhIE_pair_sdiff (φ := literal .some) (d := literal .all)
    ⟨.someNotAll, by simp [literal, Triangle.corners]⟩]
  cases w <;> simp [literal, Triangle.corners]

theorem meaning_notAll_eq_true_iff {w : Triangle} :
    meaning .notAll w = .true ↔ w = .someNotAll := by
  rw [meaning_eq_true_iff]
  change w ∈ exhᴵᴱ {literal .notAll, literal .no} (literal .notAll) ↔ _
  rw [exhIE_pair_sdiff (φ := literal .notAll) (d := literal .no)
    ⟨.someNotAll, by simp [literal, Triangle.corners]⟩]
  cases w <;> simp [literal, Triangle.corners]

theorem meaning_someButNotAll_eq_true_iff {w : Triangle} :
    meaning .someButNotAll w = .true ↔ w = .someNotAll := by
  rw [meaning_eq_true_iff, exhIE_singleton rfl]
  simp [literal]

theorem readings_null (d : Trivalent.Designation) : readings meaning d .null = .univ :=
  Set.eq_univ_of_forall fun w ↦ (forall_mem_readings_iff.2
    (meaning_eq_true_iff.2 (by rw [exhIE_singleton rfl]; trivial))) d

/-- Three students: two solved every problem, one some but not all. -/
def solved : Fin 3 → Triangle := ![.all, .all, .someNotAll]

/-- *Exactly two students solved some of the problems*, *some* read by `pex`, is false on both
parses (one student solved some but not all, three solved some), so false by Truth on all parses,
and undefined entity-wise: reading *some* with the operator for one of the two who solved every
problem leaves exactly two. -/
theorem exactlyTwo_parses_false_entitywise_undefined (g : ℕ → Fin 3) :
    Trivalent.supervaluationOn (parses (fun P ↦ {x | P x}.ncard = 2)
      (fun x ↦ meaning .some (solved x)) g raised) id = .false ∧
      Trivalent.supervaluationOn (entitywise (fun P ↦ {x | P x}.ncard = 2)
        fun x ↦ meaning .some (solved x)) id = .undefined := by
  rw [parses_raised, entitywise]
  have hk3 (x : Fin 3) : .true ≤ meaning .some (solved x) ↔ x = 2 := by
    rw [show ∀ a : Trivalent, .true ≤ a ↔ a = .true by decide, meaning_some_eq_true_iff]
    fin_cases x <;> simp [solved]
  have hlp (x : Fin 3) : .undefined ≤ meaning .some (solved x) := by
    rw [Trivalent.undefined_le_iff_ne_false, Ne, meaning, pex_eq_false_iff]
    fin_cases x <;> simp [solved, literal, Triangle.corners]
  refine ⟨Trivalent.supervaluationOn_eq_false_iff.2 ⟨Set.range_nonempty _, ?_⟩,
    Trivalent.supervaluationOn_eq_undefined_iff.2 ⟨⟨_, ⟨![.lp, .k3, .k3], rfl⟩, ?_⟩,
      ⟨_, ⟨fun _ ↦ .k3, rfl⟩, ?_⟩⟩⟩
  · rintro _ ⟨d, rfl⟩
    cases d <;> simp [hk3, hlp]
  · show Set.ncard _ = 2
    rw [show {x : Fin 3 | _} = {0, 2} by ext x; fin_cases x <;> simp [hk3, hlp]]
    exact Set.ncard_pair (by decide)
  · simp [hk3]

-- (22)
theorem not_some_eq_true_iff (w : Triangle) :
    Propositional.Formula.eval .strongKleene (meaning · w) (.neg (.atom .some)) = .true ↔
      w = .none := by
  cases w <;> simp [meaning, pex_eq_false_iff, literal, Triangle.corners]

variable {μ : Measure Triangle} [IsFiniteMeasure μ] {α : ℝ} {C : Message → ℝ}

private theorem measureReal_literal_pos {σ : Message} (h : Triangle.someNotAll ∈ literal σ)
    (hsome : μ {.someNotAll} ≠ 0) : 0 < μ.real (literal σ) :=
  ENNReal.toReal_pos (fun h0 ↦ hsome (measure_mono_null (Set.singleton_subset_iff.2 h) h0))
    (measure_ne_top _ _)

/-- A speaker who knows that some but not all of the marbles sank prefers *some but not all* to
*some*, and to *not all*, exactly when its prior mass, weighted by its extra cost, is below that of
the literal meaning of the other: in the marbles context some but not all is improbable next to
both none and all, so she says *some but not all* (§6), while *some*, read by `pex`, is informative
after accommodation, false where no marble sank (§2). -/
theorem judgments_11 (hα : 0 < α) (hsome : μ {.someNotAll} ≠ 0) (hnone : μ {.none} ≠ 0) :
    Examples.ex_11a.judgment = .unacceptable ∧ Examples.ex_11b.judgment = .acceptable ∧
      ((speaker μ α C (readings meaning) .someNotAll).real {.some} <
          (speaker μ α C (readings meaning) .someNotAll).real {.someButNotAll} ↔
        μ.real {.someNotAll} * Real.exp (C .someButNotAll - C .some) < μ.real (literal .some)) ∧
      ((speaker μ α C (readings meaning) .someNotAll).real {.notAll} <
          (speaker μ α C (readings meaning) .someNotAll).real {.someButNotAll} ↔
        μ.real {.someNotAll} * Real.exp (C .someButNotAll - C .notAll) <
          μ.real (literal .notAll)) ∧
      ({w | μ {w} ≠ 0} ∩ Trivalent.negExt (meaning .some)).Nonempty := by
  have hjs : 0 < μ.real {Triangle.someNotAll} := ENNReal.toReal_pos hsome (measure_ne_top _ _)
  refine ⟨rfl, rfl, ?_, ?_,
    ⟨.none, hnone, pex_eq_false_iff.2 (by simp [literal, Triangle.corners])⟩⟩
  · rw [speaker_readings_real_lt_iff hα hsome (meaning_some_eq_true_iff.2 rfl)
      (meaning_someButNotAll_eq_true_iff.2 rfl), readings_lp_meaning, readings_lp_meaning]
    exact neg_log_sub_lt_iff hjs
      (measureReal_literal_pos (by simp [literal, Triangle.corners]) hsome)
  · rw [speaker_readings_real_lt_iff hα hsome (meaning_notAll_eq_true_iff.2 rfl)
      (meaning_someButNotAll_eq_true_iff.2 rfl), readings_lp_meaning, readings_lp_meaning]
    exact neg_log_sub_lt_iff hjs
      (measureReal_literal_pos (by simp [literal, Triangle.corners]) hsome)

-- (14a), §1.2, §3 [wehbe-doron-2025]
theorem judgments_14 [IsProbabilityMeasure μ] (hα : 0 < α) (hsome : μ {.someNotAll} ≠ 0)
    (hCnull : C .null = 0) :
    Examples.ex_14a.judgment = .unacceptable ∧
      ((speaker μ α C (readings meaning) .someNotAll).real {.some} <
          (speaker μ α C (readings meaning) .someNotAll).real {.null} ↔
        Real.exp (-C .some) < 1 - μ.real {.none}) ∧
      (μ {.none} = 0 → Disjoint {w | μ {w} ≠ 0} (Trivalent.negExt (meaning .some))) := by
  refine ⟨rfl, ?_, fun hnone ↦ Set.disjoint_left.2 fun w hw hf ↦ ?_⟩
  · have hlit : literal .some = {Triangle.none}ᶜ := by
      ext w; cases w <;> simp [literal, Triangle.corners]
    rw [speaker_real_lt_null_iff readings_null hCnull hα hsome
      (forall_mem_readings_iff.2 (meaning_some_eq_true_iff.2 rfl)), iSup_measure_readings,
      readings_lp_meaning, hlit, ← measureReal_def,
      probReal_compl_eq_one_sub (measurableSet_singleton _)]
  · cases w <;> simp_all [meaning, pex_eq_false_iff, literal, Triangle.corners]

-- (15), (14)
theorem judgments_15 (hα : 0 < α) (hsome : μ {.someNotAll} ≠ 0) :
    Examples.ex_15a.judgment = .unacceptable ∧ Examples.ex_15c.judgment = .acceptable ∧
      ((speaker μ α C (readings meaning) .someNotAll).real {.some} <
          (speaker μ α C (readings meaning) .someNotAll).real {.notAll} ↔
        μ.real (literal .notAll) * Real.exp (C .notAll - C .some) < μ.real (literal .some)) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [speaker_readings_real_lt_iff hα hsome (meaning_some_eq_true_iff.2 rfl)
    (meaning_notAll_eq_true_iff.2 rfl), readings_lp_meaning, readings_lp_meaning]
  exact neg_log_sub_lt_iff (measureReal_literal_pos (by simp [literal, Triangle.corners]) hsome)
    (measureReal_literal_pos (by simp [literal, Triangle.corners]) hsome)

end Model

/-! ### Two marbles, (19)

The model of Cremers, Wilcox and Spector: *the blue marble sank* (*A*), *the blue and the red
marbles sank* (*A and B*) and *only the blue marble sank* (*A and not B*), with *A* exhaustified
against *A and B*. -/

namespace TwoMarbles

open CremersWilcoxSpector2023 (World truth Setting)

/-- The literal meanings. -/
def literal (u : CremersWilcoxSpector2023.Message) : Set World := {w | truth u w = true}

/-- The alternatives of Cremers, Wilcox and Spector, as sets of worlds: *A* has the scale-mate
*A and B*. -/
def alternatives (u : CremersWilcoxSpector2023.Message) : Set (Set World) :=
  (fun f ↦ {w | f w = true}) '' {f | f ∈ CremersWilcoxSpector2023.alternatives u}

/-- The `pex` meaning of a message. -/
noncomputable def meaning (u : CremersWilcoxSpector2023.Message) : World → Trivalent :=
  pex (alternatives u) (literal u)

theorem readings_lp_meaning (u : CremersWilcoxSpector2023.Message) :
    readings meaning .lp u = literal u :=
  readings_pex_lp

theorem alternatives_a : alternatives .a = {literal .a, literal .aAndB} := by
  rw [alternatives, show {f | f ∈ CremersWilcoxSpector2023.alternatives .a} =
    {truth .a, truth .aAndB} by ext; simp [CremersWilcoxSpector2023.alternatives],
    Set.image_insert_eq, Set.image_singleton]
  rfl

theorem alternatives_aAndNotB : alternatives .aAndNotB = {literal .aAndNotB} := by
  rw [alternatives, show {f | f ∈ CremersWilcoxSpector2023.alternatives .aAndNotB} =
    {truth .aAndNotB} by ext; simp [CremersWilcoxSpector2023.alternatives], Set.image_singleton]
  rfl

theorem meaning_a_eq_true_iff {w : World} : meaning .a w = .true ↔ w = .wa := by
  rw [meaning, pex_eq_true_iff, alternatives_a,
    exhIE_pair_sdiff (φ := literal .a) (d := literal .aAndB) ⟨.wa, by simp [literal, truth]⟩]
  cases w <;> simp [literal, truth]

theorem meaning_aAndNotB_eq_true_iff {w : World} : meaning .aAndNotB w = .true ↔ w = .wa := by
  rw [meaning, pex_eq_true_iff, alternatives_aAndNotB,
    exhIE_eq_self_of_forall _ _ fun a ha _ ↦ (Set.mem_singleton_iff.1 ha).ge]
  cases w <;> simp [literal, truth]

-- (19), §6, (19b)
theorem judgments_19 (s : Setting) :
    Examples.ex_19b.judgment = .unacceptable ∧
      listener s.prior (speaker s.prior s.lam s.cost (readings meaning)) .a {.wab} = 0 ∧
      ((speaker s.prior s.lam s.cost (readings meaning) .wa).real {.a} <
          (speaker s.prior s.lam s.cost (readings meaning) .wa).real {.aAndNotB} ↔
        (s.speaker CremersWilcoxSpector2023.literal .wa).real {.a} <
          (s.speaker CremersWilcoxSpector2023.literal .wa).real {.aAndNotB}) := by
  refine ⟨rfl, listener_apply_singleton_eq_zero (speaker_apply_singleton_eq_zero s.lam_pos
    (i := .k3) fun h ↦ absurd (meaning_a_eq_true_iff.1 ((show (.true : Trivalent) ≤ _ ↔ _ by
      cases meaning .a .wab <;> decide).1 h)) (by decide)), ?_⟩
  have hlit : literal .a = .univ := by ext w; cases w <;> simp [literal, truth]
  have hwa : literal .aAndNotB = {.wa} := by ext w; cases w <;> simp [literal, truth]
  rw [speaker_readings_real_lt_iff s.lam_pos (s.prior_ne_zero .wa)
      (meaning_a_eq_true_iff.2 rfl) (meaning_aAndNotB_eq_true_iff.2 rfl),
    readings_lp_meaning, readings_lp_meaning, CremersWilcoxSpector2023.baseline_a_lt_aAndNotB_iff,
    hlit, hwa, measureReal_def, measure_univ, ENNReal.toReal_one, Setting.prior_real_wa,
    Real.log_one]
  change -0 - 0 < -Real.log (1 - s.p) - s.cAndNotB ↔ _
  constructor <;> intro h <;> linarith

end TwoMarbles

end Spector2025
