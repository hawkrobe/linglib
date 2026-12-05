module

public import Linglib.Semantics.Questions.Decision

/-!
# Support problems

An inquirer has a decision to make, and an expert answers her. A support problem consists of the
expert's and the inquirer's priors over the worlds, the answers the expert may give with their
meanings and costs, and the inquirer's decision problem, a utility `utility w a` for each action
`a` at each world `w`. The inquirer conditions her prior on the meaning of the answer she hears
and takes an action of greatest expected utility. A response `r` assigns such an action `r f` to
each answer `f`.

Against a response, the expected utility of an answer to the expert is the utility of the action
it induces, in expectation under his prior, less its cost. An answer is admissible when the
expert is certain of it, the Maxim of Quality, and optimal when it is an admissible answer of
greatest expected utility.

The support problem is well behaved when the expert's prior is absolutely continuous with respect
to the inquirer's, so that the expert's answers cannot contradict her beliefs. Then an admissible
answer that resolves the decision problem induces an action that is best wherever the expert's
prior has weight, so among the answers of least cost every such answer is optimal: a
mention-some answer is as good as the exhaustive one. And where some admissible answer resolves
the problem, the action an optimal answer induces is best wherever the expert's prior has weight.

## Main definitions

* `SupportProblem`: the priors of the expert and the inquirer, the meanings and costs of the
  answers, and the inquirer's utility.
* `SupportProblem.IsResponse`: the inquirer takes an action of greatest expected utility after
  each answer.
* `SupportProblem.expectedUtility`: the expert's expected utility of an answer.
* `SupportProblem.Admissible`, `SupportProblem.IsOptimal`: the answers the expert is certain of,
  and those of greatest expected utility among them.

## Main results

* `SupportProblem.isOptimal_of_isResolved`: an admissible answer of least cost that resolves the
  decision problem is optimal.
* `SupportProblem.IsOptimal.ae_mem_optimalityRegion`: where some admissible answer of no greater
  cost resolves the problem, an optimal answer induces an action that is best at almost every
  world of the expert's prior.

## Implementation notes

The priors are measures, and an admissible answer is one whose meaning holds almost everywhere
under the expert's prior, which for a probability measure is having probability one. The
well-behavedness condition is stated where it is used, as `S.expert ≪ S.inquirer`. The cost of an
answer is subtracted from the inquirer's utility, so the expert's utility is not a separate field.
The inquirer's choice among several best actions is the response, a parameter. The results are
over finitely many worlds.

## References

* [benz-vanrooij-2007]
* [van-rooy-2003b]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Inquisitive.Proposition

/-- A support problem: an expert with prior `expert` answers an inquirer with prior `inquirer`
who has to choose an action, where the answer `f` means `meaning f` and costs `cost f` and the
action `a` is worth `utility w a` at the world `w`. -/
structure SupportProblem (W F A : Type*) [MeasurableSpace W] where
  /-- The expert's prior over the worlds. -/
  expert : Measure W
  /-- The inquirer's prior over the worlds. -/
  inquirer : Measure W
  /-- The proposition an answer expresses. -/
  meaning : F → Set W
  /-- The inquirer's utility of an action at a world. -/
  utility : W → A → ℝ
  /-- The cost of an answer to the expert. -/
  cost : F → ℝ

namespace SupportProblem

variable {W F A : Type*} [MeasurableSpace W] (S : SupportProblem W F A) {r : F → A} {f f' : F}

/-- The inquirer's expected utility of an action after an answer, under her prior conditioned on
its meaning. -/
noncomputable def value (f : F) (a : A) : ℝ := ∫ w, S.utility w a ∂S.inquirer[|S.meaning f]

/-- A response assigns to each answer an action of greatest expected utility for the inquirer
after it. -/
def IsResponse (r : F → A) : Prop := ∀ f a, S.value f a ≤ S.value f (r f)

/-- The expert's expected utility of an answer against a response: the utility of the action it
induces, in expectation under his prior, less its cost. -/
noncomputable def expectedUtility (r : F → A) (f : F) : ℝ :=
  ∫ w, S.utility w (r f) ∂S.expert - S.cost f

/-- An answer is admissible when the expert is certain of it. -/
def Admissible (f : F) : Prop := ∀ᵐ w ∂S.expert, w ∈ S.meaning f

/-- An answer is optimal against a response when it is an admissible answer of greatest expected
utility. -/
structure IsOptimal (r : F → A) (f : F) : Prop where
  admissible : S.Admissible f
  expectedUtility_le : ∀ f', S.Admissible f' → S.expectedUtility r f' ≤ S.expectedUtility r f

variable {S}

/-- In a well-behaved support problem the inquirer gives positive probability to every admissible
answer. -/
theorem Admissible.inquirer_ne_zero [NeZero S.expert] (hac : S.expert ≪ S.inquirer)
    (hf : S.Admissible f) : S.inquirer (S.meaning f) ≠ 0 := fun h ↦
  NeZero.ne S.expert <| Measure.measure_univ_eq_zero.1 <|
    measure_mono_null (Set.subset_univ _) <| by
      rw [← Set.union_compl_self (S.meaning f)]
      exact measure_union_null (hac h) (ae_iff.1 hf)

variable [Finite W] [DiscreteMeasurableSpace W] [IsFiniteMeasure S.expert]
  [IsFiniteMeasure S.inquirer]

omit [IsFiniteMeasure S.expert] in
/-- In a well-behaved support problem, an admissible answer that resolves the decision problem
induces an action that is best at almost every world of the expert's prior. -/
theorem Admissible.ae_mem_optimalityRegion (hac : S.expert ≪ S.inquirer) (hr : S.IsResponse r)
    (hf : S.Admissible f) (hres : IsResolved S.utility (S.meaning f)) :
    ∀ᵐ w ∂S.expert, w ∈ optimalityRegion S.utility (r f) := by
  obtain ⟨a, ha⟩ := hres
  have hle : ∀ᵐ w ∂S.inquirer[|S.meaning f], 0 ≤ S.utility w a - S.utility w (r f) := by
    filter_upwards [ae_cond_mem (μ := S.inquirer) .of_discrete] with w hw
    exact sub_nonneg.2 (ha _ w hw)
  have hint : ∫ w, S.utility w a - S.utility w (r f) ∂S.inquirer[|S.meaning f] ≤ 0 := by
    rw [integral_sub .of_finite .of_finite]
    exact sub_nonpos.2 (hr f a)
  have heq := (integral_eq_zero_iff_of_nonneg_ae hle .of_finite).1
    (le_antisymm hint (integral_nonneg_of_ae hle))
  rw [Filter.EventuallyEq, ProbabilityTheory.cond,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)),
    ae_restrict_iff' .of_discrete] at heq
  filter_upwards [hac.ae_le heq, hf] with w hw hwf b
  exact (ha b w hwf).trans (sub_eq_zero.1 (hw hwf)).le

/-- Such an answer induces an action of greatest expected utility for the expert. -/
theorem Admissible.integral_utility_le (hac : S.expert ≪ S.inquirer) (hr : S.IsResponse r)
    (hf : S.Admissible f) (hres : IsResolved S.utility (S.meaning f)) (a : A) :
    ∫ w, S.utility w a ∂S.expert ≤ ∫ w, S.utility w (r f) ∂S.expert := by
  refine integral_mono_ae .of_finite .of_finite ?_
  filter_upwards [hf.ae_mem_optimalityRegion hac hr hres] with w hw using hw a

/-- So it is worth at least as much to the expert as any other answer, costs apart. -/
theorem Admissible.expectedUtility_add_cost_le (hac : S.expert ≪ S.inquirer)
    (hr : S.IsResponse r) (hf : S.Admissible f) (hres : IsResolved S.utility (S.meaning f))
    (f' : F) : S.expectedUtility r f' + S.cost f' ≤ S.expectedUtility r f + S.cost f := by
  simp only [expectedUtility, sub_add_cancel]
  exact hf.integral_utility_le hac hr hres (r f')

/-- In a well-behaved support problem, an admissible answer that resolves the decision problem
and costs no more than any admissible answer is optimal. -/
theorem isOptimal_of_isResolved (hac : S.expert ≪ S.inquirer) (hr : S.IsResponse r)
    (hf : S.Admissible f) (hres : IsResolved S.utility (S.meaning f))
    (hcost : ∀ f', S.Admissible f' → S.cost f ≤ S.cost f') : S.IsOptimal r f :=
  ⟨hf, fun f' hf' ↦ by
    linarith [hf.expectedUtility_add_cost_le hac hr hres f', hcost f' hf']⟩

/-- In a well-behaved support problem in which some admissible answer of no greater cost
resolves the decision problem, an optimal answer induces an action that is best at almost every
world of the expert's prior. -/
theorem IsOptimal.ae_mem_optimalityRegion (hac : S.expert ≪ S.inquirer) (hr : S.IsResponse r)
    (h : S.IsOptimal r f) (hf' : S.Admissible f') (hres : IsResolved S.utility (S.meaning f'))
    (hcost : S.cost f' ≤ S.cost f) : ∀ᵐ w ∂S.expert, w ∈ optimalityRegion S.utility (r f) := by
  have hbest := hf'.ae_mem_optimalityRegion hac hr hres
  have hle : ∀ᵐ w ∂S.expert, 0 ≤ S.utility w (r f') - S.utility w (r f) := by
    filter_upwards [hbest] with w hw using sub_nonneg.2 (hw (r f))
  have hint : ∫ w, S.utility w (r f') - S.utility w (r f) ∂S.expert ≤ 0 := by
    rw [integral_sub .of_finite .of_finite]
    have := h.expectedUtility_le f' hf'
    simp only [expectedUtility] at this
    linarith
  filter_upwards [hbest, (integral_eq_zero_iff_of_nonneg_ae hle .of_finite).1
    (le_antisymm hint (integral_nonneg_of_ae hle))] with w hw hw0 b
  exact (hw b).trans (sub_eq_zero.1 hw0).le

end SupportProblem
