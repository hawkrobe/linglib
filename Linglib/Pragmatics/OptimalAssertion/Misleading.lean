module

public import Linglib.Pragmatics.OptimalAssertion.SupportProblem

/-!
# Misleading answers

An answer is misleading when the action it induces is not one of greatest expected utility for
the expert: he believes that the inquirer would do better with another action. Where some
admissible answer of least cost induces an action of greatest expected utility, an optimal answer
is not misleading.

Whether an answer is misleading depends on the expert's prior and not only on which answers he is
certain of. If the expert gives weight to worlds at which some action is better than the one an
answer induces, there is a prior with the same null sets as his, hence with the same admissible
answers, under which that answer is misleading. So no choice of answers from the inquirer's
decision problem and the admissible answers alone is optimal in every support problem.

## Main definitions

* `SupportProblem.IsMisleading`: some action is worth more to the expert in expectation than the
  one the answer induces.

## Main results

* `SupportProblem.IsOptimal.not_isMisleading`: an optimal answer is not misleading, where some
  admissible answer of least cost induces a best action.
* `SupportProblem.exists_expert_isMisleading`: an answer is misleading under some prior of the
  expert with the same null sets, when he gives weight to worlds at which another action is
  better than the one it induces.

## Implementation notes

The prior constructed is not normalized. The theorem asks only that the expert give weight to the
worlds at which a second action is better than the induced one, which holds for the nontrivial
partial answers of the source.

## References

* [benz-2006]
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace SupportProblem

variable {W F A : Type*} [MeasurableSpace W] (S : SupportProblem W F A) {r : F → A} {f f₀ : F}

/-- An answer is misleading when some action is worth more to the expert in expectation than the
one it induces. -/
def IsMisleading (r : F → A) (f : F) : Prop :=
  ∃ a, ∫ w, S.utility w (r f) ∂S.expert < ∫ w, S.utility w a ∂S.expert

variable {S}

/-- Where some admissible answer of least cost induces an action of greatest expected utility for
the expert, an optimal answer is not misleading. -/
theorem IsOptimal.not_isMisleading (h : S.IsOptimal r f) (hf₀ : S.Admissible f₀)
    (hcost : ∀ f', S.Admissible f' → S.cost f₀ ≤ S.cost f')
    (hbest : ∀ a, ∫ w, S.utility w a ∂S.expert ≤ ∫ w, S.utility w (r f₀) ∂S.expert) :
    ¬ S.IsMisleading r f := fun ⟨a, ha⟩ ↦ by
  have h1 := h.expectedUtility_le f₀ hf₀
  simp only [expectedUtility] at h1
  linarith [hcost f h.admissible, hbest a]

/-- If the expert gives weight to the worlds at which the action `b` is better than the one an
answer induces, the answer is misleading under some prior of his with the same null sets. -/
theorem exists_expert_isMisleading [Finite W] [DiscreteMeasurableSpace W]
    [IsFiniteMeasure S.expert] {b : A}
    (hb : S.expert {w | S.utility w (r f) < S.utility w b} ≠ 0) :
    ∃ μ : Measure W, IsFiniteMeasure μ ∧ μ ≪ S.expert ∧ S.expert ≪ μ ∧
      ({ S with expert := μ } : SupportProblem W F A).IsMisleading r f := by
  set B : Set W := {w | S.utility w (r f) < S.utility w b}
  set g : W → ℝ := fun w ↦ S.utility w b - S.utility w (r f)
  have hB : MeasurableSet B := .of_discrete
  have hY : 0 < ∫ w, g w ∂S.expert.restrict B := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ .of_finite).2 ?_
    · filter_upwards [ae_restrict_mem hB] with w hw using (sub_pos.2 hw).le
    · refine (pos_iff_ne_zero.2 (by rwa [Measure.restrict_apply_self])).trans_le
        (measure_mono fun w hw ↦ ?_)
      exact (sub_pos.2 hw).ne'
  set X : ℝ := -∫ w, g w ∂S.expert.restrict Bᶜ
  have hX : 0 ≤ X := by
    refine neg_nonneg.2 (integral_nonpos_of_ae ?_)
    filter_upwards [ae_restrict_mem hB.compl] with w hw using sub_nonpos.2 (not_lt.1 hw)
  set ε : ℝ≥0 := Real.toNNReal ((∫ w, g w ∂S.expert.restrict B) / (2 * X + 1))
  have hε : 0 < ε := Real.toNNReal_pos.2 (div_pos hY (by positivity))
  refine ⟨ε • S.expert.restrict Bᶜ + S.expert.restrict B, inferInstance, ?_, ?_, b, ?_⟩
  · exact .add_left (.smul_left Measure.restrict_le_self.absolutelyContinuous _)
      Measure.restrict_le_self.absolutelyContinuous
  · refine .mk fun s _ hs ↦ ?_
    rw [add_apply, add_eq_zero, smul_apply, smul_eq_zero] at hs
    rw [← Measure.restrict_add_restrict_compl (μ := S.expert) hB, add_apply, hs.2,
      hs.1.resolve_left (by exact_mod_cast hε.ne'), add_zero]
  · rw [← sub_pos, ← integral_sub .of_finite .of_finite,
      integral_add_measure .of_finite .of_finite, integral_smul_nnreal_measure]
    have hεX : (ε : ℝ) * X < ∫ w, g w ∂S.expert.restrict B := by
      rw [Real.coe_toNNReal _ (div_pos hY (by positivity)).le, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith
    have : ε • ∫ w, g w ∂S.expert.restrict Bᶜ = -((ε : ℝ) * X) := by
      simp only [X, NNReal.smul_def, smul_eq_mul, mul_neg, neg_neg]
    linarith

end SupportProblem
