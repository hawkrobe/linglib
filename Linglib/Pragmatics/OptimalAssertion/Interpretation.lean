module

public import Linglib.Pragmatics.OptimalAssertion.Prior
public import Linglib.Pragmatics.OptimalAssertion.SupportProblem

/-!
# The interpretation of optimal answers

An inquirer who takes the expert to know the world and to answer optimally infers from an answer
`f` that the world is one at which `f` is optimal: a world of `f` at which no true answer is worth
more to the expert, `SupportProblem.prag`.

When all that matters to the inquirer is to learn the world, the worth of an answer at a world is
the probability she gives that world after it, `S.inquirer[|S.meaning f] {w}`. A true answer is
then worth more the less probable it is, so the worlds at which `f` is optimal are those at which
it is a least probable true answer. Under a prior that gives every world positive probability the
expert at such a world is certain of no answer that asymmetrically entails `f`, and when the
meanings of the answers are closed under intersection these are all the worlds at which he is
certain of none.

## Main definitions

* `SupportProblem.prag`: the worlds of an answer at which no true answer is worth more.

## Main results

* `SupportProblem.mem_prag_iff_isOptimal_dirac`: these are the worlds at which the answer is
  optimal for an expert who knows the world.
* `SupportProblem.mem_prag_iff_forall_measure_le`: when the worth of an answer is the probability
  the inquirer gives the world after it, they are the worlds at which the answer is a least
  probable true answer.
* `SupportProblem.isOptimal_of_mem_prag`, `SupportProblem.mem_prag_iff_isOptimal`: the expert at
  such a world is certain of no stronger answer, and conversely when the meanings are closed under
  intersection.

## Implementation notes

For the inquirer who wants to learn the world, the action an answer induces is taken to be its
meaning and the worth of that action at a world the probability of the world conditioned on it,
as hypotheses on the support problem, and no decision problem is given from which they follow.

## References

* [benz-vanrooij-2007]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SupportProblem

variable {W F A : Type*} [MeasurableSpace W] (S : SupportProblem W F A) {r : F → A} {f : F} {w : W}

/-- The worlds of an answer at which no true answer is worth more to the expert, against a
response: what the inquirer infers from an optimal answer of an expert who knows the world. -/
def prag (r : F → A) (f : F) : Set W :=
  {w ∈ S.meaning f | ∀ f', w ∈ S.meaning f' →
    S.utility w (r f') - S.cost f' ≤ S.utility w (r f) - S.cost f}

variable {S}

/-- The inquirer infers from an answer the worlds at which it is optimal for an expert who knows
the world. -/
theorem mem_prag_iff_isOptimal_dirac [DiscreteMeasurableSpace W] :
    w ∈ S.prag r f ↔ ({ S with expert := .dirac w } : SupportProblem W F A).IsOptimal r f := by
  have hadm : ∀ f', ({ S with expert := .dirac w } : SupportProblem W F A).Admissible f' ↔
      w ∈ S.meaning f' := fun _ ↦ ae_dirac_iff .of_discrete
  refine ⟨fun ⟨hf, h⟩ ↦ ⟨(hadm f).2 hf, fun f' hf' ↦ ?_⟩, fun ⟨hf, h⟩ ↦ ⟨(hadm f).1 hf,
    fun f' hf' ↦ ?_⟩⟩
  · simpa [expectedUtility] using h f' ((hadm f').1 hf')
  · simpa [expectedUtility] using h f' ((hadm f').2 hf')

section Informativity

variable {S : SupportProblem W F (Set W)} [DiscreteMeasurableSpace W] [IsFiniteMeasure S.inquirer]

private theorem cond_real_singleton_le_iff {μ : Measure W} [IsFiniteMeasure μ] {t t' : Set W}
    (hμ : μ {w} ≠ 0) (ht : w ∈ t) (ht' : w ∈ t') :
    μ[|t'].real {w} ≤ μ[|t].real {w} ↔ μ t ≤ μ t' := by
  have h : ∀ {u : Set W}, w ∈ u → μ[|u] {w} = (μ u)⁻¹ * μ {w} := fun hu ↦ by
    rw [cond_apply .of_discrete, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hu)]
  rw [measureReal_def, measureReal_def, ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (measure_ne_top _ _), h ht, h ht', ENNReal.mul_le_mul_iff_left hμ (measure_ne_top _ _),
    ENNReal.inv_le_inv]

/-- When the worth of an answer at a world is the probability the inquirer gives the world after
it, the inquirer infers from an answer the worlds at which it is a least probable true answer. -/
theorem mem_prag_iff_forall_measure_le (hU : ∀ w a, S.utility w a = S.inquirer[|a].real {w})
    (hc : S.cost = 0) (hw : S.inquirer {w} ≠ 0) :
    w ∈ S.prag S.meaning f ↔ w ∈ S.meaning f ∧
      ∀ f', w ∈ S.meaning f' → S.inquirer (S.meaning f) ≤ S.inquirer (S.meaning f') := by
  simp only [prag, Set.mem_sep_iff, hU, hc, Pi.zero_apply, sub_zero]
  exact and_congr_right fun hf ↦ forall₂_congr fun _ hf' ↦ cond_real_singleton_le_iff hw hf hf'

/-- Under a prior that gives every world positive probability, an expert at a world the inquirer
infers from an answer is certain of no answer that asymmetrically entails it. -/
theorem isOptimal_of_mem_prag (hU : ∀ w a, S.utility w a = S.inquirer[|a].real {w})
    (hc : S.cost = 0) (hμ : ∀ w, S.inquirer {w} ≠ 0) (h : w ∈ S.prag S.meaning f) :
    OptimalAssertion.IsOptimal (Set.range S.meaning) (S.meaning f) {w} := by
  obtain ⟨hf, hle⟩ := (mem_prag_iff_forall_measure_le hU hc (hμ w)).1 h
  refine .of_forall_measure_le hμ (Set.singleton_subset_iff.2 hf) ?_
  rintro _ ⟨f', rfl⟩ hf'
  exact hle f' (Set.singleton_subset_iff.1 hf')

/-- With the meanings of the answers closed under intersection, the inquirer infers from an
answer exactly the worlds at which the expert is certain of no answer that asymmetrically entails
it. -/
theorem mem_prag_iff_isOptimal (hU : ∀ w a, S.utility w a = S.inquirer[|a].real {w})
    (hc : S.cost = 0) (hμ : ∀ w, S.inquirer {w} ≠ 0) (hinf : InfClosed (Set.range S.meaning)) :
    w ∈ S.prag S.meaning f ↔
      OptimalAssertion.IsOptimal (Set.range S.meaning) (S.meaning f) {w} := by
  refine ⟨isOptimal_of_mem_prag hU hc hμ, fun h ↦
    (mem_prag_iff_forall_measure_le hU hc (hμ w)).2 ⟨Set.singleton_subset_iff.1 h.admissible,
      fun f' hf' ↦ measure_mono ?_⟩⟩
  exact ((OptimalAssertion.isOptimal_iff_isLeast hinf ⟨f, rfl⟩).1 h).2
    ⟨⟨f', rfl⟩, Set.singleton_subset_iff.2 hf'⟩

end Informativity

end SupportProblem
