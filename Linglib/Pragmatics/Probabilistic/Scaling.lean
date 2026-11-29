module

public import Linglib.Pragmatics.Probabilistic.Recursion

/-!
# The recursion as a diagonal scaling

A listener is a scaling of a table `g` of weights on utterances and states when her mass at a
state is `g u w * (a u * b w)`, for a factor `a` on the utterances and a factor `b` on the states.
The literal listener is a scaling of the truth table of the denotations, with the inverse prior
mass of an extension for `a` and the prior for `b`. When the speaker knows the state, one level of
the recursion sends a scaling of `g` to a scaling of `g` raised to the rationality, so every level
of the recursion from the literal listener is a scaling of the truth table: the recursion changes
the two factors and nothing else.

## Main definitions

* `RSA.IsScaling`: the listener's mass is the table times a factor on utterances and one on
  states.

## Main results

* `RSA.IsScaling.recurse`: a level of the recursion sends a scaling of `g` to a scaling of
  `g ^ α`.
* `RSA.isScaling_iterate_recurse_literalListener`: every level from the literal listener is a
  scaling of the truth table.
* `RSA.IsScaling.mul_mul_eq`: a scaling has the cross-ratios of its table, so that on four pairs
  the table weighs alike, `L u {w} * L u' {w'} = L u {w'} * L u' {w}`.

## TODO

* Against the literal listener the speaker's utility is, up to sign, a cost of the utterance plus
  a cost of the state: the utterance's cost plus the log prior mass of its extension, and the
  negative log prior of the state. The preferences of this harmony in
  `BidirectionalOT.Preferences` are then those of the two costs, and its strongly optimal pairs
  should be the pairs of an utterance the speaker finds most probable at the state and a state
  the literal listener finds most probable at the utterance.
* A scaling with finite nonzero factors ranks the states of an extension by one order, whatever
  the utterance.
* A mixture of scalings over several lexica need not be a scaling, which is where lexical
  uncertainty leaves this family.
* On a chain of ever stronger utterances, with a uniform prior, no cost and a rationality of at
  least one, the listener of each utterance should concentrate, along the recursion, on the
  states at which no stronger utterance is true.

## References

* [frank-goodman-2012]
* [bergen-levy-goodman-2016]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RSA

variable {W U : Type*} [MeasurableSpace W] [Fintype W] [MeasurableSingletonClass W]
  [MeasurableSpace U] [Fintype U] [MeasurableSingletonClass U] {μ : Measure W} {α : ℝ} {C : U → ℝ}
  {L : Kernel U W} {g : U → W → ℝ≥0∞}

/-- A listener is a scaling of the table `g` when her mass at each state is the entry of `g`
times a factor of the utterance and a factor of the state. -/
def IsScaling (g : U → W → ℝ≥0∞) (L : Kernel U W) : Prop :=
  ∃ (a : U → ℝ≥0∞) (b : W → ℝ≥0∞), ∀ u w, L u {w} = g u w * (a u * b w)

omit [Fintype W] [MeasurableSingletonClass W] [Fintype U] [MeasurableSingletonClass U] in
/-- A scaling has the cross-ratios of its table. -/
theorem IsScaling.mul_mul_eq (h : IsScaling g L) (u u' : U) (w w' : W) :
    g u w' * g u' w * (L u {w} * L u' {w'}) = g u w * g u' w' * (L u {w'} * L u' {w}) := by
  obtain ⟨a, b, hL⟩ := h
  simp only [hL]
  ring

/-- When the speaker knows the state, a level of the recursion sends a scaling of `g` to a
scaling of `g` raised to the rationality. -/
theorem IsScaling.recurse (hα : 0 ≤ α) (h : IsScaling g L) :
    IsScaling (fun u w ↦ g u w ^ α) (recurse μ Kernel.id Measure.dirac α C L) := by
  obtain ⟨a, b, hL⟩ := h
  refine ⟨fun u ↦ a u ^ α * ENNReal.ofReal (Real.exp (-(α * C u))) /
      ∑ w', speaker α C L Measure.dirac w' {u} * μ {w'},
    fun w ↦ b w ^ α / (∑ u', L u' {w} ^ α * ENNReal.ofReal (Real.exp (-(α * C u')))) * μ {w},
    fun u w ↦ ?_⟩
  rw [recurse_id_dirac, listener_apply_singleton]
  conv_lhs => rw [speaker_dirac_eq_ofWeights, Kernel.ofWeights_apply_singleton, hL,
    ENNReal.mul_rpow_of_nonneg _ _ hα, ENNReal.mul_rpow_of_nonneg _ _ hα]
  simp only [div_eq_mul_inv, speaker_dirac_eq_ofWeights]
  ring

theorem IsScaling.iterate_recurse (hα : 0 ≤ α) (h : IsScaling g L) (n : ℕ) :
    IsScaling (fun u w ↦ g u w ^ α ^ n)
      ((RSA.recurse μ Kernel.id Measure.dirac α C)^[n] L) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simpa only [← ENNReal.rpow_mul, pow_succ] using ih.recurse hα (μ := μ) (C := C)

/-- The literal listener is a scaling of the truth table. -/
theorem isScaling_literalListener [IsFiniteMeasure μ] (sem : U → Set W) :
    IsScaling (fun u ↦ (sem u).indicator 1) (literalListener μ sem) :=
  ⟨fun u ↦ (μ (sem u))⁻¹, fun w ↦ μ {w}, fun u w ↦ by
    by_cases h : w ∈ sem u
    · simp [literalListener_apply_singleton μ sem h, h]
    · simp [literalListener_apply_singleton_of_notMem μ sem h, h]⟩

/-- When the speaker knows the state, every level of the recursion from the literal listener is
a scaling of the truth table. -/
theorem isScaling_iterate_recurse_literalListener [IsFiniteMeasure μ] (hα : 0 < α)
    (sem : U → Set W) (n : ℕ) :
    IsScaling (fun u ↦ (sem u).indicator 1)
      ((recurse μ Kernel.id Measure.dirac α C)^[n] (literalListener μ sem)) := by
  have h := (isScaling_literalListener (μ := μ) sem).iterate_recurse hα.le (μ := μ) (C := C) n
  convert h using 3 with u w
  by_cases hw : w ∈ sem u
  · simp [hw]
  · simp [hw, ENNReal.zero_rpow_of_pos (pow_pos hα n)]

end RSA
