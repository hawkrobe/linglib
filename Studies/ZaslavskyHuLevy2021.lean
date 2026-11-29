module

public import Linglib.Pragmatics.RSA.Listener
public import Linglib.Pragmatics.RSA.Speaker
public import Linglib.Core.InformationTheory.Entropy.Tilted

/-!
# Zaslavsky, Hu and Levy (2021): The rational speech act recursion as alternating maximization

A speaker `S` produces an utterance for each meaning and a listener `L` infers a meaning from each
utterance, the meanings having a prior `P`. The utility of an utterance `u` for a meaning `m`
against a listener is `log L(m | u) - C(u)`, where `C` is a cost of utterances. The tradeoff of a
speaker and a listener is

  `H_S(U | M) + α 𝔼_S[V_L]`,

the conditional entropy of the speaker's utterance given the meaning, plus `α` times the
expectation of the utility when the meaning is drawn from the prior and the utterance from the
speaker.

Each step of the rational speech act recursion maximizes the tradeoff in one argument. Against a
fixed listener the softmax speaker has the greatest tradeoff among all speakers, and against a
fixed speaker the Bayesian listener has the greatest tradeoff among all listeners. The speaker's
step exchanges expected utility for entropy, so the expected utility can decrease along the
recursion although the tradeoff does not.

## Main definitions

* `ZaslavskyHuLevy2021.utility`: the utility of an utterance for a meaning against a listener.
* `ZaslavskyHuLevy2021.expectedUtility`: the expectation of the utility.
* `ZaslavskyHuLevy2021.condEntropy`: the conditional entropy of the speaker.
* `ZaslavskyHuLevy2021.tradeoff`: the tradeoff of a speaker and a listener.

## Implementation notes

* The utility, its expectation and the tradeoff take values in the extended reals. A listener
  that gives a meaning no mass at an utterance makes the utility `⊥` there, and a speaker that
  gives weight to such an utterance has tradeoff `⊥`. The two results therefore compare with
  every speaker and every listener, with no condition on their supports.
* The speaker's result is stated for `0 < α` and for a listener under which every meaning has
  positive mass at some utterance, which makes the softmax speaker a Markov kernel.

## TODO

* The speaker's result at `α = 0`, where the tradeoff is the conditional entropy and the softmax
  speaker is uniform.
* The fixed points of the recursion are stationary points of the tradeoff.
* The recursion preserves the zeros of the lexicon.
* The variant of the tradeoff with the entropy of the speaker's marginal utterance distribution,
  which is a rate-distortion functional.

## References

* [zaslavsky-hu-levy-2021]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace ZaslavskyHuLevy2021

section Sums

variable {ι : Type*}

private theorem coe_finset_sum (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

private theorem sum_coe_mul_of_ne (s : Finset ι) {c : ι → ℝ} {x : ι → EReal}
    (hbot : ∀ i ∈ s, c i ≠ 0 → x i ≠ ⊥) (htop : ∀ i ∈ s, c i ≠ 0 → x i ≠ ⊤) :
    ∑ i ∈ s, (c i : EReal) * x i = ((∑ i ∈ s, c i * (x i).toReal : ℝ) : EReal) := by
  rw [coe_finset_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hc : c i = 0
  · simp [hc]
  · rw [EReal.coe_mul, EReal.coe_toReal (htop i hi hc) (hbot i hi hc)]

private theorem sum_coe_mul_eq_bot (s : Finset ι) {c : ι → ℝ} {x : ι → EReal} {j : ι}
    (hj : j ∈ s) (hc : 0 < c j) (hx : x j = ⊥) : ∑ i ∈ s, (c i : EReal) * x i = ⊥ := by
  classical
  rw [← Finset.add_sum_erase s _ hj, hx, EReal.coe_mul_bot_of_pos hc, EReal.bot_add]

private theorem coe_mul_ne_top {α : ℝ} (hα : 0 ≤ α) {x : EReal} (hx : x ≠ ⊤) :
    (α : EReal) * x ≠ ⊤ := by
  induction x with
  | bot =>
    rcases hα.eq_or_lt with rfl | h
    · simp
    · rw [EReal.coe_mul_bot_of_pos h]; exact bot_ne_top
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  | top => exact absurd rfl hx

private theorem coe_mul_ne_bot {α : ℝ} {x : EReal} (hx : x ≠ ⊤) (hx' : x ≠ ⊥) :
    (α : EReal) * x ≠ ⊥ := by
  lift x to ℝ using ⟨hx, hx'⟩
  rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

end Sums

variable {M U : Type*} [MeasurableSpace M] [MeasurableSpace U]

/-! ### The tradeoff -/

section Tradeoff

/-- The utility of the utterance `u` for the meaning `m` against the listener `L`,
`log L(m | u) - C(u)`. -/
noncomputable def utility (C : U → ℝ) (L : Kernel U M) (m : M) (u : U) : EReal :=
  ENNReal.log (L u {m}) - (C u : EReal)

section Utility

variable {C : U → ℝ} {L : Kernel U M} {m : M} {u : U}

theorem utility_ne_top [IsFiniteKernel L] : utility C L m u ≠ ⊤ := by
  rw [utility, sub_eq_add_neg, ← EReal.coe_neg]
  exact EReal.add_ne_top (by simp [measure_ne_top]) (EReal.coe_ne_top _)

theorem utility_eq_bot_iff : utility C L m u = ⊥ ↔ L u {m} = 0 := by
  rw [utility, sub_eq_add_neg, ← EReal.coe_neg, EReal.add_eq_bot_iff]
  simp

theorem toReal_utility [IsFiniteKernel L] (h : L u {m} ≠ 0) :
    (utility C L m u).toReal = Real.log ((L u).real {m}) - C u := by
  rw [utility, ENNReal.log_pos_real h (measure_ne_top _ _), ← EReal.coe_sub, EReal.toReal_coe,
    measureReal_def]

end Utility

variable [Fintype M] [Fintype U] (P : Measure M) (C : U → ℝ) (α : ℝ)

/-- The expectation of the utility when the meaning is drawn from the prior `P` and the utterance
from the speaker `S`. -/
noncomputable def expectedUtility (S : Kernel M U) (L : Kernel U M) : EReal :=
  ∑ m, ∑ u, ((P.real {m} * (S m).real {u} : ℝ) : EReal) * utility C L m u

/-- The conditional entropy of the speaker's utterance given the meaning. -/
noncomputable def condEntropy (S : Kernel M U) : ℝ := ∑ m, P.real {m} * Hm[S m]

/-- The tradeoff of a speaker and a listener, the conditional entropy of the speaker plus `α`
times the expected utility. -/
noncomputable def tradeoff (S : Kernel M U) (L : Kernel U M) : EReal :=
  (condEntropy P S : EReal) + (α : EReal) * expectedUtility P C S L

variable {P C α} {S : Kernel M U} {L : Kernel U M} {m : M} {u : U}

theorem expectedUtility_eq_bot (hw : P.real {m} * (S m).real {u} ≠ 0)
    (hV : utility C L m u = ⊥) : expectedUtility P C S L = ⊥ := by
  classical
  have hpos : 0 < P.real {m} * (S m).real {u} :=
    lt_of_le_of_ne (mul_nonneg measureReal_nonneg measureReal_nonneg) (Ne.symm hw)
  rw [expectedUtility, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
    sum_coe_mul_eq_bot Finset.univ (Finset.mem_univ u) hpos hV, EReal.bot_add]

theorem expectedUtility_eq [IsFiniteKernel L]
    (hbot : ∀ m u, P.real {m} * (S m).real {u} ≠ 0 → utility C L m u ≠ ⊥) :
    expectedUtility P C S L =
      ((∑ m, ∑ u, P.real {m} * (S m).real {u} * (utility C L m u).toReal : ℝ) : EReal) := by
  rw [expectedUtility, coe_finset_sum]
  exact Finset.sum_congr rfl fun m _ ↦
    sum_coe_mul_of_ne _ (fun u _ h ↦ hbot m u h) fun u _ _ ↦ utility_ne_top

theorem tradeoff_eq_bot (hα : 0 < α) (hw : P.real {m} * (S m).real {u} ≠ 0)
    (hV : utility C L m u = ⊥) : tradeoff P C α S L = ⊥ := by
  rw [tradeoff, expectedUtility_eq_bot hw hV, EReal.coe_mul_bot_of_pos hα, EReal.add_bot]

theorem tradeoff_eq [IsFiniteKernel L]
    (hbot : ∀ m u, P.real {m} * (S m).real {u} ≠ 0 → utility C L m u ≠ ⊥) :
    tradeoff P C α S L = ((∑ m, P.real {m} *
      (∑ u, (S m).real {u} * (α * (utility C L m u).toReal) + Hm[S m]) : ℝ) : EReal) := by
  rw [tradeoff, expectedUtility_eq hbot, ← EReal.coe_mul, ← EReal.coe_add, condEntropy,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by ring

end Tradeoff

variable [Fintype M] [Fintype U] [MeasurableSingletonClass M] [MeasurableSingletonClass U]
  {P : Measure M} {C : U → ℝ} {α : ℝ} {S : Kernel M U} {L : Kernel U M}

/-! ### The speaker's step -/

section Speaker

/-- The greatest tradeoff a speaker can have at the meaning `m` against the listener `L`, the
logarithm of the sum of `exp (α V_L(m, u))` over the utterances. -/
noncomputable def rowValue (α : ℝ) (C : U → ℝ) (L : Kernel U M) (m : M) : ℝ :=
  Real.log (∑ u, (EReal.exp ((α : EReal) * utility C L m u)).toReal)

theorem tradeoff_le [IsFiniteKernel L] [IsMarkovKernel S] (hα : 0 < α) :
    tradeoff P C α S L ≤ ((∑ m, P.real {m} * rowValue α C L m : ℝ) : EReal) := by
  by_cases hbot : ∃ m u, P.real {m} * (S m).real {u} ≠ 0 ∧ utility C L m u = ⊥
  · obtain ⟨m, u, hw, hV⟩ := hbot
    rw [tradeoff_eq_bot hα hw hV]
    exact bot_le
  simp only [not_exists, not_and] at hbot
  rw [tradeoff_eq hbot, EReal.coe_le_coe_iff]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rcases eq_or_ne (P.real {m}) 0 with hm | hm
  · simp [hm]
  have htop : ∀ u, (α : EReal) * utility C L m u ≠ ⊤ := fun u ↦
    coe_mul_ne_top hα.le utility_ne_top
  have hac : S m ≪ Kernel.softmax (fun m u ↦ (α : EReal) * utility C L m u) m := by
    rw [Measure.absolutelyContinuous_iff_forall_singleton]
    intro u hu
    by_contra hS
    have hV : utility C L m u ≠ ⊥ := hbot m u (mul_ne_zero hm
      ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hS))
    exact Kernel.softmax_apply_singleton_ne_zero
      (score := fun m u ↦ (α : EReal) * utility C L m u) (w := m) (u := u)
      (coe_mul_ne_bot utility_ne_top hV) htop hu
  have key := integral_toReal_add_measureEntropy_le_log_sum_exp
    (score := fun m u ↦ (α : EReal) * utility C L m u) htop hac
  rw [integral_fintype .of_finite] at key
  simp only [smul_eq_mul, EReal.toReal_mul, EReal.toReal_coe] at key
  exact mul_le_mul_of_nonneg_left key measureReal_nonneg

theorem tradeoff_speaker [IsFiniteKernel L] (hα : 0 < α) (hL : ∀ m, ∃ u, L u {m} ≠ 0) :
    tradeoff P C α (RSA.speaker α C L Measure.dirac) L =
      ((∑ m, P.real {m} * rowValue α C L m : ℝ) : EReal) := by
  have := RSA.isMarkovKernel_speaker_dirac hα.le C L hL
  have hbot : ∀ m u, P.real {m} * (RSA.speaker α C L Measure.dirac m).real {u} ≠ 0 →
      utility C L m u ≠ ⊥ := fun m u hw hV ↦
    right_ne_zero_of_mul hw (by
      rw [measureReal_def, RSA.speaker_dirac_apply_singleton_eq_zero hα
        (utility_eq_bot_iff.1 hV), ENNReal.toReal_zero])
  rw [tradeoff_eq hbot]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  have htop : ∀ u, (α : EReal) * utility C L m u ≠ ⊤ := fun u ↦
    coe_mul_ne_top hα.le utility_ne_top
  have hS : RSA.speaker α C L Measure.dirac =
      Kernel.softmax fun m u ↦ (α : EReal) * utility C L m u :=
    RSA.speaker_dirac_eq_softmax α C L
  have key := toReal_klDiv_softmax_add_measureEntropy
    (q := RSA.speaker α C L Measure.dirac m)
    (score := fun m u ↦ (α : EReal) * utility C L m u) (a := m) htop (by rw [hS])
  rw [integral_fintype .of_finite] at key
  simp only [smul_eq_mul, EReal.toReal_mul, EReal.toReal_coe] at key
  rw [← hS, klDiv_self, ENNReal.toReal_zero, zero_add] at key
  rw [rowValue]
  linarith

/-- Against a fixed listener, no speaker has a greater tradeoff than the softmax speaker. -/
theorem tradeoff_le_tradeoff_speaker [IsFiniteKernel L] [IsMarkovKernel S] (hα : 0 < α)
    (hL : ∀ m, ∃ u, L u {m} ≠ 0) :
    tradeoff P C α S L ≤ tradeoff P C α (RSA.speaker α C L Measure.dirac) L :=
  (tradeoff_le hα).trans_eq (tradeoff_speaker hα hL).symm

end Speaker

/-! ### The listener's step -/

section Listener

/-- Against a fixed speaker, no listener has a greater expected utility than the Bayesian
listener. -/
theorem expectedUtility_le_listener [IsFiniteMeasure P] [IsMarkovKernel S] [IsMarkovKernel L] :
    expectedUtility P C S L ≤ expectedUtility P C S (RSA.listener P S) := by
  by_cases hbot : ∃ m u, P.real {m} * (S m).real {u} ≠ 0 ∧ utility C L m u = ⊥
  · obtain ⟨m, u, hw, hV⟩ := hbot
    rw [expectedUtility_eq_bot hw hV]
    exact bot_le
  simp only [not_exists, not_and] at hbot
  have hne : ∀ {m u}, P.real {m} * (S m).real {u} ≠ 0 → P {m} ≠ 0 ∧ S m {u} ≠ 0 := fun h ↦
    ⟨fun h0 ↦ left_ne_zero_of_mul h (by rw [measureReal_def, h0, ENNReal.toReal_zero]),
      fun h0 ↦ right_ne_zero_of_mul h (by rw [measureReal_def, h0, ENNReal.toReal_zero])⟩
  have hL0 : ∀ m u, P.real {m} * (S m).real {u} ≠ 0 → L u {m} ≠ 0 := fun m u hw ↦
    mt utility_eq_bot_iff.2 (hbot m u hw)
  have hstar0 : ∀ m u, P.real {m} * (S m).real {u} ≠ 0 → RSA.listener P S u {m} ≠ 0 :=
    fun m u hw ↦ RSA.listener_apply_singleton_ne_zero (hne hw).1 (hne hw).2
  rw [expectedUtility_eq hbot,
    expectedUtility_eq fun m u hw ↦ mt utility_eq_bot_iff.1 (hstar0 m u hw),
    EReal.coe_le_coe_iff, ← sub_nonneg, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  have hterm : ∀ m u, P.real {m} * (S m).real {u} *
      ((utility C (RSA.listener P S) m u).toReal - (utility C L m u).toReal) =
      (⇑S ∘ₘ P).real {u} * ((RSA.listener P S u).real {m} *
        Real.log ((RSA.listener P S u).real {m} / (L u).real {m})) := by
    intro m u
    rw [← mul_assoc, RSA.comp_real_mul_listener_real]
    rcases eq_or_ne (P.real {m} * (S m).real {u}) 0 with h | h
    · rw [h, zero_mul, zero_mul]
    · rw [toReal_utility (hstar0 m u h), toReal_utility (hL0 m u h), sub_sub_sub_cancel_right,
        Real.log_div ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 (hstar0 m u h))
          ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 (hL0 m u h))]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  rw [← Finset.mul_sum]
  rcases eq_or_ne ((⇑S ∘ₘ P) {u}) 0 with hQ | hQ
  · rw [measureReal_def, hQ, ENNReal.toReal_zero, zero_mul]
  · have := RSA.isProbabilityMeasure_listener P S hQ
    have hac : RSA.listener P S u ≪ L u := by
      rw [Measure.absolutelyContinuous_iff_forall_singleton]
      intro m hm
      by_contra h
      obtain ⟨hP, hS⟩ := RSA.ne_zero_of_listener_apply_singleton_ne_zero h
      exact hL0 m u (mul_ne_zero ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hP)
        ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hS)) hm
    rw [← toReal_klDiv_eq_sum_log_div hac]
    exact mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg

/-- Against a fixed speaker, no listener has a greater tradeoff than the Bayesian listener. -/
theorem tradeoff_le_tradeoff_listener [IsFiniteMeasure P] [IsMarkovKernel S] [IsMarkovKernel L]
    (hα : 0 ≤ α) : tradeoff P C α S L ≤ tradeoff P C α S (RSA.listener P S) :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left expectedUtility_le_listener
    (EReal.coe_nonneg.2 hα))

end Listener

end ZaslavskyHuLevy2021
