module

public import Linglib.Pragmatics.OptimalAssertion.Misleading

/-!
# Benz (2006): Utility and Relevance of Answers

[benz-2006] asks which answers an expert should give an inquirer who wants an Italian newspaper
and can go to the station or to the Palace, succeeding where the place has one. The expert's
expected utility of an answer is his probability that the place the inquirer then goes to has
one. This file states the paper's examples on `SupportProblem`.

The inquirer thinks the station the likelier place, and the Palace the likelier one if the
Palace has been supplied with foreign newspapers. An expert who is certain that it has been
supplied, and thinks the Palace at least as likely as the station, answers optimally by saying
so. An expert who thinks the station likelier misleads her with the same answer: it sends her to
the Palace. The two experts share no optimal answer, although the inquirer's decision problem is
the same, and the answers they are certain of are the same when their priors have the same null
sets. So a rule that chooses answers from the decision problem and the admissible answers alone
gives a non-optimal answer for one of them.

When the expert is certain that both places have newspapers, every answer he is certain of is
optimal. The value of sample information, which compares the best action after an answer with
the action the inquirer would take without it, is zero for the answer that the station has
newspapers and positive for the answer that the Palace has them.

## Implementation notes

The worlds are left abstract, with the propositions that each place has Italian newspapers and
that the Palace has been supplied as parameters. The answers are those of the examples, with
saying nothing as the answer true everywhere.

## TODO

The comparison with the relevance of a proposition to a hypothesis as a log-likelihood ratio,
and the argumentative decision functions, are not formalized.

## References

* [benz-2006]
* [van-rooy-2003b]
-/

@[expose] public section

namespace Benz2006

open MeasureTheory ProbabilityTheory SupportProblem Inquisitive.Proposition

/-- The places where the inquirer may go for an Italian newspaper. -/
inductive Place
  | station
  | palace
  deriving DecidableEq, Fintype

instance : Nonempty Place := ⟨.station⟩

/-- The answers of the examples: saying nothing, that the Palace has been supplied with foreign
newspapers, and that there are Italian newspapers at the station, at the Palace, and at both. -/
inductive Answer
  | nothing
  | supplied
  | station
  | palace
  | both

variable {W : Type*} [MeasurableSpace W] (has : Place → Set W) (N : Set W) (pE pE' pI : Measure W)

/-- The proposition each answer expresses. -/
def meaning : Answer → Set W
  | .nothing => Set.univ
  | .supplied => N
  | .station => has .station
  | .palace => has .palace
  | .both => has .station ∩ has .palace

/-- The support problem of the newspaper examples: going to a place is worth `1` where it has
Italian newspapers and `0` elsewhere, and the answers are costless. -/
noncomputable def news : SupportProblem W Answer Place where
  expert := pE
  inquirer := pI
  meaning := meaning has N
  utility w a := (has a).indicator 1 w
  cost := 0

variable {has N pE pE' pI} {r : Answer → Place} {f : Answer} [DiscreteMeasurableSpace W]

private theorem integral_utility (μ : Measure W) (a : Place) :
    ∫ w, (news has N pE pI).utility w a ∂μ = μ.real (has a) :=
  integral_indicator_one .of_discrete

private theorem cond_real (μ : Measure W) (s t : Set W) :
    μ[|s].real t = (μ.real s)⁻¹ * μ.real (s ∩ t) := by
  simp only [measureReal_def, cond_apply .of_discrete, ENNReal.toReal_mul, ENNReal.toReal_inv]

theorem expectedUtility_news (r : Answer → Place) (f : Answer) :
    (news has N pE pI).expectedUtility r f = pE.real (has (r f)) := by
  rw [expectedUtility, integral_utility]
  exact sub_zero _

theorem isOptimal_news_iff : (news has N pE pI).IsOptimal r f ↔ (news has N pE pI).Admissible f ∧
    ∀ f', (news has N pE pI).Admissible f' → pE.real (has (r f')) ≤ pE.real (has (r f)) :=
  ⟨fun h ↦ ⟨h.admissible, by simpa only [expectedUtility_news] using h.expectedUtility_le⟩,
    fun h ↦ ⟨h.1, by simpa only [expectedUtility_news] using h.2⟩⟩

theorem isMisleading_news_iff :
    (news has N pE pI).IsMisleading r f ↔ ∃ a, pE.real (has (r f)) < pE.real (has a) := by
  simp only [IsMisleading, integral_utility]
  rfl

theorem response_eq [IsFiniteMeasure pI] (hr : (news has N pE pI).IsResponse r) {a b : Place}
    (hab : a ≠ b)
    (h : pI.real (meaning has N f ∩ has a) < pI.real (meaning has N f ∩ has b)) : r f = b := by
  by_contra hne
  have hra : r f = a := by cases a <;> cases b <;> cases hrf : r f <;> simp_all
  have h1 : (pI.real (meaning has N f))⁻¹ * pI.real (meaning has N f ∩ has b) ≤
      (pI.real (meaning has N f))⁻¹ * pI.real (meaning has N f ∩ has a) := by
    have := hr f b
    rwa [hra, value, value, integral_utility, integral_utility, cond_real, cond_real] at this
  have hpos : 0 < pI.real (meaning has N f) :=
    (measureReal_nonneg.trans_lt h).trans_le (measureReal_mono Set.inter_subset_left)
  exact h.not_ge (le_of_mul_le_mul_left h1 (inv_pos.2 hpos))

theorem response_supplied [IsFiniteMeasure pI] (hr : (news has N pE pI).IsResponse r)
    (hI : pI.real (N ∩ has .station) < pI.real (N ∩ has .palace)) : r .supplied = .palace :=
  response_eq (f := .supplied) (a := .station) (b := .palace) hr nofun hI

theorem response_nothing [IsFiniteMeasure pI] (hr : (news has N pE pI).IsResponse r)
    (hI : pI.real (has .palace) < pI.real (has .station)) : r .nothing = .station :=
  response_eq (f := .nothing) (a := .palace) (b := .station) hr nofun
    (by simpa only [meaning, Set.univ_inter] using hI)

/-! ### Partial answers -/

/-- (6): the expert who thinks the Palace at least as likely as the station to have Italian
newspapers answers optimally that the Palace has been supplied. -/
theorem isOptimal_supplied [IsFiniteMeasure pI] (hr : (news has N pE pI).IsResponse r)
    (hI : pI.real (N ∩ has .station) < pI.real (N ∩ has .palace))
    (hE : pE.real (has .station) ≤ pE.real (has .palace))
    (hN : (news has N pE pI).Admissible .supplied) :
    (news has N pE pI).IsOptimal r .supplied := by
  refine isOptimal_news_iff.2 ⟨hN, fun f' _ ↦ ?_⟩
  rw [response_supplied hr hI]
  cases r f' with
  | station => exact hE
  | palace => exact le_rfl

/-- (7): the expert who thinks the station likelier misleads the inquirer by answering that the
Palace has been supplied. -/
theorem isMisleading_supplied [IsFiniteMeasure pI] (hr : (news has N pE pI).IsResponse r)
    (hI : pI.real (N ∩ has .station) < pI.real (N ∩ has .palace))
    (hE : pE.real (has .palace) < pE.real (has .station)) :
    (news has N pE pI).IsMisleading r .supplied :=
  isMisleading_news_iff.2 ⟨.station, by rwa [response_supplied hr hI]⟩

/-- The two experts share no optimal answer, although the inquirer's decision problem is the
same. -/
theorem not_exists_isOptimal [IsFiniteMeasure pI] (hr : (news has N pE pI).IsResponse r)
    (hI : pI.real (N ∩ has .station) < pI.real (N ∩ has .palace))
    (hI' : pI.real (has .palace) < pI.real (has .station))
    (hE : pE.real (has .station) < pE.real (has .palace))
    (hE' : pE'.real (has .palace) < pE'.real (has .station))
    (hN : (news has N pE pI).Admissible .supplied) :
    ¬ ∃ f, (news has N pE pI).IsOptimal r f ∧ (news has N pE' pI).IsOptimal r f := by
  rintro ⟨f, h, h'⟩
  have h1 := (isOptimal_news_iff.1 h).2 .supplied hN
  have h2 := (isOptimal_news_iff.1 h').2 .nothing (.of_forall fun _ ↦ trivial)
  rw [response_supplied hr hI] at h1
  rw [response_nothing hr hI'] at h2
  cases hrf : r f with
  | station => rw [hrf] at h1; exact hE.not_ge h1
  | palace => rw [hrf] at h2; exact hE'.not_ge h2

/-! ### Relevance -/

/-- (9): when the expert is certain that both places have Italian newspapers, every answer he is
certain of is optimal. -/
theorem isOptimal_of_admissible_both (hboth : (news has N pE pI).Admissible .both)
    (hf : (news has N pE pI).Admissible f) : (news has N pE pI).IsOptimal r f := by
  have key (a : Place) : pE.real (has a) = pE.real Set.univ :=
    measureReal_congr <| Filter.eventuallyEqSet_univ.2 <| hboth.mono fun w hw ↦ by
      cases a
      · exact hw.1
      · exact hw.2
  exact isOptimal_news_iff.2 ⟨hf, fun f' _ ↦ by rw [key, key]⟩

theorem valueOfSampleInformation_station :
    valueOfSampleInformation (news has N pE pI).utility pI .station (has .station) = 0 := by
  refine sub_eq_zero.2 (le_antisymm (ciSup_le fun a ↦ ?_) (integral_le_decisionValue _ _))
  have h : pI[|has .station].real (has .station) = pI[|has .station].real Set.univ :=
    measureReal_congr (Filter.eventuallyEqSet_univ.2 (ae_cond_mem .of_discrete))
  rw [integral_utility, integral_utility, h]
  exact measureReal_mono (Set.subset_univ _)

/-- The answer that the Palace has Italian newspapers has positive value of sample information
for an inquirer who would go to the station, when she is not certain that the station has them
if the Palace does. -/
theorem valueOfSampleInformation_palace_pos
    (h : pI.real (has .palace ∩ has .station) < pI.real (has .palace)) :
    0 < valueOfSampleInformation (news has N pE pI).utility pI .station (has .palace) := by
  have hpos : 0 < pI.real (has .palace) := measureReal_nonneg.trans_lt h
  have h1 := integral_le_decisionValue (U := (news has N pE pI).utility) pI[|has .palace] .palace
  rw [integral_utility, cond_real, Set.inter_self] at h1
  rw [valueOfSampleInformation, integral_utility, cond_real]
  have : 0 < (pI.real (has .palace))⁻¹ *
      (pI.real (has .palace) - pI.real (has .palace ∩ has .station)) :=
    mul_pos (inv_pos.2 hpos) (sub_pos.2 h)
  linarith [mul_sub (pI.real (has .palace))⁻¹ (pI.real (has .palace))
    (pI.real (has .palace ∩ has .station))]

end Benz2006
