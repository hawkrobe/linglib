module

public import Linglib.Pragmatics.OptimalAssertion.SupportProblem
public import Linglib.Pragmatics.SignalingGame.PerfectBayesian

/-!
# Support problems as signaling games

When the expert's prior is the inquirer's conditioned on what the expert has learned, a support
problem is one of a family, `S.cond t` for each proposition `t` he may have learned. The family
is a signaling game: the states are the expert's information states, the signals the answers and
the actions the inquirer's, each player's utility at a state being his expected utility in the
support problem of that state, `SupportProblem.game`.

Suppose that in each support problem of the family some admissible answer of least cost induces
an action of greatest expected utility. Then a strategy of the expert that gives an optimal answer
at every state, with the inquirer's response, is a perfect Bayesian equilibrium of the game in
which the expert gives only admissible answers, whatever the prior over his states. Every other
pair of strategies in which he gives only admissible answers is worth no more to either player at
any state.

## Main definitions

* `SupportProblem.cond`: the support problem of an expert who has learned a proposition.
* `SupportProblem.game`: the signaling game of a family of information states.

## Main results

* `SupportProblem.cond_expert_absolutelyContinuous`: every support problem of the family is well
  behaved.
* `SupportProblem.isPerfectBayesian_game`: optimal answers with the inquirer's response are a
  perfect Bayesian equilibrium.
* `SupportProblem.game_senderUtility_le`, `SupportProblem.game_receiverUtility_le`: no pair of
  strategies is worth more to either player at any state.

## Implementation notes

The information states are a family `info : T → Set W` and not the propositions of positive
probability themselves. The response `r` need not be the inquirer's best response to the meaning
of each answer: the hypothesis on the family is stated for whatever response is given.

## References

* [benz-vanrooij-2007]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SupportProblem

variable {W F A T : Type*} [MeasurableSpace W] (S : SupportProblem W F A) {r : F → A} {f f₀ : F}

variable {S} in
/-- Where some admissible answer of least cost induces an action of greatest expected utility
for the expert, so does every optimal answer. -/
theorem IsOptimal.integral_utility_le (h : S.IsOptimal r f) (hf₀ : S.Admissible f₀)
    (hcost : ∀ f', S.Admissible f' → S.cost f₀ ≤ S.cost f')
    (hbest : ∀ a, ∫ w, S.utility w a ∂S.expert ≤ ∫ w, S.utility w (r f₀) ∂S.expert) (a : A) :
    ∫ w, S.utility w a ∂S.expert ≤ ∫ w, S.utility w (r f) ∂S.expert := by
  have h1 := h.expectedUtility_le f₀ hf₀
  simp only [expectedUtility] at h1
  linarith [hcost f h.admissible, hbest a]

/-- The support problem of an expert who has learned the proposition `t`: his prior is the
inquirer's conditioned on `t`. -/
noncomputable def cond (t : Set W) : SupportProblem W F A := { S with expert := S.inquirer[|t] }

instance (t : Set W) : IsFiniteMeasure (S.cond t).expert :=
  inferInstanceAs (IsFiniteMeasure S.inquirer[|t])

instance (t : Set W) [h : IsFiniteMeasure S.inquirer] : IsFiniteMeasure (S.cond t).inquirer := h

/-- The support problem of an expert who has learned a proposition is well behaved. -/
theorem cond_expert_absolutelyContinuous (t : Set W) : (S.cond t).expert ≪ (S.cond t).inquirer :=
  cond_absolutelyContinuous

variable [MeasurableSpace T] (info : T → Set W) (p : Measure T)

/-- The signaling game of a family of information states of the expert: at a state each player's
utility of an answer and an action is his expected utility of them in the support problem of
that state. -/
noncomputable def game : SignalingGame T F A where
  prior := p
  senderUtility t f a := ∫ w, S.utility w a ∂S.inquirer[|info t] - S.cost f
  receiverUtility t _ a := ∫ w, S.utility w a ∂S.inquirer[|info t]

instance [h : IsFiniteMeasure p] : IsFiniteMeasure (S.game info p).prior := h

variable {S info p} {σ : T → F}
  (h : ∀ t, ∃ f₀, (S.cond (info t)).Admissible f₀ ∧
    (∀ f', (S.cond (info t)).Admissible f' → S.cost f₀ ≤ S.cost f') ∧
    ∀ a, ∫ w, S.utility w a ∂S.inquirer[|info t] ≤ ∫ w, S.utility w (r f₀) ∂S.inquirer[|info t])
  (hσ : ∀ t, (S.cond (info t)).IsOptimal r (σ t))
include h hσ

/-- Where each support problem of the family has an admissible answer of least cost that induces
an action of greatest expected utility, no answer and action are worth more to the inquirer at a
state than the expert's optimal answer and the response to it. -/
theorem game_receiverUtility_le (t : T) (f : F) (a : A) :
    (S.game info p).receiverUtility t f a ≤ (S.game info p).receiverUtility t (σ t) (r (σ t)) :=
  let ⟨_, hf₀, hcost, hbest⟩ := h t
  (hσ t).integral_utility_le hf₀ hcost hbest a

/-- Nor are an admissible answer and an action worth more to the expert. -/
theorem game_senderUtility_le (t : T) (hf : (S.cond (info t)).Admissible f) (a : A) :
    (S.game info p).senderUtility t f a ≤ (S.game info p).senderUtility t (σ t) (r (σ t)) := by
  obtain ⟨f₀, hf₀, hcost, hbest⟩ := h t
  have h1 : ∫ w, S.utility w (r f₀) ∂S.inquirer[|info t] - S.cost f₀ ≤
      ∫ w, S.utility w (r (σ t)) ∂S.inquirer[|info t] - S.cost (σ t) :=
    (hσ t).expectedUtility_le f₀ hf₀
  have h2 : S.cost f₀ ≤ S.cost f := hcost f hf
  simp only [game]
  linarith [hbest a]

/-- Optimal answers with the inquirer's response are a perfect Bayesian equilibrium of the game
in which the expert gives only admissible answers. -/
theorem isPerfectBayesian_game [Finite T] [DiscreteMeasurableSpace T] [IsFiniteMeasure p] :
    (S.game info p).IsPerfectBayesian (fun t ↦ {f | (S.cond (info t)).Admissible f}) σ r where
  sender t := isMaxOn_iff.2 fun f hf ↦ (hσ t).expectedUtility_le f hf
  receiver _ := isMaxOn_iff.2 fun a _ ↦
    setIntegral_mono_on (Integrable.of_finite).integrableOn (Integrable.of_finite).integrableOn
      .of_discrete fun t ht ↦ ht ▸ game_receiverUtility_le (p := p) h hσ t (σ t) a

end SupportProblem
