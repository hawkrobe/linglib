module

public import Linglib.Pragmatics.OptimalAssertion.Game
public import Linglib.Pragmatics.OptimalAssertion.Interpretation

/-!
# Benz and van Rooij (2007): Optimal Assertions, and What They Implicate

[benz-vanrooij-2007] embed a dialogue in the decision problem of an inquirer and take the expert
who answers her to choose, among the answers he is certain of, one of greatest expected utility
given how she will act on it. This file states two of the paper's cases on
`SupportProblem`.

Asked where Italian wine can be bought, the expert may answer that it can be bought at the
station, at the Bijenkorf, or at both, and the inquirer goes to one of the two places and
succeeds if it sells the wine. Each of the three answers resolves her decision problem, so
whichever of them the expert is certain of is optimal: the mention-some answers are as good as
the exhaustive one. When the expert's prior is the inquirer's conditioned on what he has learned,
his optimal answers and her response are a perfect Bayesian equilibrium of the signaling game
whose states are what he may have learned.

For the numerals, the worlds are the numbers of children who came, the answer `n` means that at
least `n` came, and the worth of an answer at a world is the probability the inquirer gives the
world after it. From the answer `n` the inquirer infers that exactly `n` came, under any prior
that gives every world positive probability, such as the uniform one of the paper's table.

With two kinds of world, a costless plain form true in both and a costly form specific to each,
the inquirer guesses the usual world after the plain form. The plain form is then read as the
usual world and the costly form for the unusual world as that world, and the costly form for the
usual world is optimal nowhere.

## Implementation notes

The worlds of the wine example are left abstract, with the propositions that each place sells
the wine as parameters. For the numerals, the action an answer induces is taken to be its
meaning, as the paper assumes.

## TODO

The petrol example is not formalized.

## References

* [benz-vanrooij-2007]
-/

@[expose] public section

namespace BenzVanRooij2007

open MeasureTheory ProbabilityTheory SupportProblem Inquisitive.Proposition

/-! ### Mention-some answers -/

/-- The places where the inquirer may go for Italian wine. -/
inductive Place
  | station
  | bijenkorf

/-- (6): the answers that wine can be bought at the station, at the Bijenkorf, and at both. -/
inductive Answer
  | station
  | bijenkorf
  | both

section Wine

variable {W : Type*} [MeasurableSpace W] (sells : Place → Set W) (pE pI : Measure W)

/-- The support problem of the wine example: going to a place is worth `1` where it sells the
wine and `0` elsewhere, and the answers are costless. -/
noncomputable def wine : SupportProblem W Answer Place where
  expert := pE
  inquirer := pI
  meaning
    | .station => sells .station
    | .bijenkorf => sells .bijenkorf
    | .both => sells .station ∩ sells .bijenkorf
  utility w a := (sells a).indicator 1 w
  cost := 0

variable {sells pE pI}

instance [h : IsFiniteMeasure pE] : IsFiniteMeasure (wine sells pE pI).expert := h

instance [h : IsFiniteMeasure pI] : IsFiniteMeasure (wine sells pE pI).inquirer := h

theorem isResolved_wine (f : Answer) :
    IsResolved (wine sells pE pI).utility ((wine sells pE pI).meaning f) := by
  have key : ∀ a, ∀ b, ∀ w ∈ sells a, (sells b).indicator (1 : W → ℝ) w ≤ (sells a).indicator 1 w :=
    fun a b w hw ↦ by
      rw [Set.indicator_of_mem hw]
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) w
  cases f
  · exact ⟨.station, fun b w hw ↦ key _ b w hw⟩
  · exact ⟨.bijenkorf, fun b w hw ↦ key _ b w hw⟩
  · exact ⟨.station, fun b w hw ↦ key _ b w hw.1⟩

/-- Whichever of the three answers the expert is certain of is optimal: a mention-some answer is
as good as the exhaustive one. -/
theorem isOptimal_wine [Finite W] [DiscreteMeasurableSpace W] [IsFiniteMeasure pE]
    [IsFiniteMeasure pI] (hac : pE ≪ pI) {r : Answer → Place}
    (hr : (wine sells pE pI).IsResponse r) {f : Answer} (hf : (wine sells pE pI).Admissible f) :
    (wine sells pE pI).IsOptimal r f :=
  isOptimal_of_isResolved (S := wine sells pE pI) hac hr hf (isResolved_wine f) fun _ _ ↦ le_rfl

/-- Whatever the expert may have learned, a strategy that gives an optimal answer at each of his
information states is, with the inquirer's response, a perfect Bayesian equilibrium of the
signaling game. -/
theorem isPerfectBayesian_wine [Finite W] [DiscreteMeasurableSpace W] [IsFiniteMeasure pI]
    {T : Type*} [MeasurableSpace T] [Finite T] [DiscreteMeasurableSpace T] {info : T → Set W}
    {p : Measure T} [IsFiniteMeasure p] {r : Answer → Place}
    (hr : (wine sells pI pI).IsResponse r) {σ : T → Answer}
    (hσ : ∀ t, ((wine sells pI pI).cond (info t)).IsOptimal r (σ t)) :
    ((wine sells pI pI).game info p).IsPerfectBayesian
      (fun t ↦ {f | ((wine sells pI pI).cond (info t)).Admissible f}) σ r :=
  isPerfectBayesian_game (fun t ↦ ⟨σ t, (hσ t).admissible, fun _ _ ↦ le_rfl,
    Admissible.integral_utility_le (S := (wine sells pI pI).cond (info t))
      (cond_expert_absolutelyContinuous _ _) hr (hσ t).admissible (isResolved_wine (σ t))⟩) hσ

end Wine

/-! ### Numerals -/

section Numerals

variable (μ : Measure (Fin 4))

/-- The support problem of the numerals: the world `w` is that `w + 1` children came, the answer
`n` means that at least `n + 1` came, and an answer is worth at a world the probability the
inquirer gives the world after it. -/
noncomputable def numerals : SupportProblem (Fin 4) (Fin 4) (Set (Fin 4)) where
  expert := μ
  inquirer := μ
  meaning := Set.Ici
  utility w a := μ[|a].real {w}
  cost := 0

variable {μ} [IsFiniteMeasure μ]

instance : IsFiniteMeasure (numerals μ).inquirer := ‹IsFiniteMeasure μ›

/-- From a numeral the inquirer infers that exactly that many came. -/
theorem prag_numerals (hμ : ∀ w, μ {w} ≠ 0) (n : Fin 4) :
    (numerals μ).prag (numerals μ).meaning n = {n} := by
  ext w
  rw [mem_prag_iff_forall_measure_le (S := numerals μ) (fun _ _ ↦ rfl) rfl (hμ w),
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hw, h⟩ ↦ (hw : n ≤ w).antisymm' (not_lt.1 fun hlt ↦ ?_), ?_⟩
  · exact (measure_lt_measure_of_ssubset hμ (measure_ne_top μ _)
      ((Set.Ici_ssubset_Ici).2 hlt)).not_ge (h w Set.self_mem_Ici)
  · rintro rfl
    exact ⟨Set.self_mem_Ici, fun m hm ↦ measure_mono (Set.Ici_subset_Ici.2 hm)⟩

end Numerals

/-! ### The division of pragmatic labour -/

/-- The two kinds of world of the example: the usual one and the unusual one. -/
inductive World
  | usual
  | unusual
  deriving DecidableEq

/-- The three forms: a plain one true in both worlds, and one specific to each. -/
inductive Form
  | plain
  | usual
  | unusual

instance : MeasurableSpace World := ⊤

instance : DiscreteMeasurableSpace World := ⟨fun _ ↦ trivial⟩

section Labour

variable (μ : Measure World) (c : ℝ)

/-- The support problem of the example: the inquirer guesses the world, the plain form is
costless and each specific form costs `c`. -/
noncomputable def labour : SupportProblem World Form World where
  expert := μ
  inquirer := μ
  meaning
    | .plain => Set.univ
    | .usual => {.usual}
    | .unusual => {.unusual}
  utility w a := ({a} : Set World).indicator 1 w
  cost
    | .plain => 0
    | _ => c

/-- The inquirer's guess after each form. -/
def response : Form → World
  | .plain => .usual
  | .usual => .usual
  | .unusual => .unusual

variable {μ c}

theorem isResponse_response [IsFiniteMeasure μ] (h : μ {.unusual} ≤ μ {.usual}) :
    (labour μ c).IsResponse response := fun f a ↦ by
  simp only [SupportProblem.value, labour, integral_indicator_one MeasurableSet.of_discrete,
    measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [cond_apply .of_discrete, cond_apply .of_discrete]
  refine mul_le_mul' le_rfl ?_
  cases f <;> cases a <;> simp [response, h]

/-- With a cost between `0` and `1` for the specific forms, the plain form is read as the usual
world and the form specific to the unusual world as that world, and the form specific to the
usual world is never optimal. -/
theorem prag_labour (h0 : 0 < c) (h1 : c < 1) :
    (labour μ c).prag response .plain = {.usual} ∧
      (labour μ c).prag response .unusual = {.unusual} ∧
      (labour μ c).prag response .usual = ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext w
  · refine ⟨fun hw ↦ ?_, ?_⟩
    · obtain ⟨-, h⟩ := hw
      cases w
      · rfl
      · have := h .unusual rfl
        simp [labour, response, Set.indicator] at this
        linarith
    · rintro rfl
      refine ⟨trivial, fun f' _ ↦ ?_⟩
      cases f' <;> simp [labour, response, Set.indicator] <;> linarith
  · refine ⟨fun hw ↦ hw.1, ?_⟩
    rintro rfl
    refine ⟨rfl, fun f' _ ↦ ?_⟩
    cases f' <;> simp [labour, response, Set.indicator, h1.le]
  · simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hw, h⟩
    obtain rfl : w = .usual := hw
    have := h .plain trivial
    simp [labour, response, Set.indicator] at this
    linarith

end Labour

end BenzVanRooij2007
