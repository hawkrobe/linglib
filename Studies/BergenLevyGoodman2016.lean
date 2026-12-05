module

public import Linglib.Pragmatics.RSA.Recursion
public import Linglib.Pragmatics.BidirectionalOT.DivisionOfLabour
public import Linglib.Core.Probability.UniformOn
public import Linglib.Pragmatics.RSA.Latent
public import Linglib.Pragmatics.RSA.Literal

/-!
# Bergen, Levy and Goodman (2016): Pragmatic reasoning through semantic inference

In the Rational Speech Act model a speaker of rationality `α` chooses an utterance by a softmax of
the listener's log probability of her meaning, less a cost, and a listener inverts the speaker by
Bayes' rule; the two alternate from a literal listener, who conditions the prior on the utterance's
meaning.

With *all* true of one world and *some* of both, a uniform prior and no cost, a listener who gives
the *all* world probability $p$ after *some* becomes one who gives it $p^α / (2 p^α + 1)$, so the
reciprocal $r = 1 / p$ becomes $r^α + 2$, starting from $2$. At rationality one it is
$2 (n + 1)$ at level $n$. When $α ≥ 1$ it grows by at least two a level, so the probability tends
to zero; when $α < 1$ it stays below $3^{1 / (1 - α)}$ at every level.

In the Horn game a cheap and a costly utterance are both true of a frequent and a rare meaning.
Two utterances the literal listener reads alike are read alike at every level of the recursion,
whatever their costs, so the model pairs neither with a meaning. Under lexical uncertainty the
speaker uses one of the lexica that refine each utterance's meaning, and the listener, unsure
which, inverts the speaker of each. She then finds the rare meaning likelier after the costly
utterance than after the cheap one, at every positive rationality. Each further level raises the
odds ratio of this association to the power `α`: the levels amplify it without bound when
$α > 1$, and no level strengthens it when $α ≤ 1$. The pairs of a form and a meaning that the
listener associates are the pairs weak bidirectional optimality takes to be super-optimal, the
unmarked form with the unmarked meaning and the marked form with the marked one.

## Implementation notes

The lexica are the nine pairs of refinements of the cheap and the costly utterance, each a
nonempty set of meanings, under a uniform prior; every lexicon keeps the null utterance true of
both meanings, so the speaker can always speak. The speaker knows the meaning. The paper simulates
the Horn game at one setting and reports the same behaviour at every rationality above one. Here
the first listener's association holds at every positive rationality, every prior favouring the
frequent meaning and every cost of the null utterance, and rationality one is the threshold for
its amplification by the further levels. The association is stated across utterances, as the rare
meaning's probability after the costly utterance against its probability after the cheap one, not
as the rare meaning's being the likelier one after the costly utterance. The proof reduces the
listener to the speakers' productions summed over the lexica and shows that the ratio of the
costly to the cheap utterance's production falls as the meaning's prior rises.

The paper does not mention bidirectional optimality; it relates the Horn game to the division of
pragmatic labour of [horn-1984], which [blutner-2000] derives. The orders on forms and meanings
are given by markedness, not computed from the costs and the prior.

## TODO

* The lexica the paper credits with the effect, those refining exactly one utterance, do not
  carry it alone: with only them and the semantic lexicon the inequality reverses at a
  rationality near 0.12 and a prior near 0.62 for the frequent meaning, numerically. A theorem
  should state this.
* Numerically the ratio also falls with the prior for more meanings and, between the cheapest and
  the costliest, for more synonyms; neither is proved.
* An odds ratio that tends to infinity does not by itself make either reading categorical; the
  limits of the listener's probabilities above rationality one are not proved.
* The ignorance implicature and compositional lexical uncertainty.

## References

* [bergen-levy-goodman-2016]
* [horn-1984]
* [blutner-2000]
-/

@[expose] public section

namespace BergenLevyGoodman2016

open MeasureTheory ProbabilityTheory RSA

/-! ### The specificity implicature

The paper's first example has *all* true of one world and *some* true of both, under a uniform
prior and no cost. -/

section Specificity

/-- The world in which all are so, and the world in which some but not all are. -/
inductive ScalarWorld where
  | all
  | someNotAll
  deriving DecidableEq, Fintype

instance : MeasurableSpace ScalarWorld := ⊤
instance : DiscreteMeasurableSpace ScalarWorld := ⟨fun _ ↦ trivial⟩

/-- The specific utterance and the general one. -/
inductive ScalarUtt where
  | all
  | some
  deriving DecidableEq, Fintype

instance : MeasurableSpace ScalarUtt := ⊤
instance : DiscreteMeasurableSpace ScalarUtt := ⟨fun _ ↦ trivial⟩

/-- *All* is true of its world, *some* of both. -/
def scalarSem : ScalarUtt → Set ScalarWorld
  | .all => {.all}
  | .some => Set.univ

/-- The listener at recursion level `n`. -/
noncomputable abbrev scalarListener (α : ℝ) (n : ℕ) : Kernel ScalarUtt ScalarWorld :=
  (recurse (uniformOn Set.univ) Kernel.id Measure.dirac α 0)^[n]
    (literalListener (uniformOn Set.univ) scalarSem)

private theorem sum_world (f : ScalarWorld → ℝ) : ∑ w, f w = f .all + f .someNotAll :=
  Fintype.sum_eq_add _ _ (by decide) (by rintro (_ | _) h <;> simp at h)

private theorem sum_utt (f : ScalarUtt → ℝ) : ∑ u, f u = f .all + f .some :=
  Fintype.sum_eq_add _ _ (by decide) (by rintro (_ | _) h <;> simp at h)

private theorem uniform_ne_zero (w : ScalarWorld) :
    uniformOn (Set.univ : Set ScalarWorld) {w} ≠ 0 :=
  uniformOn_univ_singleton_ne_zero w

variable {α : ℝ} (hα : 0 < α) (n : ℕ)
include hα

private theorem all_someNotAll_eq_zero : scalarListener α n .all {.someNotAll} = 0 :=
  not_not.1 fun h ↦ by
    simpa [scalarSem] using (iterate_recurse_literalListener_apply_singleton_ne_zero_iff hα n).1 h

private theorem all_someNotAll_real : (scalarListener α n .all).real {.someNotAll} = 0 := by
  rw [measureReal_def, all_someNotAll_eq_zero hα n, ENNReal.toReal_zero]

private theorem some_ne_zero (w : ScalarWorld) : scalarListener α n .some {w} ≠ 0 :=
  (iterate_recurse_literalListener_apply_singleton_ne_zero_iff hα n).2
    ⟨Set.mem_univ w, uniform_ne_zero w⟩

private theorem isProbabilityMeasure_some : IsProbabilityMeasure (scalarListener α n .some) :=
  (eq_zero_or_isProbabilityMeasure _).resolve_left fun h ↦
    some_ne_zero hα n .all (by rw [h]; rfl)

private theorem some_someNotAll : (scalarListener α n .some).real {.someNotAll} =
    1 - (scalarListener α n .some).real {.all} := by
  have := isProbabilityMeasure_some hα n
  have h : ∑ w, (scalarListener α n .some).real {w} = 1 := by simp
  rw [sum_world] at h
  linarith

private theorem some_all_pos : 0 < (scalarListener α n .some).real {.all} :=
  ENNReal.toReal_pos (some_ne_zero hα n .all) (measure_ne_top _ _)

private theorem some_all_lt_one : (scalarListener α n .some).real {.all} < 1 := by
  have := ENNReal.toReal_pos (some_ne_zero hα n .someNotAll) (measure_ne_top _ _)
  rw [← measureReal_def, some_someNotAll hα n] at this
  linarith

private theorem all_all : (scalarListener α n .all).real {.all} = 1 := by
  have : IsProbabilityMeasure (scalarListener α n .all) :=
    (eq_zero_or_isProbabilityMeasure _).resolve_left fun h ↦
      (iterate_recurse_literalListener_apply_singleton_ne_zero_iff (C := 0) (sem := scalarSem)
        (u := .all) (w := .all) hα n).2 ⟨rfl, uniform_ne_zero _⟩ (by rw [h]; rfl)
  have h : ∑ w, (scalarListener α n .all).real {w} = 1 := by simp
  rwa [sum_world, all_someNotAll_real hα n, add_zero] at h

-- the table of (8)–(11), p. 20:16, at any rationality
theorem scalarListener_succ_some_all :
    (scalarListener α (n + 1) .some).real {.all} =
      (scalarListener α n .some).real {.all} ^ α /
        (2 * (scalarListener α n .some).real {.all} ^ α + 1) := by
  have hp := some_all_pos hα n
  have hp1 := some_all_lt_one hα n
  have hx := Real.rpow_pos_of_pos hp α
  have hq : 0 < 1 - (scalarListener α n .some).real {.all} := by linarith
  have hy := Real.rpow_pos_of_pos hq α
  have hL (u : ScalarUtt) (w : ScalarWorld) : (scalarListener α n u {w} ^ α).toReal =
      (scalarListener α n u).real {w} ^ α := by rw [← ENNReal.toReal_rpow, measureReal_def]
  have hs₁ : (speaker α 0 (scalarListener α n) Measure.dirac ScalarWorld.all).real {.some} =
      (scalarListener α n .some).real {.all} ^ α /
        (1 + (scalarListener α n .some).real {.all} ^ α) := by
    rw [speaker_dirac_zero_real_singleton hα.le, sum_utt]
    simp only [hL, all_all hα n, Real.one_rpow]
  have hs₂ : (speaker α 0 (scalarListener α n) Measure.dirac ScalarWorld.someNotAll).real {.some} =
      1 := by
    rw [speaker_dirac_zero_real_singleton hα.le, sum_utt]
    simp only [hL, all_someNotAll_real hα n, some_someNotAll hα n]
    rw [Real.zero_rpow hα.ne', zero_add, div_self hy.ne']
  rw [show scalarListener α (n + 1) = _ from Function.iterate_succ_apply' _ _ _, recurse_id_dirac,
    listener_real_singleton, sum_world, uniformOn_univ_real_singleton,
    uniformOn_univ_real_singleton, hs₁, hs₂]
  rw [show Fintype.card ScalarWorld = 2 from rfl]
  field_simp
  ring

omit hα in
private theorem scalarListener_zero_some_all : (scalarListener α 0 .some).real {.all} = 1 / 2 := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set ScalarWorld)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ ⟨.all, trivial⟩
  rw [show scalarListener α 0 = literalListener (uniformOn Set.univ) scalarSem from rfl,
    literalListener_real_singleton (uniformOn Set.univ) scalarSem (u := .some) (w := .all)
      (Set.mem_univ _), uniformOn_univ_real_singleton, show scalarSem .some = Set.univ from rfl,
    probReal_univ, show Fintype.card ScalarWorld = 2 from rfl]
  norm_num

-- Figure 2
theorem scalarListener_one_some_all :
    (scalarListener α 1 .some).real {.all} = (1 / 2 : ℝ) ^ α / (2 * (1 / 2 : ℝ) ^ α + 1) := by
  rw [scalarListener_succ_some_all hα 0, scalarListener_zero_some_all]

-- the table in reciprocal form
theorem inv_scalarListener_succ_some_all :
    ((scalarListener α (n + 1) .some).real {.all})⁻¹ =
      ((scalarListener α n .some).real {.all})⁻¹ ^ α + 2 := by
  have hx := Real.rpow_pos_of_pos (some_all_pos hα n) α
  rw [scalarListener_succ_some_all hα n, Real.inv_rpow (some_all_pos hα n).le, inv_div, add_div,
    mul_div_assoc, div_self hx.ne', mul_one, one_div, add_comm]

omit hα in
-- at rationality one the reciprocal grows by two a level
theorem inv_scalarListener_some_all :
    ((scalarListener 1 n .some).real {.all})⁻¹ = 2 * (n + 1) := by
  induction n with
  | zero => rw [scalarListener_zero_some_all]; norm_num
  | succ n ih =>
    rw [inv_scalarListener_succ_some_all one_pos, ih, Real.rpow_one]
    push_cast
    ring

-- the inequality closing the table of (8)–(11), p. 20:16, at a rationality of at least one
theorem scalarListener_succ_some_all_lt (hα1 : 1 ≤ α) :
    (scalarListener α (n + 1) .some).real {.all} < (scalarListener α n .some).real {.all} := by
  refine (inv_lt_inv₀ (some_all_pos hα n) (some_all_pos hα (n + 1))).1 ?_
  rw [inv_scalarListener_succ_some_all hα n]
  linarith [Real.self_le_rpow_of_one_le
    ((one_le_inv₀ (some_all_pos hα n)).2 (some_all_lt_one hα n).le) hα1]

-- at a rationality of at least one the reciprocal grows by at least two a level
theorem le_inv_scalarListener_some_all (hα1 : 1 ≤ α) :
    2 * ((n : ℝ) + 1) ≤ ((scalarListener α n .some).real {.all})⁻¹ := by
  induction n with
  | zero => rw [scalarListener_zero_some_all]; norm_num
  | succ n ih =>
    have h1 : 1 ≤ ((scalarListener α n .some).real {.all})⁻¹ := by
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [inv_scalarListener_succ_some_all hα n]
    push_cast
    linarith [Real.self_le_rpow_of_one_le h1 hα1]

open Filter Topology in
/-- The specificity implicature is categorical in the limit at a rationality of at least one: the
probability that *some* means *all* tends to zero with the level. -/
theorem tendsto_scalarListener_some_all (hα1 : 1 ≤ α) :
    Tendsto (fun n ↦ (scalarListener α n .some).real {.all}) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun n : ℕ ↦ (2 * ((n : ℝ) + 1))⁻¹) (fun _ ↦ measureReal_nonneg)
    (fun n ↦ ?_) ?_
  · simpa using inv_anti₀ (by positivity) (le_inv_scalarListener_some_all hα n hα1)
  · simp_rw [mul_inv]
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2⁻¹ : ℝ)

-- below rationality one the reciprocal is bounded: categorical at no level and not in the limit
theorem inv_scalarListener_some_all_le (hα1 : α < 1) :
    ((scalarListener α n .some).real {.all})⁻¹ ≤ 3 ^ (1 - α)⁻¹ := by
  have h1 : 0 < 1 - α := sub_pos.2 hα1
  have hc1 : 1 ≤ ((3 : ℝ) ^ (1 - α)⁻¹) ^ α := by
    rw [← Real.rpow_mul (by norm_num)]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hc : 3 * ((3 : ℝ) ^ (1 - α)⁻¹) ^ α = 3 ^ (1 - α)⁻¹ := by
    rw [← Real.rpow_mul (by norm_num), mul_comm, ← Real.rpow_add_one (by norm_num)]
    congr 1
    field_simp
    ring
  induction n with
  | zero =>
    rw [scalarListener_zero_some_all]
    calc ((1 : ℝ) / 2)⁻¹ ≤ 3 ^ (1 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) ((one_le_inv₀ h1).2 (by linarith))
  | succ n ih =>
    rw [inv_scalarListener_succ_some_all hα n]
    have := Real.rpow_le_rpow (inv_nonneg.2 (some_all_pos hα n).le) ih hα.le
    linarith

end Specificity

/-! ### The Horn game -/

/-- The frequent and the rare meaning. -/
inductive Meaning where
  | freq
  | rare
  deriving DecidableEq, Fintype

instance : MeasurableSpace Meaning := ⊤
instance : DiscreteMeasurableSpace Meaning := ⟨fun _ ↦ trivial⟩

/-- The cheap and the costly utterance, and the null utterance, true of both meanings. -/
inductive Utterance where
  | short
  | long
  | null
  deriving DecidableEq, Fintype

instance : MeasurableSpace Utterance := ⊤
instance : DiscreteMeasurableSpace Utterance := ⟨fun _ ↦ trivial⟩

/-- A refinement of an utterance true of both meanings keeps both or one of them. -/
inductive Refinement where
  | both
  | freq
  | rare
  deriving DecidableEq, Fintype, Inhabited

instance : MeasurableSpace Refinement := ⊤
instance : DiscreteMeasurableSpace Refinement := ⟨fun _ ↦ trivial⟩

/-- The meanings a refinement keeps. -/
def Refinement.den : Refinement → Set Meaning
  | .both => Set.univ
  | .freq => {.freq}
  | .rare => {.rare}

theorem Refinement.den_injective : Function.Injective Refinement.den := by
  intro a b h
  have hf := Set.ext_iff.1 h .freq
  have hr := Set.ext_iff.1 h .rare
  cases a <;> cases b <;> simp [den] at hf hr ⊢

theorem Refinement.range_den : Set.range Refinement.den = {D | D.Nonempty} := by
  ext D
  refine ⟨?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · rintro ⟨r, rfl⟩
    cases r
    exacts [⟨.freq, trivial⟩, ⟨.freq, rfl⟩, ⟨.rare, rfl⟩]
  by_cases hf : Meaning.freq ∈ D <;> by_cases hr : Meaning.rare ∈ D
  · exact ⟨.both, Set.ext fun m ↦ by cases m <;> simp [den, hf, hr]⟩
  · exact ⟨.freq, Set.ext fun m ↦ by cases m <;> simp [den, hf, hr]⟩
  · exact ⟨.rare, Set.ext fun m ↦ by cases m <;> simp [den, hf, hr]⟩
  · cases m <;> contradiction

/-- A lexicon refines the meanings of the cheap and of the costly utterance. -/
abbrev Lexicon := Refinement × Refinement

/-- The meanings of the utterances in a lexicon. -/
def sem (ℒ : Lexicon) : Utterance → Set Meaning
  | .short => ℒ.1.den
  | .long => ℒ.2.den
  | .null => Set.univ

/-- The semantic lexicon, in which both utterances are true of both meanings. -/
def base : Lexicon := (.both, .both)

variable (α : ℝ) (C : Utterance → ℝ) (μ : Measure Meaning)

/-- The literal listener (26) conditions the prior on the meaning of the utterance in a
lexicon. -/
noncomputable def L0 (ℒ : Lexicon) : Kernel Utterance Meaning := literalListener μ (sem ℒ)

instance (ℒ : Lexicon) : IsFiniteKernel (L0 μ ℒ) := inferInstanceAs (IsFiniteKernel (listener _ _))

/-- The speaker (27)–(28) knows the meaning and addresses the literal listener of her lexicon. -/
noncomputable def S1 (ℒ : Lexicon) : Kernel Meaning Utterance :=
  speaker α C (L0 μ ℒ) Measure.dirac

instance (ℒ : Lexicon) : IsFiniteKernel (S1 α C μ ℒ) :=
  inferInstanceAs (IsFiniteKernel (speaker _ _ _ _))

/-- The listener under lexical uncertainty (29) inverts the speaker of each lexicon, against the
prior over meanings and a uniform prior over the lexica. -/
noncomputable def L1 : Kernel Utterance (Meaning × Lexicon) :=
  listener (μ.prod (uniformOn Set.univ)) fun p ↦ S1 α C μ p.2 p.1

instance : IsFiniteKernel (L1 α C μ) := inferInstanceAs (IsFiniteKernel (listener _ _))

/-! ### Without lexical uncertainty -/

/-- Without lexical uncertainty the cheap and the costly utterance are interpreted
alike at every level of the recursion, whatever their costs, the rationality and the prior. -/
theorem iterate_recurse_short_eq_long (n : ℕ) :
    (RSA.recurse μ Kernel.id Measure.dirac α C)^[n] (L0 μ base) .short =
      (RSA.recurse μ Kernel.id Measure.dirac α C)^[n] (L0 μ base) .long :=
  iterate_recurse_apply_eq_of_apply_eq (listener_apply_eq_of_apply_singleton_eq_mul one_ne_zero
    ENNReal.one_ne_top fun w ↦ by simp [truthful_apply_singleton, sem, base, Refinement.den]) n

/-! ### Under lexical uncertainty -/

/-- The probability that the speaker produces an utterance at a meaning, summed over the
lexica. -/
noncomputable def production (w : Meaning) (u : Utterance) : ℝ :=
  ∑ ℒ : Lexicon, (S1 α C μ ℒ w).real {u}

-- (29): the first listener's odds ratio is that of the productions
theorem oddsRatio_L1_fst [IsFiniteMeasure μ] {w w' : Meaning} (hw : μ {w} ≠ 0) (hw' : μ {w'} ≠ 0)
    (u u' : Utterance) :
    oddsRatio (fun u w ↦ ((L1 α C μ).fst u).real {w}) u u' w w' =
      oddsRatio (production α C μ) w w' u u' := by
  have hc : (Fintype.card Lexicon : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hp (w : Meaning) (u : Utterance) :
      ∑ ℒ, (uniformOn (Set.univ : Set Lexicon)).real {ℒ} * (S1 α C μ ℒ w).real {u} =
        (Fintype.card Lexicon : ℝ)⁻¹ * production α C μ w u := by
    simp only [uniformOn_univ_real_singleton, production, Finset.mul_sum]
  rw [L1, oddsRatio_listener_prod_fst μ _ _ hw hw']
  simp only [hp]
  exact oddsRatio_mul_left (f := production α C μ) (fun _ ↦ (Fintype.card Lexicon : ℝ)⁻¹) hc hc

/-- The weight the speaker at `w` gives an utterance meaning `D`: the literal listener's
probability of `w`, to the power of the rationality. -/
noncomputable def weight (w : Meaning) (D : Set Meaning) : ℝ :=
  D.indicator (fun _ ↦ (μ.real {w} / μ.real D) ^ α) w

theorem S1_real_singleton (hα : 0 < α) [IsFiniteMeasure μ] (ℒ : Lexicon) (w : Meaning)
    (u : Utterance) :
    (S1 α C μ ℒ w).real {u} = weight α μ w (sem ℒ u) * Real.exp (-(α * C u)) /
      ∑ u', weight α μ w (sem ℒ u') * Real.exp (-(α * C u')) :=
  speaker_literalListener_dirac_real_singleton hα C μ (sem ℒ) w u

theorem weight_univ (w : Meaning) :
    weight α μ w Set.univ = (μ.real {w} / μ.real Set.univ) ^ α :=
  Set.indicator_of_mem (Set.mem_univ w) _

theorem weight_singleton_self [IsFiniteMeasure μ] {w : Meaning} (hw : μ {w} ≠ 0) :
    weight α μ w {w} = 1 := by
  rw [weight, Set.indicator_of_mem (Set.mem_singleton w),
    div_self (show μ.real {w} ≠ 0 from (ENNReal.toReal_pos hw (measure_ne_top _ _)).ne'),
    Real.one_rpow]

theorem weight_singleton_of_ne {w w' : Meaning} (h : w ≠ w') : weight α μ w {w'} = 0 :=
  Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 h) _

private theorem sum_utterance (f : Utterance → ℝ) : ∑ u, f u = f .short + f .long + f .null := by
  rw [show (Finset.univ : Finset Utterance) = {.short, .long, .null} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

theorem production_short (hα : 0 < α) [IsFiniteMeasure μ] (w : Meaning) :
    production α C μ w .short = ∑ ℒ : Lexicon,
      weight α μ w ℒ.1.den * Real.exp (-(α * C .short)) /
        (weight α μ w ℒ.1.den * Real.exp (-(α * C .short)) +
          weight α μ w ℒ.2.den * Real.exp (-(α * C .long)) +
            weight α μ w Set.univ * Real.exp (-(α * C .null))) := by
  simp only [production, S1_real_singleton α C μ hα, sum_utterance]
  rfl

theorem production_long (hα : 0 < α) [IsFiniteMeasure μ] (w : Meaning) :
    production α C μ w .long = ∑ ℒ : Lexicon,
      weight α μ w ℒ.2.den * Real.exp (-(α * C .long)) /
        (weight α μ w ℒ.1.den * Real.exp (-(α * C .short)) +
          weight α μ w ℒ.2.den * Real.exp (-(α * C .long)) +
            weight α μ w Set.univ * Real.exp (-(α * C .null))) := by
  simp only [production, S1_real_singleton α C μ hα, sum_utterance]
  rfl

private theorem sum_meaning (f : Meaning → ℝ) : ∑ m, f m = f .freq + f .rare :=
  Fintype.sum_eq_add Meaning.freq Meaning.rare (by decide) fun m hm ↦ by cases m <;> simp at hm

theorem production_pos (hα : 0 < α) [IsFiniteMeasure μ] {w : Meaning} (hw : μ {w} ≠ 0)
    (u : Utterance) : 0 < production α C μ w u :=
  Finset.sum_pos' (fun _ _ ↦ measureReal_nonneg) ⟨base, Finset.mem_univ _, ENNReal.toReal_pos
    ((speaker_literalListener_dirac_apply_singleton_ne_zero_iff hα C μ _ _ _).2
      ⟨by cases u <;> exact Set.mem_univ w, hw⟩) (measure_ne_top _ _)⟩

private theorem L1_fst_real_pos (hα : 0 < α) [IsFiniteMeasure μ] {w : Meaning} (hw : μ {w} ≠ 0)
    (u : Utterance) : 0 < (L1 α C μ u).fst.real {w} :=
  ENNReal.toReal_pos ((listener_prod_fst_apply_singleton_ne_zero_iff μ _ _ u w).2
    ⟨hw, base, uniformOn_univ_singleton_ne_zero _,
      (speaker_literalListener_dirac_apply_singleton_ne_zero_iff hα C μ _ _ _).2
        ⟨by cases u <;> exact Set.mem_univ w, hw⟩⟩) (measure_ne_top _ _)

private theorem L1_fst_real_rare_add_freq (hα : 0 < α) [IsFiniteMeasure μ] (hf : μ {.freq} ≠ 0)
    (u : Utterance) : (L1 α C μ u).fst.real {.rare} + (L1 α C μ u).fst.real {.freq} = 1 := by
  have : IsProbabilityMeasure (L1 α C μ u) :=
    isProbabilityMeasure_listener_of_ne_zero _ _ (w := (.freq, base))
      (by rw [Measure.prod_apply_singleton]
          exact mul_ne_zero hf (uniformOn_univ_singleton_ne_zero _))
      ((speaker_literalListener_dirac_apply_singleton_ne_zero_iff hα C μ _ _ _).2
        ⟨by cases u <;> simp [sem, base, Refinement.den], hf⟩)
  have h : ∑ m, (L1 α C μ u).fst.real {m} = 1 := by simp
  rwa [sum_meaning, add_comm] at h

/-! ### The inequality

Write `s`, `l` and `m` for the cost weights `exp (-(α * C u))` of the cheap, the costly and the null
utterance, and `t` for the weight `(μ {w} / μ univ) ^ α` that the speaker at `w` gives the
unrefined meaning against her own. Her production of the cheap utterance, summed over the lexica,
is `s * B s l m t`, and her production of the costly one is `l * B l s m t`, the same with the two
cost weights exchanged. The two differ by `B l s m t = B s l m t + (s - l) * E s l m t`, so the
ratio of the productions is `l / s * (1 + (s - l) * E s l m t / B s l m t)`. As `t` grows,
`(s + t * m) * E s l m t` falls and `(s + t * m) * B s l m t` rises, term by term, and so the
ratio falls. -/

section Inequality

/-- A production at a meaning of weight `t`, summed over the lexica and divided by the cost weight
`s` of its utterance, whose rival has cost weight `l`. -/
private noncomputable def B (s l m t : ℝ) : ℝ :=
  (s + m)⁻¹ + (s + l + m)⁻¹ + (s + t * m)⁻¹ + (s + l + t * m)⁻¹ + (s + t * (l + m))⁻¹ +
    t * (l + t * (s + m))⁻¹

/-- The difference of the two productions' `B`, divided by `s - l`. -/
private noncomputable def E (s l m t : ℝ) : ℝ :=
  ((l + m) * (s + m))⁻¹ + ((l + t * m) * (s + t * m))⁻¹ +
    (1 - t) ^ 2 * ((l + t * (s + m)) * (s + t * (l + m)))⁻¹

variable {s l m x y : ℝ}

private theorem B_swap (hs : 0 < s) (hl : 0 < l) (hm : 0 < m) (hx : 0 < x) :
    B l s m x = B s l m x + (s - l) * E s l m x := by
  unfold B E
  field_simp
  ring

private theorem mul_E_le (hl : 0 < l) (hls : l < s) (hm : 0 < m) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1) :
    (s + y * m) * E s l m y ≤ (s + x * m) * E s l m x := by
  have hs : 0 < s := hl.trans hls
  have hy0 : 0 < y := hx.trans_le hxy
  have h₁ : (s + y * m) * (((l + m) * (s + m))⁻¹ + ((l + y * m) * (s + y * m))⁻¹) ≤
      (s + x * m) * (((l + m) * (s + m))⁻¹ + ((l + x * m) * (s + x * m))⁻¹) := by
    have h : (s + x * m) * (((l + m) * (s + m))⁻¹ + ((l + x * m) * (s + x * m))⁻¹) -
        (s + y * m) * (((l + m) * (s + m))⁻¹ + ((l + y * m) * (s + y * m))⁻¹) =
        (y - x) * m * (((l + x * m) * (l + y * m))⁻¹ - ((l + m) * (s + m))⁻¹) := by
      field_simp
      ring
    have : ((l + m) * (s + m))⁻¹ ≤ ((l + x * m) * (l + y * m))⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr <;> nlinarith)
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hxy) hm.le) (sub_nonneg.2 this)]
  have h₂ : (s + y * m) * ((1 - y) ^ 2 * ((l + y * (s + m)) * (s + y * (l + m)))⁻¹) ≤
      (s + x * m) * ((1 - x) ^ 2 * ((l + x * (s + m)) * (s + x * (l + m)))⁻¹) := by
    have ha : (s + y * m) / (l + y * (s + m)) ≤ (s + x * m) / (l + x * (s + m)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hxy) (show 0 ≤ s * (s + m) - m * l by nlinarith)]
    have hb : (s + y * (l + m))⁻¹ ≤ (s + x * (l + m))⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr)
    have hc : (1 - y) ^ 2 ≤ (1 - x) ^ 2 := by nlinarith
    calc _ = (1 - y) ^ 2 * ((s + y * m) / (l + y * (s + m)) * (s + y * (l + m))⁻¹) := by
          field_simp
      _ ≤ (1 - x) ^ 2 * ((s + x * m) / (l + x * (s + m)) * (s + x * (l + m))⁻¹) := by
          gcongr
      _ = _ := by field_simp
  unfold E
  linarith

private theorem mul_B_lt (hl : 0 < l) (hls : l < s) (hm : 0 < m) (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ 1) :
    (s + x * m) * B s l m x < (s + y * m) * B s l m y := by
  have hs : 0 < s := hl.trans hls
  have hy0 : 0 < y := hx.trans hxy
  have h₁ : (s + x * m) * ((s + m)⁻¹ + (s + l + m)⁻¹) < (s + y * m) * ((s + m)⁻¹ + (s + l + m)⁻¹) :=
    mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  have h₂ : (s + x * m) * (s + x * m)⁻¹ = (s + y * m) * (s + y * m)⁻¹ := by
    rw [mul_inv_cancel₀ (by positivity), mul_inv_cancel₀ (by positivity)]
  have h₃ : (s + x * m) * (s + l + x * m)⁻¹ ≤ (s + y * m) * (s + l + y * m)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hxy.le) hm.le) hl.le]
  have hP (t : ℝ) (ht : t ≤ 1) : l + t * (s + m) ≤ s + t * (l + m) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hls.le) (sub_nonneg.2 ht)]
  have h₄ : (s + x * m) * ((s + x * (l + m))⁻¹ + x * (l + x * (s + m))⁻¹) ≤
      (s + y * m) * ((s + y * (l + m))⁻¹ + y * (l + y * (s + m))⁻¹) := by
    have h : (s + y * m) * ((s + y * (l + m))⁻¹ + y * (l + y * (s + m))⁻¹) -
        (s + x * m) * ((s + x * (l + m))⁻¹ + x * (l + x * (s + m))⁻¹) =
        (y - x) * ((l * s + l * m * (x + y) + x * y * m * (s + m)) /
            ((l + x * (s + m)) * (l + y * (s + m))) -
          l * s / ((s + x * (l + m)) * (s + y * (l + m)))) := by
      field_simp
      ring
    have : l * s / ((s + x * (l + m)) * (s + y * (l + m))) ≤
        (l * s + l * m * (x + y) + x * y * m * (s + m)) /
          ((l + x * (s + m)) * (l + y * (s + m))) :=
      div_le_div₀ (by positivity)
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
        (by positivity)
        (mul_le_mul (hP x (hxy.le.trans hy)) (hP y hy) (by positivity) (by positivity))
    nlinarith [mul_nonneg (sub_nonneg.2 hxy.le) (sub_nonneg.2 this)]
  unfold B
  linarith

private theorem B_pos (hs : 0 < s) (hl : 0 < l) (hm : 0 < m) (hx : 0 < x) : 0 < B s l m x := by
  unfold B; positivity

private theorem E_pos (hs : 0 < s) (hl : 0 < l) (hm : 0 < m) (hx : 0 < x) : 0 < E s l m x := by
  have : 0 ≤ (1 - x) ^ 2 := sq_nonneg _
  unfold E; positivity

-- the ratio of the two productions falls as the meaning's weight grows
private theorem ratio_strictAntiOn (hl : 0 < l) (hls : l < s) (hm : 0 < m) :
    StrictAntiOn (fun t ↦ B l s m t / B s l m t) (Set.Ioc 0 1) := by
  intro x ⟨hx, _⟩ y ⟨hy0, hy⟩ hxy
  have hs : 0 < s := hl.trans hls
  have hBx := B_pos hs hl hm hx
  have hBy := B_pos hs hl hm hy0
  have hK := mul_E_le hl hls hm hx hxy.le hy
  have hM := mul_B_lt hl hls hm hx hxy hy
  have key : E s l m y * B s l m x < E s l m x * B s l m y := by
    have h := mul_lt_mul_of_pos_of_nonneg hK hM (mul_pos (by positivity) (E_pos hs hl hm hy0))
      (mul_pos (by positivity) hBy).le
    have h' : (s + y * m) * (s + x * m) * (E s l m y * B s l m x) <
        (s + y * m) * (s + x * m) * (E s l m x * B s l m y) := by convert h using 1 <;> ring
    exact lt_of_mul_lt_mul_left h' (by positivity)
  beta_reduce
  rw [div_lt_div_iff₀ hBy hBx, B_swap hs hl hm hx, B_swap hs hl hm hy0]
  nlinarith [mul_pos (sub_pos.2 hls) (sub_pos.2 key)]

end Inequality

private theorem sum_refinement (f : Refinement → ℝ) :
    ∑ r, f r = f .both + f .freq + f .rare := by
  rw [show (Finset.univ : Finset Refinement) = {.both, .freq, .rare} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

private theorem real_univ_pos [IsFiniteMeasure μ] {w : Meaning} (hw : μ {w} ≠ 0) :
    0 < μ.real Set.univ :=
  (ENNReal.toReal_pos hw (measure_ne_top _ _)).trans_le (measureReal_mono (Set.subset_univ _))

private theorem production_eq (hα : 0 < α) [IsFiniteMeasure μ] {w : Meaning} (hw : μ {w} ≠ 0)
    {s l m t : ℝ} (hs : Real.exp (-(α * C .short)) = s) (hl : Real.exp (-(α * C .long)) = l)
    (hm : Real.exp (-(α * C .null)) = m) (ht : weight α μ w Set.univ = t) :
    production α C μ w .short = s * B s l m t ∧ production α C μ w .long = l * B l s m t := by
  have hs0 : 0 < s := hs ▸ Real.exp_pos _
  have hl0 : 0 < l := hl ▸ Real.exp_pos _
  have hm0 : 0 < m := hm ▸ Real.exp_pos _
  have ht0 : 0 < t := ht ▸ (weight_univ α μ w).symm ▸ Real.rpow_pos_of_pos
    (div_pos (ENNReal.toReal_pos hw (measure_ne_top _ _)) (real_univ_pos μ hw)) _
  rw [production_short α C μ hα, production_long α C μ hα]
  simp only [Fintype.sum_prod_type, sum_refinement, Refinement.den, ht, hs, hl, hm]
  cases w
  · simp only [weight_singleton_self α μ hw,
      weight_singleton_of_ne α μ (by decide : Meaning.freq ≠ .rare), zero_mul, zero_div, add_zero,
      zero_add, one_mul]
    constructor <;>
    · unfold B
      field_simp
      ring
  · simp only [weight_singleton_self α μ hw,
      weight_singleton_of_ne α μ (by decide : Meaning.rare ≠ .freq), zero_mul, zero_div, add_zero,
      zero_add, one_mul]
    constructor <;>
    · unfold B
      field_simp
      ring

-- the M-implicature as an odds ratio
theorem one_lt_oddsRatio_L1_fst (hα : 0 < α) (hC : C .short < C .long) [IsFiniteMeasure μ]
    (hμ : μ {.rare} < μ {.freq}) (hr : μ {.rare} ≠ 0) :
    1 < oddsRatio (fun u w ↦ ((L1 α C μ).fst u).real {w}) .long .short .rare .freq := by
  have hf : μ {.freq} ≠ 0 := (zero_le.trans_lt hμ).ne'
  rw [oddsRatio_L1_fst α C μ hr hf, oddsRatio,
    one_lt_div (mul_pos (production_pos α C μ hα hr .short) (production_pos α C μ hα hf .long))]
  obtain ⟨hFS, hFL⟩ := production_eq α C μ hα hf rfl rfl rfl rfl
  obtain ⟨hrS, hrL⟩ := production_eq α C μ hα hr rfl rfl rfl rfl
  rw [hFS, hFL, hrS, hrL]
  set s := Real.exp (-(α * C .short))
  set l := Real.exp (-(α * C .long))
  set m := Real.exp (-(α * C .null))
  have hl : 0 < l := Real.exp_pos _
  have hm : 0 < m := Real.exp_pos _
  have hls : l < s := Real.exp_lt_exp.2 (by nlinarith)
  have hs : 0 < s := hl.trans hls
  have hU := real_univ_pos μ hf
  have hfr : μ.real {.rare} < μ.real {.freq} :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 hμ
  have hr0 : 0 < μ.real {.rare} := ENNReal.toReal_pos hr (measure_ne_top _ _)
  have htr : 0 < weight α μ .rare Set.univ := by
    rw [weight_univ]; exact Real.rpow_pos_of_pos (div_pos hr0 hU) _
  have htrF : weight α μ .rare Set.univ < weight α μ .freq Set.univ := by
    rw [weight_univ, weight_univ]
    exact Real.rpow_lt_rpow (div_pos hr0 hU).le (div_lt_div_of_pos_right hfr hU) hα
  have htF : weight α μ .freq Set.univ ≤ 1 := by
    rw [weight_univ]
    exact Real.rpow_le_one (div_pos (hr0.trans hfr) hU).le
      ((div_le_one hU).2 (measureReal_mono (Set.subset_univ _))) hα.le
  have key := ratio_strictAntiOn hl hls hm ⟨htr, htrF.le.trans htF⟩ ⟨htr.trans htrF, htF⟩ htrF
  beta_reduce at key
  set tF := weight α μ .freq Set.univ
  set tr := weight α μ .rare Set.univ
  rw [div_lt_div_iff₀ (B_pos hs hl hm (htr.trans htrF)) (B_pos hs hl hm htr)] at key
  nlinarith [mul_lt_mul_of_pos_left key (mul_pos hs hl)]

/-- Under lexical uncertainty the listener who hears the costly utterance takes the rare meaning
to be likelier than the listener who hears the cheap one, at every rationality, every prior
favouring the frequent meaning and every cost of the null utterance. -/
theorem L1_fst_rare_lt (hα : 0 < α) (hC : C .short < C .long) [IsFiniteMeasure μ]
    (hμ : μ {.rare} < μ {.freq}) (hr : μ {.rare} ≠ 0) :
    (L1 α C μ .short).fst.real {.rare} < (L1 α C μ .long).fst.real {.rare} := by
  have hf : μ {.freq} ≠ 0 := (zero_le.trans_lt hμ).ne'
  have h := (one_lt_oddsRatio_iff (f := fun u w ↦ ((L1 α C μ).fst u).real {w})
    (by simp only [Kernel.fst_apply]; exact L1_fst_real_rare_add_freq α C μ hα hf .long)
    (by simp only [Kernel.fst_apply]; exact L1_fst_real_rare_add_freq α C μ hα hf .short)
    (by simp only [Kernel.fst_apply]; exact L1_fst_real_pos α C μ hα hf .long)
    (by simp only [Kernel.fst_apply]; exact L1_fst_real_pos α C μ hα hr .short)).1
      (one_lt_oddsRatio_L1_fst α C μ hα hC hμ hr)
  simp only [Kernel.fst_apply] at h
  exact h

/-! ### Further levels

Above the first listener the levels are those of the model without lexical uncertainty, (30)–(32),
so each raises the odds ratio of the first listener's association to the power of the
rationality. -/

open Filter in
/-- Above rationality one the recursion amplifies the M-implicature without bound: the odds of the
rare meaning against the frequent one after the costly utterance, over the same odds after the
cheap one, tend to infinity with the level. -/
theorem tendsto_oddsRatio_iterate_recurse (hα : 1 < α) (hC : C .short < C .long)
    [IsFiniteMeasure μ] (hμ : μ {.rare} < μ {.freq}) (hr : μ {.rare} ≠ 0) :
    Tendsto (fun n ↦ oddsRatio (fun u w ↦
      ((recurse μ Kernel.id Measure.dirac α C)^[n] (L1 α C μ).fst u).real {w})
        .long .short .rare .freq) atTop atTop := by
  have h1 := one_lt_oddsRatio_L1_fst α C μ (one_pos.trans hα) hC hμ hr
  simp_rw [oddsRatio_iterate_recurse_id_dirac (one_pos.trans hα).le hr
    (zero_le.trans_lt hμ).ne', Real.rpow_def_of_pos (one_pos.trans h1)]
  exact Real.tendsto_exp_atTop.comp
    (Tendsto.const_mul_atTop (Real.log_pos h1) (tendsto_pow_atTop_atTop_of_one_lt hα))

-- at rationality one or below no level strengthens the first listener's association
theorem oddsRatio_iterate_recurse_le (hα : 0 < α) (hα1 : α ≤ 1) (hC : C .short < C .long)
    [IsFiniteMeasure μ] (hμ : μ {.rare} < μ {.freq}) (hr : μ {.rare} ≠ 0) (n : ℕ) :
    oddsRatio (fun u w ↦
      ((recurse μ Kernel.id Measure.dirac α C)^[n] (L1 α C μ).fst u).real {w})
        .long .short .rare .freq ≤
        oddsRatio (fun u w ↦ ((L1 α C μ).fst u).real {w}) .long .short .rare .freq := by
  rw [oddsRatio_iterate_recurse_id_dirac hα.le hr (zero_le.trans_lt hμ).ne']
  exact Real.rpow_le_self_of_one_le (one_lt_oddsRatio_L1_fst α C μ hα hC hμ hr).le
    (pow_le_one₀ hα.le hα1)

/-! ### Weak bidirection

The paper relates the M-implicature to Horn's division of pragmatic labour, which weak
bidirectional optimality theory derives by pairing the unmarked form with the unmarked meaning
and the marked form with the marked one. Forms are marked by cost and meanings by rarity. -/

/-- The two forms of the Horn game, the cheap one unmarked. -/
inductive Form where
  | short
  | long
  deriving DecidableEq, Fintype

/-- The utterance of a form. -/
def Form.toUtterance : Form → Utterance
  | .short => .short
  | .long => .long

/-- The competing form. -/
def Form.other : Form → Form
  | .short => .long
  | .long => .short

/-- The markedness of a form: the costly one is marked. -/
def Form.markedness : Form → ℕ
  | .short => 0
  | .long => 1

/-- The markedness of a meaning: the rare one is marked. -/
def Meaning.markedness : Meaning → ℕ
  | .freq => 0
  | .rare => 1

instance : LinearOrder Form := LinearOrder.lift' Form.markedness (by decide)

instance : LinearOrder Meaning := LinearOrder.lift' Meaning.markedness (by decide)

/-- The iconic pairing of forms and meanings by markedness. -/
def iconicity : Form ≃o Meaning where
  toFun | .short => .freq | .long => .rare
  invFun | .freq => .short | .rare => .long
  left_inv a := by cases a <;> rfl
  right_inv b := by cases b <;> rfl
  map_rel_iff' {a b} := by cases a <;> cases b <;> decide

/-- The listener under lexical uncertainty associates a form with a meaning when, having heard
it, she finds the meaning likelier than she does having heard the competing form. -/
def Associates (p : Form × Meaning) : Prop :=
  (L1 α C μ p.1.other.toUtterance).fst.real {p.2} < (L1 α C μ p.1.toUtterance).fst.real {p.2}

/-- Under lexical uncertainty the listener associates each
form with the meaning of the same markedness, exactly the pairs that weak bidirection takes to be
super-optimal under every harmony strictly monotone in markedness. -/
theorem setOf_associates_eq_superoptimalSet (hα : 0 < α) (hC : C .short < C .long)
    [IsFiniteMeasure μ] (hμ : μ {.rare} < μ {.freq}) (hr : μ {.rare} ≠ 0) {β : Type*}
    [Preorder β] {f : Form × Meaning → β} (hf : StrictMono f) :
    {p | Associates α C μ p} = BidirectionalOT.superoptimalSet Set.univ (.ofHarmony f) := by
  rw [BidirectionalOT.superoptimalSet_eq_graphOn _ iconicity hf Set.finite_univ.isWF
    (Set.subset_univ _)]
  have h := L1_fst_rare_lt α C μ hα hC hμ hr
  have hf0 : μ {.freq} ≠ 0 := (zero_le.trans_lt hμ).ne'
  have hS := L1_fst_real_rare_add_freq α C μ hα hf0 .short
  have hL := L1_fst_real_rare_add_freq α C μ hα hf0 .long
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_graphOn, Set.mem_univ, true_and, Associates]
  cases a <;> cases b <;> simp only [Form.other, Form.toUtterance] at hS hL ⊢ <;>
    first
    | exact iff_of_true (by linarith) rfl
    | exact iff_of_false (by linarith) (by decide)

end BergenLevyGoodman2016
