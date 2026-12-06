module

public import Linglib.Core.Analysis.SpecialFunctions.Sigmoid
public import Linglib.Core.Analysis.SpecialFunctions.Softmax
public import Linglib.Core.MeasureTheory.Measure.Tilted
public import Linglib.Core.Probability.Kernel.OfWeights
public import Linglib.Core.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# The softmax kernel of an extended-real score

`ProbabilityTheory.Kernel.softmax` is the kernel whose row at `w` is proportional to the exponential
of an extended-real score. A point of score `⊥` gets no mass, so the score both ranks the points and
says which of them are available. Normalizing powers of weights [is the
softmax](##ProbabilityTheory.Kernel.ofWeights_rpow_eq_softmax) of the scaled logarithms of the
weights. Within a row, [preference is score
comparison](##ProbabilityTheory.Kernel.softmax_real_singleton_lt_iff), and with two available points
the share of one [is the logistic
function](##ProbabilityTheory.Kernel.softmax_real_singleton_of_pair) of the score difference.
Scaling the score by a growing rationality [concentrates the
row](##ProbabilityTheory.Kernel.tendsto_softmax_mul_real_singleton_atTop) on the strict maximizer,
and by a vanishing one [makes it
uniform](##ProbabilityTheory.Kernel.tendsto_softmax_mul_real_singleton_nhdsGT_zero) on the available
points.

A row [is the uniform measure](##ProbabilityTheory.Kernel.softmax_eq_tilted) on the available points
tilted by the score, and for a real score it [is the counting
measure](##ProbabilityTheory.Kernel.softmax_coe_eq_count_tilted) tilted by the score, whose atoms
[are](##ProbabilityTheory.Kernel.softmax_coe_real_singleton) `Real.softmax` of the score.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EReal

/-- Scaling by a real distributes over subtracting a real, at any sign and at `⊥` and `⊤`. -/
theorem coe_mul_sub_coe (r c : ℝ) (x : EReal) :
    (r : EReal) * (x - c) = r * x - ((r * c : ℝ) : EReal) := by
  induction x with
  | bot =>
    rcases lt_trichotomy r 0 with h | rfl | h
    · rw [bot_sub, coe_mul_bot_of_neg h, top_sub_coe]
    · simp
    · rw [bot_sub, coe_mul_bot_of_pos h, bot_sub]
  | top =>
    rcases lt_trichotomy r 0 with h | rfl | h
    · rw [top_sub_coe, coe_mul_top_of_neg h, bot_sub]
    · simp
    · rw [top_sub_coe, coe_mul_top_of_pos h, top_sub_coe]
  | coe x => norm_cast; ring_nf

theorem coe_mul_ne_top_of_nonneg {r : ℝ} (hr : 0 ≤ r) {x : EReal} (hx : x ≠ ⊤) :
    (r : EReal) * x ≠ ⊤ := by
  simp [mul_ne_top, hr, hx]

theorem coe_mul_ne_bot_of_nonneg {r : ℝ} (hr : 0 ≤ r) {x : EReal} (hx : x ≠ ⊥) :
    (r : EReal) * x ≠ ⊥ := by
  simp [mul_ne_bot, hr, hx]

theorem coe_mul_eq_bot_iff_of_pos {r : ℝ} (hr : 0 < r) {x : EReal} :
    (r : EReal) * x = ⊥ ↔ x = ⊥ := by
  simp [mul_eq_bot, hr, hr.not_gt]

/-- The logarithm of the exponential is the real part, also at `⊥` and `⊤`, where both are `0`. -/
theorem log_toReal_exp (x : EReal) : Real.log (exp x).toReal = x.toReal := by
  induction x with
  | bot => simp
  | top => simp
  | coe x => rw [exp_coe, ENNReal.toReal_ofReal (Real.exp_pos x).le, Real.log_exp, toReal_coe]

end EReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

section Softmax

variable [Countable α] [MeasurableSingletonClass α] [Fintype β] {score : α → β → EReal}

/-- The softmax kernel of an extended-real score has row `w` proportional to the exponential of the
score, so a point of score `⊥` gets no mass. -/
noncomputable def softmax (score : α → β → EReal) : Kernel α β :=
  ofWeights fun w u ↦ EReal.exp (score w u)

instance (score : α → β → EReal) : IsFiniteKernel (softmax score) :=
  inferInstanceAs (IsFiniteKernel (ofWeights _))

instance (score : α → β → EReal) (a : α) : IsZeroOrProbabilityMeasure (softmax score a) :=
  inferInstanceAs (IsZeroOrProbabilityMeasure (ofWeights _ a))

theorem isProbabilityMeasure_softmax {w : α} (h0 : ∃ u, score w u ≠ ⊥)
    (htop : ∀ u, score w u ≠ ⊤) : IsProbabilityMeasure (softmax score w) :=
  isProbabilityMeasure_ofWeights (h0.imp fun _ hu ↦ mt EReal.exp_eq_zero_iff.mp hu)
    fun u ↦ mt EReal.exp_eq_top_iff.mp (htop u)

theorem isMarkovKernel_softmax (h0 : ∀ w, ∃ u, score w u ≠ ⊥)
    (htop : ∀ w u, score w u ≠ ⊤) : IsMarkovKernel (softmax score) :=
  ⟨fun w ↦ isProbabilityMeasure_softmax (h0 w) (htop w)⟩

/-- Normalizing powers of weights, each scaled by the exponential of a real offset, is the softmax
of the scaled logarithms of the weights plus the offsets. -/
theorem ofWeights_rpow_mul_eq_softmax (w : α → β → ℝ≥0∞) (r : ℝ) (c : α → β → ℝ) :
    ofWeights (fun a b ↦ w a b ^ r * ENNReal.ofReal (Real.exp (c a b))) =
      softmax fun a b ↦ r * ENNReal.log (w a b) + c a b := by
  simp_rw [softmax, EReal.exp_add, EReal.exp_coe, ENNReal.rpow_eq_exp_mul_log]

/-- Normalizing powers of weights is the softmax of their scaled logarithms. -/
theorem ofWeights_rpow_eq_softmax (w : α → β → ℝ≥0∞) (r : ℝ) :
    ofWeights (fun a b ↦ w a b ^ r) = softmax fun a b ↦ r * ENNReal.log (w a b) := by
  simpa using ofWeights_rpow_mul_eq_softmax w r 0

/-- Reindexing the source of a softmax kernel reindexes its score. -/
theorem softmax_comap {γ : Type*} [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    (score : α → β → EReal) (g : γ → α) (hg : Measurable g) :
    (softmax score).comap g hg = softmax fun c b ↦ score (g c) b :=
  rfl

variable [MeasurableSingletonClass β]

@[simp] theorem softmax_apply_singleton (score : α → β → EReal) (w : α) (u : β) :
    softmax score w {u} = EReal.exp (score w u) / ∑ u', EReal.exp (score w u') :=
  ofWeights_apply_singleton _ w u

/-- Relabelling the target of a softmax kernel by a permutation relabels its score. -/
theorem softmax_map_equiv {β' : Type*} [MeasurableSpace β'] [Fintype β']
    [MeasurableSingletonClass β'] (score : α → β → EReal) (π : β ≃ β') :
    (softmax score).map π = softmax fun a b' ↦ score a (π.symm b') := by
  ext a : 1
  refine Measure.ext_of_singleton fun b' ↦ ?_
  rw [map_apply' _ .of_discrete _ (.singleton b'),
    show π ⁻¹' {b'} = {π.symm b'} by ext; simp [Equiv.eq_symm_apply], softmax_apply_singleton,
    softmax_apply_singleton, π.symm.sum_comp fun b ↦ (score a b).exp]

theorem softmax_apply_singleton_eq_zero {w : α} {u : β} (h : score w u = ⊥) :
    softmax score w {u} = 0 :=
  ofWeights_apply_singleton_eq_zero (by rw [h, EReal.exp_bot])

theorem softmax_apply_singleton_ne_zero {w : α} {u : β} (h : score w u ≠ ⊥)
    (htop : ∀ u', score w u' ≠ ⊤) : softmax score w {u} ≠ 0 :=
  ofWeights_apply_singleton_ne_zero (mt EReal.exp_eq_zero_iff.mp h)
    fun u' ↦ mt EReal.exp_eq_top_iff.mp (htop u')

/-- When no score in the row is `⊤`, a point gets no mass exactly when its score is `⊥`. -/
theorem softmax_apply_singleton_eq_zero_iff {w : α} (htop : ∀ u, score w u ≠ ⊤) {u : β} :
    softmax score w {u} = 0 ↔ score w u = ⊥ :=
  ⟨fun h ↦ by_contra fun hu ↦ softmax_apply_singleton_ne_zero hu htop h,
    softmax_apply_singleton_eq_zero⟩

theorem softmax_apply_eq_of_add {w₁ w₂ : α} {k : ℝ} (h : ∀ u, score w₂ u = score w₁ u + k) :
    softmax score w₂ = softmax score w₁ :=
  ofWeights_apply_eq_of_mul (mt EReal.exp_eq_zero_iff.mp (EReal.coe_ne_bot k))
    (mt EReal.exp_eq_top_iff.mp (EReal.coe_ne_top k)) fun u ↦ by rw [h, EReal.exp_add]

theorem softmax_eq_of_add {score' : α → β → EReal} {k : α → ℝ}
    (h : ∀ w u, score' w u = score w u + k w) : softmax score' = softmax score :=
  ofWeights_eq_of_mul (fun w ↦ mt EReal.exp_eq_zero_iff.mp (EReal.coe_ne_bot (k w)))
    (fun w ↦ mt EReal.exp_eq_top_iff.mp (EReal.coe_ne_top (k w))) fun w u ↦ by
      rw [h, EReal.exp_add]

/-- Row preference of the softmax kernel is score comparison, since the normalization cancels. -/
theorem softmax_real_singleton_lt_iff {w : α} (htop : ∀ u, score w u ≠ ⊤) {u u' : β} :
    (softmax score w).real {u} < (softmax score w).real {u'} ↔
      score w u < score w u' := by
  rw [softmax, ofWeights_real_singleton_lt_iff w fun u ↦ mt EReal.exp_eq_top_iff.mp (htop u),
    EReal.exp_lt_exp_iff]

/-- When exactly two points of a row have score above `⊥`, the share of one is the logistic
function of the score difference. -/
theorem softmax_real_singleton_of_pair {w : α} {u u' : β} (huu' : u ≠ u')
    (hu : score w u ≠ ⊥) (hu' : score w u' ≠ ⊥) (htop : ∀ v, score w v ≠ ⊤)
    (hsupp : ∀ v, score w v ≠ ⊥ → v = u ∨ v = u') :
    (softmax score w).real {u} =
      Real.sigmoid ((score w u).toReal - (score w u').toReal) := by
  rw [softmax, ofWeights_real_singleton_of_pair w huu'
      (fun v ↦ mt EReal.exp_eq_top_iff.mp (htop v))
      (fun v hv ↦ hsupp v (mt EReal.exp_eq_zero_iff.mpr hv)),
    ← EReal.coe_toReal (htop u) hu, ← EReal.coe_toReal (htop u') hu', EReal.exp_coe,
    EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_div_add_exp_eq_sigmoid, EReal.toReal_coe,
    EReal.toReal_coe]

end Softmax

/-! ### The rule at a growing rationality -/

section Limit

open Filter Topology

variable [Countable α] [MeasurableSingletonClass α] [Fintype β] [MeasurableSingletonClass β]

omit [MeasurableSpace β] [MeasurableSingletonClass β] in
private theorem tendsto_rpow_div_sum_rpow_atTop {m : β → ℝ} {u : β} (hm0 : ∀ v, 0 ≤ m v)
    (hu : 0 < m u) (hmax : ∀ v ≠ u, m v < m u) :
    Tendsto (fun r : ℝ ↦ m u ^ r / ∑ v, m v ^ r) atTop (𝓝 1) := by
  classical
  have hform : ∀ᶠ r : ℝ in atTop, (∑ v, (m v / m u) ^ r)⁻¹ = m u ^ r / ∑ v, m v ^ r := by
    filter_upwards with r
    have hsum : ∑ v, (m v / m u) ^ r = (∑ v, m v ^ r) / m u ^ r := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ ↦ Real.div_rpow (hm0 v) hu.le r
    rw [hsum, inv_div]
  have hlim : Tendsto (fun r : ℝ ↦ ∑ v, (m v / m u) ^ r) atTop
      (𝓝 (∑ v, if v = u then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun v _ ↦ ?_
    by_cases hv : v = u
    · subst hv
      have h1 : HPow.hPow (m v / m v) = fun _ : ℝ ↦ (1 : ℝ) :=
        funext fun r ↦ by rw [div_self hu.ne', Real.one_rpow]
      rw [h1]; simp
    · have hlt : m v / m u < 1 := (div_lt_one hu).2 (hmax v hv)
      simpa only [hv, ite_false] using
        tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_nonneg (hm0 v) hu.le]) hlt
  rw [Finset.sum_ite_eq' Finset.univ u, ite_eq_left (Finset.mem_univ u)] at hlim
  simpa using (hlim.inv₀ one_ne_zero).congr' hform

private theorem softmax_mul_real_singleton {V : α → β → EReal} {w : α} (hV : ∀ v, V w v ≠ ⊤)
    {r : ℝ} (hr : 0 ≤ r) (u : β) :
    (softmax (fun x a ↦ (r : EReal) * V x a) w).real {u} =
      (EReal.exp (V w u)).toReal ^ r / ∑ v, (EReal.exp (V w v)).toReal ^ r := by
  have hexp (v : β) : EReal.exp ((r : EReal) * V w v) = EReal.exp (V w v) ^ r := by
    rw [mul_comm, EReal.exp_mul]
  rw [softmax, ofWeights_real_singleton _ _ fun v ↦
    hexp v ▸ ENNReal.rpow_ne_top_of_nonneg hr (mt EReal.exp_eq_top_iff.1 (hV v))]
  simp only [hexp, ENNReal.toReal_rpow]

/-- As the rationality grows, the rule puts all its mass on the strict maximizer of the utility. -/
theorem tendsto_softmax_mul_real_singleton_atTop {V : α → β → EReal} {w : α} {u : β}
    (hu : V w u ≠ ⊥) (hutop : V w u ≠ ⊤) (hmax : ∀ v ≠ u, V w v < V w u) :
    Tendsto (fun r : ℝ ↦ (softmax (fun x a ↦ (r : EReal) * V x a) w).real {u}) atTop (𝓝 1) := by
  have hV (v : β) : V w v ≠ ⊤ := by
    by_cases hv : v = u
    exacts [hv ▸ hutop, (hmax v hv).ne_top]
  have htop (v : β) : EReal.exp (V w v) ≠ ∞ := mt EReal.exp_eq_top_iff.1 (hV v)
  have hu0 : 0 < (EReal.exp (V w u)).toReal :=
    ENNReal.toReal_pos (mt EReal.exp_eq_zero_iff.1 hu) (htop u)
  refine (tendsto_rpow_div_sum_rpow_atTop (m := fun v ↦ (EReal.exp (V w v)).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) hu0 fun v hv ↦ ?_).congr' ?_
  · exact (ENNReal.toReal_lt_toReal (htop v) (htop u)).2 (EReal.exp_lt_exp_iff.2 (hmax v hv))
  · filter_upwards [eventually_ge_atTop 0] with r hr
    rw [softmax_mul_real_singleton hV hr]

/-- As the rationality vanishes, the rule spreads its mass evenly over the points of score above
`⊥`. -/
theorem tendsto_softmax_mul_real_singleton_nhdsGT_zero {V : α → β → EReal} {w : α}
    (hV : ∀ v, V w v ≠ ⊤) (u : β) :
    Tendsto (fun r : ℝ ↦ (softmax (fun x a ↦ (r : EReal) * V x a) w).real {u}) (𝓝[>] 0)
      (𝓝 ((uniformOn {v | V w v ≠ ⊥}).real {u})) := by
  classical
  have hzero {v : β} (hv : V w v = ⊥) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), (EReal.exp (V w v)).toReal ^ r = 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hv, EReal.exp_bot, ENNReal.toReal_zero, Real.zero_rpow (ne_of_gt hr)]
  have hlim (v : β) : Tendsto (fun r : ℝ ↦ (EReal.exp (V w v)).toReal ^ r) (𝓝[>] 0)
      (𝓝 (if V w v ≠ ⊥ then 1 else 0)) := by
    split_ifs with hv
    · have h0 : (EReal.exp (V w v)).toReal ≠ 0 := (ENNReal.toReal_pos
        (mt EReal.exp_eq_zero_iff.1 hv) (mt EReal.exp_eq_top_iff.1 (hV v))).ne'
      simpa using ((Real.continuous_const_rpow h0).tendsto 0).mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds.congr' ((hzero (not_not.1 hv)).mono fun _ h ↦ h.symm)
  have hform : (fun r : ℝ ↦ (EReal.exp (V w u)).toReal ^ r / ∑ v, (EReal.exp (V w v)).toReal ^ r)
      =ᶠ[𝓝[>] 0] fun r ↦ (softmax (fun x a ↦ (r : EReal) * V x a) w).real {u} := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [softmax_mul_real_singleton hV (le_of_lt hr)]
  rw [show {v | V w v ≠ ⊥} = ↑(Finset.univ.filter (V w · ≠ ⊥)) by ext; simp,
    uniformOn_finset_real_singleton]
  refine Tendsto.congr' hform ?_
  by_cases hu : V w u = ⊥
  · rw [ite_eq_right (by simpa using hu)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hzero hu] with r hr
    rw [hr, zero_div]
  · have hu' : u ∈ Finset.univ.filter (V w · ≠ ⊥) := by simpa using hu
    have hsum := tendsto_finsetSum Finset.univ fun v _ ↦ hlim v
    rw [Finset.sum_boole] at hsum
    have h := (hlim u).div hsum (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hu'))
    rw [ite_eq_left hu, one_div] at h
    rw [ite_eq_left hu']
    exact h

end Limit

/-! ### The softmax row as a Gibbs measure -/

section Gibbs

variable [Countable α] [MeasurableSingletonClass α] [Fintype β] [MeasurableSingletonClass β]
  {score : α → β → EReal} {w : α}

/-- On a finite type, normalizing the atoms of `ν` reweighted by the exponential of `f` gives the
tilt of `ν` by `f`. -/
theorem ofWeights_apply_eq_tilted (ν : Measure β) [IsFiniteMeasure ν] [NeZero ν]
    {w : α → β → ℝ≥0∞} {i : α} {f : β → ℝ}
    (hw : ∀ a, w i a = ν {a} * ENNReal.ofReal (Real.exp (f a))) :
    ofWeights w i = ν.tilted f := by
  have : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted .of_finite
  have hfin (a : β) : w i a ≠ ∞ := by
    rw [hw]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  refine Measure.ext_iff_singleton.2 fun a ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, ofWeights_real_singleton _ _ hfin, tilted_real_singleton]
  simp only [hw, ENNReal.toReal_mul, ENNReal.toReal_ofReal, Real.exp_nonneg, ← measureReal_def]

/-- A row of the softmax kernel is the uniform measure on the points of score above `⊥`, tilted by
the score. -/
theorem softmax_eq_tilted (htop : ∀ u, score w u ≠ ⊤) (h0 : ∃ u, score w u ≠ ⊥) :
    softmax score w =
      (uniformOn {u | score w u ≠ ⊥}).tilted fun u ↦ (score w u).toReal := by
  set S : Set β := {u | score w u ≠ ⊥}
  have := isProbabilityMeasure_uniformOn S.toFinite h0
  have hw (u : β) : EReal.exp (score w u) ≠ ⊤ := mt EReal.exp_eq_top_iff.mp (htop u)
  have : IsProbabilityMeasure (softmax score w) := isProbabilityMeasure_softmax h0 htop
  have he (u : β) : (EReal.exp (score w u)).toReal =
      S.indicator (fun u ↦ Real.exp (score w u).toReal) u := by
    by_cases hu : score w u = ⊥
    · rw [hu, EReal.exp_bot, ENNReal.toReal_zero, Set.indicator_of_notMem (by simpa [S] using hu)]
    · rw [Set.indicator_of_mem hu, ← EReal.coe_toReal (htop u) hu, EReal.exp_coe,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, EReal.toReal_coe]
  have hn : (0 : ℝ) < S.ncard := Nat.cast_pos.2 ((Set.ncard_pos S.toFinite).2 h0)
  have hZ : 0 < ∑ u, (EReal.exp (score w u)).toReal := by
    obtain ⟨u, hu⟩ := h0
    refine (Finset.sum_pos_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).2 ⟨u, by simp, ?_⟩
    rw [he, Set.indicator_of_mem hu]
    exact Real.exp_pos _
  refine (eq_tilted_iff _ _ _).2 ⟨(∑ u, (EReal.exp (score w u)).toReal) / S.ncard,
    by positivity, fun u ↦ ?_⟩
  rw [softmax, ofWeights_real_singleton _ w hw, uniformOn_real_apply_of_finite S.toFinite, he]
  by_cases hu : u ∈ S
  · rw [Set.indicator_of_mem hu, Set.inter_singleton_of_mem hu, Set.ncard_singleton,
      Nat.cast_one]
    field_simp
  · rw [Set.indicator_of_notMem hu, Set.inter_singleton_eq_empty.2 hu]
    simp

/-- A real-valued score gives each row the counting measure tilted by the score. -/
theorem softmax_coe_eq_count_tilted [Nonempty β] (f : α → β → ℝ) (w : α) :
    softmax (fun w u ↦ (f w u : EReal)) w = Measure.count.tilted (f w) := by
  rw [softmax_eq_tilted (score := fun w u ↦ (f w u : EReal)) (w := w)
    (fun _ ↦ EReal.coe_ne_top _) ⟨Classical.arbitrary β, EReal.coe_ne_bot _⟩]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, Set.ofPred_true, EReal.toReal_coe]
  exact uniformOn_univ_tilted

/-- A real-valued score gives each row the softmax of the score. -/
theorem softmax_coe_real_singleton (f : α → β → ℝ) (w : α) (u : β) :
    (softmax (fun w u ↦ (f w u : EReal)) w).real {u} = Real.softmax (f w) u := by
  have : Nonempty β := ⟨u⟩
  rw [softmax_coe_eq_count_tilted, count_tilted_real_singleton]

/-- A real-valued score excludes no point, so row preference is comparison of reals. -/
theorem softmax_coe_real_singleton_lt_iff (f : α → β → ℝ) (w : α) {u u' : β} :
    (softmax (fun w u ↦ (f w u : EReal)) w).real {u} <
        (softmax (fun w u ↦ (f w u : EReal)) w).real {u'} ↔ f w u < f w u' := by
  have : Nonempty β := ⟨u⟩
  rw [softmax_coe_real_singleton, softmax_coe_real_singleton, Real.softmax_lt_softmax_iff]

end Gibbs

end ProbabilityTheory.Kernel
