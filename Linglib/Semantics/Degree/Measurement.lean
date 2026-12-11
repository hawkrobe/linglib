module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Algebra.Order.Ring.Defs
public import Linglib.Logic.MeasurementTheory.Extensive

/-!
# Differentials and factors under changes of scale

A *factor equative* (*twice as tall*) says that one measure is another scaled by a ratio,
$\mu(a) = n \cdot \mu(b)$, and a *differential comparative* (*3 inches taller*) that it is another
moved by a difference, $\mu(a) = d + \mu(b)$. A statement about measures is meaningful on a scale
when it is invariant under every change of that scale. This file determines which changes of scale
preserve a factor or a differential between two given things, and so on which scales each is
meaningful.

## Main definitions

* `FactorEquative μ a b n`: the measure of `a` is that of `b` scaled by `n`.
* `DifferentialComparative μ a b d`: the measure of `a` is that of `b` moved by `d`, the additive
  form of the factor equative.

## Main results

* `forall_apply_eq_smul_apply_iff`: an injective change of scale carries the ratio `n` between any
  two degrees to the ratio `n'` exactly when it intertwines scaling by `n` with scaling by `n'`.
* `factorEquative_comp_iff`: a change of scale that is equivariant along a map of amounts carries
  each statement to the one at the image amount.
* `differentialComparative_comp_affineMap`: an affine change of scale acts on a differential by its
  linear part.
* `factorEquative_const_smul`: an action that commutes with the amounts preserves every statement.
* `forall_add_eq_mul_add_iff`: a translation preserves a ratio only when the ratio fixes the
  translation.
* `forall_strictMono_exists_eq_add_iff`, `forall_strictMono_exists_eq_mul_iff`: on an ordinal scale
  only the zero difference and the ratio $1$ survive.
* `invariant_positiveAffine_factorEquative_iff`: on an interval scale a factor is meaningful only
  when it is $1$.
* `invariant_similarity_factorEquative`, `invariant_similarity_differentialComparative_mul`: on a
  ratio scale a factor is meaningful, and so is a differential whose amount is a multiple of the
  measure of a unit.

## Implementation notes

Amounts act on degrees, ratios by `SMul` and differences by `VAdd`, so a ratio need not itself be a
degree, and dates or degrees Celsius need no origin. The characterizations are stated for a
relation between two degrees, with no measure, since a measure can take two distinct things to any
two degrees; `MeasurementTheory.invariant_rel_iff` carries them to statements about measures.

## References

* [stevens-1946]
* [krantz-1971]
* [sassoon-2010]
* [van-rooij-2011]
-/

@[expose] public section

open Function MeasurementTheory

variable {E M N C D D' : Type*}

/-! ### Ratios and differences of degrees -/

/-- An injective change of scale carries the ratio `n` between any two degrees to the ratio `n'`
exactly when it intertwines scaling by `n` with scaling by `n'`. -/
@[to_additive /-- An injective change of scale carries the difference `n` between any two degrees
to the difference `n'` exactly when it intertwines moving by `n` with moving by `n'`. -/]
theorem forall_apply_eq_smul_apply_iff [SMul M D] [SMul N D'] {g : D → D'} {n : M} {n' : N}
    (hg : Injective g) : (∀ x y, g x = n' • g y ↔ x = n • y) ↔ Semiconj g (n • ·) (n' • ·) :=
  ⟨fun h y ↦ (h _ y).2 rfl, fun h x y ↦ (congrArg (g x = ·) (h y).symm).to_iff.trans hg.eq_iff⟩

/-- Translating by `c` carries the ratio `n` to the ratio `n'` exactly when `n' = n` and `n` fixes
`c`, so moving the zero of a scale destroys ratios. -/
theorem forall_add_eq_mul_add_iff [Ring D] (c n n' : D) :
    (∀ x y : D, x + c = n' * (y + c) ↔ x = n * y) ↔ n' = n ∧ n * c = c := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hc⟩ x y ↦ ?_⟩
  · have h₀ : c = n' * c := by simpa using (h _ 0).2 rfl
    have h₁ : n + c = n' * (1 + c) := by simpa using (h _ 1).2 rfl
    rw [mul_add, mul_one, ← h₀, add_left_inj] at h₁
    exact ⟨h₁.symm, h₁ ▸ h₀.symm⟩
  · rw [hn, mul_add, hc, add_left_inj]

/-- Every strictly increasing change of scale carries the difference `d` to some difference exactly
when `d` is zero, so a difference needs more than an ordinal scale. -/
theorem forall_strictMono_exists_eq_add_iff [AddCommGroup D] [LinearOrder D]
    [IsOrderedAddMonoid D] {d : D} :
    (∀ g : D → D, StrictMono g → ∃ d' : D, ∀ x y, g x = d' + g y ↔ x = d + y) ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hg : StrictMono fun x : D ↦ max x (x + x) := fun x y hxy ↦
      max_lt (hxy.trans_le (le_max_left _ _))
        ((add_lt_add hxy hxy).trans_le (le_max_right _ _))
    obtain ⟨d', hd'⟩ := h _ hg
    have h₀ : max d (d + d) = d' := by simpa using (hd' _ 0).2 rfl
    have h₁ : 0 = d' + max (-d) (-d + -d) := by simpa using (hd' _ (-d)).2 rfl
    rcases le_total d 0 with hd | hd
    · rw [max_eq_left (add_le_of_nonpos_left hd)] at h₀
      rw [max_eq_right (le_add_of_nonneg_left (neg_nonneg.2 hd)), ← h₀] at h₁
      simpa using h₁
    · rw [max_eq_right (le_add_of_nonneg_left hd)] at h₀
      rw [max_eq_left (add_le_of_nonpos_left (neg_nonpos.2 hd)), ← h₀] at h₁
      simpa using h₁.symm
  · rintro rfl g hg
    exact ⟨0, fun x y ↦ by simp [hg.injective.eq_iff]⟩

/-- Every strictly increasing change of scale carries the ratio `n` to some ratio exactly when `n`
is `1`, so a ratio needs more than an ordinal scale. -/
theorem forall_strictMono_exists_eq_mul_iff [Ring D] [LinearOrder D] [IsStrictOrderedRing D]
    {n : D} :
    (∀ g : D → D, StrictMono g → ∃ n' : D, ∀ x y, g x = n' * g y ↔ x = n * y) ↔ n = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨n', hn'⟩ := h (· + 1) (strictMono_id.add_const 1)
    simpa using ((forall_add_eq_mul_add_iff 1 n n').1 hn').2
  · rintro rfl g hg
    exact ⟨1, fun x y ↦ by simp [hg.injective.eq_iff]⟩

/-! ### Differentials and factors -/

/-- The factor equative *a is n times as Adj as b* holds when the measure of `a` is that of `b`
scaled by `n`. -/
@[to_additive DifferentialComparative
/-- The differential comparative *a is d-much Adj-er than b* holds when the measure of `a` is that
of `b` moved by `d`. -/]
def FactorEquative [SMul M D] (μ : E → D) (a b : E) (n : M) : Prop :=
  μ a = n • μ b

theorem differentialComparative_iff_vsub_eq {V P : Type*} [AddGroup V] [AddTorsor V P]
    {μ : E → P} {a b : E} {d : V} : DifferentialComparative μ a b d ↔ μ a -ᵥ μ b = d :=
  eq_vadd_iff_vsub_eq _ _ _

/-! ### Changes of scale -/

section Comp

variable [SMul M D] [SMul N D'] {g : D → D'} {σ : M → N} {n : M} {n' : N}

@[to_additive differentialComparative_comp_of_semiconj]
theorem factorEquative_comp_of_semiconj (hg : Injective g)
    (h : Semiconj g (n • ·) (n' • ·)) (μ : E → D) (a b : E) :
    FactorEquative (g ∘ μ) a b n' ↔ FactorEquative μ a b n := by
  have h : g (n • μ b) = n' • g (μ b) := h (μ b)
  simp only [FactorEquative, comp_apply, ← h, hg.eq_iff]

/-- An injective change of scale that is equivariant along a map `σ` of amounts carries each
statement to the statement whose amount is the image under `σ`. -/
@[to_additive differentialComparative_comp_iff]
theorem factorEquative_comp_iff (hg : Injective g) (h : ∀ m x, g (m • x) = σ m • g x)
    (μ : E → D) (a b : E) (n : M) :
    FactorEquative (g ∘ μ) a b (σ n) ↔ FactorEquative μ a b n :=
  factorEquative_comp_of_semiconj hg (h n) μ a b

end Comp

/-- An action on degrees that commutes with the amounts preserves every statement, as a common
unit does for ratios and a common origin for differences. -/
@[to_additive differentialComparative_const_vadd]
theorem factorEquative_const_smul [SMul M D] [SMul C D] [SMulCommClass C M D] {c : C}
    (hc : Injective (c • · : D → D)) (μ : E → D) (a b : E) (n : M) :
    FactorEquative (fun x ↦ c • μ x) a b n ↔ FactorEquative μ a b n :=
  factorEquative_comp_iff (g := (c • ·)) (σ := id) hc (fun m x ↦ smul_comm c m x) μ a b n

/-- An injective affine change of scale carries a differential to the differential whose amount is
the image under its linear part, so the differences of an interval scale form a ratio scale. -/
theorem differentialComparative_comp_affineMap {k V₁ V₂ P₁ P₂ : Type*} [Ring k] [AddCommGroup V₁]
    [Module k V₁] [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂]
    (f : P₁ →ᵃ[k] P₂) (hf : Injective f) (μ : E → P₁) (a b : E) (d : V₁) :
    DifferentialComparative (f ∘ μ) a b (f.linear d) ↔ DifferentialComparative μ a b d :=
  differentialComparative_comp_iff hf (fun d x ↦ f.map_vadd x d) μ a b d

/-! ### Numerical scales -/

-- [sassoon-2010] (13b)
theorem lt_iff_exists_differentialComparative [AddGroup D] [LT D] [AddRightStrictMono D]
    {μ : E → D} {a b : E} : μ b < μ a ↔ ∃ d : D, 0 < d ∧ DifferentialComparative μ a b d := by
  simp [differentialComparative_iff_vsub_eq, sub_pos]

/-- Reversing a scale about a point reverses every differential, so *b is d shorter than a* holds
exactly when *a is d taller than b*, whichever point a negative adjective reverses its antonym
about ([sassoon-2010] (19)). -/
theorem differentialComparative_const_sub [AddCommGroup D] (μ : E → D) (m : D) (a b : E) (d : D) :
    DifferentialComparative (fun e ↦ m - μ e) b a d ↔ DifferentialComparative μ a b d := by
  simp only [differentialComparative_iff_vsub_eq, vsub_eq_sub, sub_sub_sub_cancel_left]

/-! ### Meaningful statements -/

section Meaningful

variable {K : Type*}

/-- A factor equative is meaningful on a ratio scale. -/
theorem invariant_similarity_factorEquative [CommSemiring K] [PartialOrder K] [IsCancelMulZero K]
    (a b : E) (n : K) :
    Invariant (similarity : Set (K ↪o K)) fun μ : E → K ↦ FactorEquative μ a b n := by
  rintro g ⟨c, hc, hg⟩ μ
  have : g • μ = fun x ↦ c • μ x := funext fun x ↦ hg (μ x)
  rw [this]
  exact propext (factorEquative_const_smul (c := c) (mul_right_injective₀ hc.ne') μ a b n)

/-- A differential whose amount is `n` times the measure of a unit `u`, as in *2 metres taller*, is
meaningful on a ratio scale. -/
-- [sassoon-2010] (13a)
theorem invariant_similarity_differentialComparative_mul [CommSemiring K] [PartialOrder K]
    [IsCancelMulZero K] (a b u : E) (n : K) :
    Invariant (similarity : Set (K ↪o K)) fun μ : E → K ↦
      DifferentialComparative μ a b (n * μ u) := by
  rintro g ⟨c, hc, hg⟩ μ
  have : g • μ = fun x ↦ c * μ x := funext fun x ↦ hg (μ x)
  simp only [this, DifferentialComparative, vadd_eq_add, mul_left_comm n c, ← mul_add,
    mul_right_inj' hc.ne']

/-- A factor between two distinct things is meaningful on an interval scale exactly when it
is `1`. -/
theorem invariant_positiveAffine_factorEquative_iff [Ring K] [PartialOrder K]
    [IsStrictOrderedRing K] {a b : E} (hab : a ≠ b) {n : K} :
    Invariant (positiveAffine : Set (K ↪o K)) (fun μ : E → K ↦ FactorEquative μ a b n) ↔
      n = 1 := by
  refine (invariant_rel_iff (T := fun x y ↦ x = n • y) hab).trans ⟨fun h ↦ ?_, ?_⟩
  · simpa using ((forall_add_eq_mul_add_iff 1 n n).1 fun x y ↦ by
      simpa using h (OrderIso.addRight (1 : K)).toOrderEmbedding ⟨1, one_pos, 1, by simp⟩ x y).2
  · rintro rfl g - x y
    simp [g.injective.eq_iff]

/-- A change of scale of an interval scale carries each differential to the differential rescaled
by its unit. -/
theorem exists_differentialComparative_comp_iff [Semiring K] [PartialOrder K]
    {u : K ↪o K} (hu : u ∈ positiveAffine) :
    ∃ c > 0, ∀ (μ : E → K) a b (d : K),
      DifferentialComparative (u ∘ μ) a b (c * d) ↔ DifferentialComparative μ a b d := by
  obtain ⟨c, hc, b, hu⟩ := hu
  exact ⟨c, hc, fun μ x y d ↦ differentialComparative_comp_iff (σ := (c * ·)) u.injective
    (fun m x ↦ by simp only [vadd_eq_add, hu, mul_add, add_assoc]) μ x y d⟩

/-- A factor equative has the same truth value under any two additive measures of the same
quantities, so ratios are meaningful in extensive measurement. -/
theorem factorEquative_comp_orderAddMonoidHom_iff {M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] (f g : M →+o ℝ) (hf : Injective f) (hg : Injective g) (d : E → M)
    (a b : E) (n : ℝ) : FactorEquative (g ∘ d) a b n ↔ FactorEquative (f ∘ d) a b n := by
  obtain ⟨u, ⟨c, hc, hu⟩, hgu⟩ := exists_mem_similarity_eq_comp f g hf hg
  rw [hgu]
  exact (invariant_similarity_factorEquative a b n u.toOrderEmbedding ⟨c, hc, hu⟩ (f ∘ d)).to_iff

end Meaningful
