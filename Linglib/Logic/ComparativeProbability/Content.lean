module

public import Linglib.Core.Order.Antisymmetrization
public import Linglib.Logic.ComparativeProbability.Defs
public import Linglib.Logic.ComparativeProbability.Patterns
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.RelClasses

/-!
# The likelihood order a function induces

A function `f` from a Boolean algebra of events to an ordered type compares events by their
values: `a` is at least as likely as `b` when `f b ≤ f a`. This is the preimage `f ⁻¹'o (· ≥ ·)`
of `≥` along `f`, transitive when the values are preordered and total when they are linearly
ordered. Each axiom of comparative probability on the induced order is a condition on `f`: the
order is monotone iff `f` is, non-trivial iff `f ⊥ < f ⊤`, and qualitatively additive iff `f`
compares two events as it compares their differences. When `f` is monotone with linearly ordered
values, the order has Halpern's union property iff `f (a ⊔ b) = f a ⊔ f b`, the defining equation
of a possibility measure.

A qualitatively additive measure is a function on the subsets of `W` with `m ∅ = 0`,
`m Set.univ = 1` and `m A ≤ m B ↔ m (A \ B) ≤ m (B \ A)`. It induces a qualitative probability and
is monotone. A probability measure is one through its real values, and the order a measure induces
is pulled back along preimages by `Measure.map` and along images by `Measure.comap`.

## Main definitions

* `ComparativeProbability.QualAddMeasure`: qualitatively additive measures, applied as functions
  `m A`.
* `MeasureTheory.Measure.toQualAdd`: a probability measure as a qualitatively additive measure.

## Main statements

* `ComparativeProbability.isLikelihoodMono_preimage_ge_iff`,
  `ComparativeProbability.isQualitativeAdditive_preimage_ge_iff`,
  `ComparativeProbability.isNontrivial_preimage_ge_iff`,
  `ComparativeProbability.isComplementReversing_preimage_ge_iff`: each axiom on the induced order as
  a condition on the function.
* `ComparativeProbability.isQualitativeProbability_preimage_ge_iff`: when the induced order is a
  qualitative probability.
* `ComparativeProbability.rightUnion_preimage_ge_iff`: the induced order has the union property
  iff the function sends joins to maxima.
* `MeasureTheory.Measure.preimage_ge_map`, `MeasureTheory.Measure.preimage_ge_comap`: the orders
  induced by the image and by the preimage of a measure.

## Implementation notes

The induced order is written `f ⁻¹'o (· ≥ ·)` and has no name of its own, so that mathlib's
instances for preimages of relations apply to it and `simp` unfolds a comparison to `f b ≤ f a`.

A qualitatively additive measure is defined on every subset, where Holliday and Icard take a
σ-algebra of events; a measure is compared on a `DiscreteMeasurableSpace` for the same reason. It
is not a measure, so it stays a structure valued in an ordered field.

## References

* [holliday-icard-2013]
* [scott-1964]
* [halpern-2003]
-/

@[expose] public section

open MeasureTheory

namespace ComparativeProbability

/-! ### The order a function induces -/

section Induced

variable {α β : Type*} [BooleanAlgebra α] {f : α → β}

theorem isLikelihoodMono_preimage_ge_iff [Preorder β] :
    IsLikelihoodMono (f ⁻¹'o (· ≥ ·)) ↔ Monotone f :=
  ⟨fun h _ _ hab ↦ h.mono _ _ hab, fun h ↦ ⟨fun _ _ hab ↦ h hab⟩⟩

theorem isComplementReversing_preimage_ge_iff [LE β] :
    IsComplementReversing (f ⁻¹'o (· ≥ ·)) ↔ ∀ a b, f a ≤ f b → f bᶜ ≤ f aᶜ :=
  ⟨fun h a b ↦ h.complRev b a, fun h ↦ ⟨fun a b ↦ h b a⟩⟩

theorem isQualitativeAdditive_preimage_ge_iff [LE β] :
    IsQualitativeAdditive (f ⁻¹'o (· ≥ ·)) ↔ ∀ a b, f a ≤ f b ↔ f (a \ b) ≤ f (b \ a) :=
  ⟨fun h a b ↦ h.qadd b a, fun h ↦ ⟨fun a b ↦ h b a⟩⟩

theorem isNontrivial_preimage_ge_iff [LinearOrder β] : IsNontrivial (f ⁻¹'o (· ≥ ·)) ↔ f ⊥ < f ⊤ :=
  ⟨fun h ↦ lt_of_not_ge h.bot_not_ge_top, fun h ↦ ⟨not_le.2 h⟩⟩

/-- The order a monotone `f` with linearly ordered values induces has the union property iff `f`
sends joins to maxima, as a possibility measure does. -/
theorem rightUnion_preimage_ge_iff [LinearOrder β] (hf : Monotone f) :
    RightUnion (f ⁻¹'o (· ≥ ·)) ↔ ∀ a b, f (a ⊔ b) = f a ⊔ f b := by
  refine ⟨fun h a b ↦ (sup_le (hf le_sup_left) (hf le_sup_right)).antisymm' ?_,
    fun h a b c hb hc ↦ by simpa [Order.Preimage, h] using And.intro hb hc⟩
  rcases le_total (f a) (f b) with hab | hab
  · exact (h b a b hab le_rfl).trans le_sup_right
  · exact (h a a b le_rfl hab).trans le_sup_left

/-- The order a function `f` induces is a qualitative probability iff `f ⊥ < f ⊤`, `f ⊥ ≤ f a` for
every `a`, and `f` compares two events as it compares their differences. These are de Finetti's
axioms (i), (ii) and (v) read through `f`; every induced order is total and transitive. -/
theorem isQualitativeProbability_preimage_ge_iff [LinearOrder β] :
    IsQualitativeProbability (f ⁻¹'o (· ≥ ·)) ↔
      f ⊥ < f ⊤ ∧ (∀ a, f ⊥ ≤ f a) ∧ ∀ a b, f a ≤ f b ↔ f (a \ b) ≤ f (b \ a) :=
  ⟨fun _ ↦ ⟨isNontrivial_preimage_ge_iff.1 inferInstance, rel_bot (r := f ⁻¹'o (· ≥ ·)),
      isQualitativeAdditive_preimage_ge_iff.1 inferInstance⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦
      { toIsNontrivial := isNontrivial_preimage_ge_iff.2 h₁
        toIsQualitativeAdditive := isQualitativeAdditive_preimage_ge_iff.2 h₃
        rel_bot' := h₂ }⟩

end Induced

/-! ### Qualitatively additive measures -/

/-- A qualitatively additive measure on the subsets of `W` is a function `m` with `m ∅ = 0`,
`m Set.univ = 1` and `m A ≤ m B ↔ m (A \ B) ≤ m (B \ A)`. It need not add over disjoint unions. -/
structure QualAddMeasure (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : Type*) where
  /-- `toFun A` is the measure of `A`. Apply the measure itself, `m A`. -/
  toFun : Set W → K
  /-- Every event has nonnegative measure. Use the lemma `nonneg`. -/
  nonneg' : ∀ A, 0 ≤ toFun A
  /-- The empty event has measure zero. Use the lemma `apply_empty`. -/
  empty' : toFun ∅ = 0
  /-- The sure event has measure one. Use the lemma `apply_univ`. -/
  univ' : toFun Set.univ = 1
  /-- Two events compare as their differences do. Use the lemma `qualAdd`. -/
  qualAdd' : ∀ A B, toFun A ≤ toFun B ↔ toFun (A \ B) ≤ toFun (B \ A)

namespace QualAddMeasure

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {W : Type*}

instance : FunLike (QualAddMeasure K W) (Set W) K where
  coe := toFun
  coe_injective m m' _ := by cases m; cases m'; congr

@[simp] theorem coe_mk (f : Set W → K) (h₁ h₂ h₃ h₄) :
    ⇑(⟨f, h₁, h₂, h₃, h₄⟩ : QualAddMeasure K W) = f := rfl

@[ext] theorem ext {m m' : QualAddMeasure K W} (h : ∀ A, m A = m' A) : m = m' :=
  DFunLike.ext m m' h

variable (m : QualAddMeasure K W)

theorem nonneg (A : Set W) : 0 ≤ m A := m.nonneg' A

@[simp] theorem apply_empty : m ∅ = 0 := m.empty'

@[simp] theorem apply_univ : m Set.univ = 1 := m.univ'

theorem qualAdd (A B : Set W) : m A ≤ m B ↔ m (A \ B) ≤ m (B \ A) := m.qualAdd' A B

/-- A qualitatively additive measure induces a qualitative probability. -/
instance : IsQualitativeProbability (m ⁻¹'o (· ≥ ·)) :=
  isQualitativeProbability_preimage_ge_iff.2 ⟨by simp, fun A ↦ by simpa using m.nonneg A, m.qualAdd⟩

protected theorem monotone : Monotone m := isLikelihoodMono_preimage_ge_iff.1 inferInstance

instance : OrderHomClass (QualAddMeasure K W) (Set W) K where
  map_rel m _ _ h := m.monotone h

theorem apply_le_one (A : Set W) : m A ≤ 1 := m.apply_univ ▸ m.monotone (Set.subset_univ A)

/-- A function with `f ∅ = 0` and `f Set.univ = 1` whose induced order is a qualitative
probability is a qualitatively additive measure. -/
def ofInduced (f : Set W → K) [h : IsQualitativeProbability (f ⁻¹'o (· ≥ ·))] (h0 : f ∅ = 0)
    (h1 : f Set.univ = 1) : QualAddMeasure K W where
  toFun := f
  nonneg' A := h0 ▸ (isQualitativeProbability_preimage_ge_iff.1 h).2.1 A
  empty' := h0
  univ' := h1
  qualAdd' := (isQualitativeProbability_preimage_ge_iff.1 h).2.2

@[simp] theorem coe_ofInduced (f : Set W → K) [IsQualitativeProbability (f ⁻¹'o (· ≥ ·))]
    (h0 : f ∅ = 0) (h1 : f Set.univ = 1) : ⇑(ofInduced f h0 h1) = f := rfl

end QualAddMeasure

end ComparativeProbability

/-! ### Probability measures -/

namespace MeasureTheory.Measure

open ComparativeProbability

variable {W : Type*} [MeasurableSpace W]

theorem preimage_ge_iff_real (μ : Measure W) [IsFiniteMeasure μ] {A B : Set W} :
    (μ ⁻¹'o (· ≥ ·)) A B ↔ μ.real B ≤ μ.real A :=
  (ENNReal.toReal_le_toReal (measure_ne_top μ B) (measure_ne_top μ A)).symm

/-- A finite measure and its real values induce the same order. -/
theorem preimage_ge_real (μ : Measure W) [IsFiniteMeasure μ] :
    μ.real ⁻¹'o (· ≥ ·) = μ ⁻¹'o (· ≥ ·) :=
  funext₂ fun _ _ ↦ propext μ.preimage_ge_iff_real.symm

theorem asymmRel_preimage_ge_iff_real (μ : Measure W) [IsFiniteMeasure μ] {A B : Set W} :
    AsymmRel (μ ⁻¹'o (· ≥ ·)) A B ↔ μ.real B < μ.real A := by
  rw [AsymmRel, μ.preimage_ge_iff_real, μ.preimage_ge_iff_real, not_le]
  exact ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩

theorem measure_le_iff_sdiff_le (μ : Measure W) [IsFiniteMeasure μ] {A B : Set W}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : μ A ≤ μ B ↔ μ (A \ B) ≤ μ (B \ A) := by
  rw [← measure_sdiff_add_inter A hB, ← measure_sdiff_add_inter B hA, Set.inter_comm B A]
  exact ENNReal.add_le_add_iff_right (measure_ne_top μ _)

section Discrete

variable [DiscreteMeasurableSpace W]

/-- The image of a measure under `f` compares two sets as the measure compares their preimages. -/
theorem preimage_ge_map {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] (μ : Measure α)
    (f : α → W) : (μ.map f) ⁻¹'o (· ≥ ·) = Set.preimage f ⁻¹'o (μ ⁻¹'o (· ≥ ·)) :=
  funext₂ fun A B ↦ by
    simp only [Order.Preimage, map_apply .of_discrete .of_discrete]

/-- The preimage of a measure under an injection `f` compares two sets as the measure compares
their images. -/
theorem preimage_ge_comap {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) {f : W → α} (hf : Function.Injective f) :
    (μ.comap f) ⁻¹'o (· ≥ ·) = Set.image f ⁻¹'o (μ ⁻¹'o (· ≥ ·)) :=
  funext₂ fun A B ↦ by
    simp only [Order.Preimage, comap_apply _ hf (fun _ _ ↦ .of_discrete) μ .of_discrete]

variable (μ : Measure W) [IsProbabilityMeasure μ]

/-- A probability measure on a discrete space induces a qualitative probability. -/
instance : IsQualitativeProbability (μ ⁻¹'o (· ≥ ·)) :=
  isQualitativeProbability_preimage_ge_iff.2
    ⟨by simp, fun _ ↦ by simp, fun _ _ ↦ μ.measure_le_iff_sdiff_le .of_discrete .of_discrete⟩

/-- A probability measure is qualitatively additive through its real values. -/
noncomputable def toQualAdd : QualAddMeasure ℝ W :=
  have : IsQualitativeProbability (μ.real ⁻¹'o (· ≥ ·)) := μ.preimage_ge_real ▸ inferInstance
  .ofInduced μ.real measureReal_empty probReal_univ

@[simp] theorem coe_toQualAdd : ⇑μ.toQualAdd = μ.real := rfl

end Discrete

end MeasureTheory.Measure
