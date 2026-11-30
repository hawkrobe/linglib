module

public import Linglib.Core.Order.Antisymmetrization
public import Linglib.Logic.ComparativeProbability.Defs
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.RelClasses

/-!
# The likelihood order a function induces

A function `f` from a Boolean algebra of events to an ordered type compares events by their
values: `a` is at least as likely as `b` when `f b ≤ f a`. This is the preimage of `≥` along `f`,
so it is transitive when the values are preordered and total when they are linearly ordered.
Each axiom of comparative probability on the induced order is a condition on `f`: the order is
monotone iff `f` is, non-trivial iff `f ⊥ < f ⊤`, and qualitatively additive iff `f` compares two
events as it compares their differences.

A qualitatively additive measure is a function on the subsets of `W` with `m ∅ = 0`,
`m Set.univ = 1` and `m A ≤ m B ↔ m (A \ B) ≤ m (B \ A)`. It induces a qualitative probability and
is monotone. A probability measure is one through its real values, and the order a measure induces
is pulled back along preimages by `Measure.map` and along images by `Measure.comap`.

## Main definitions

* `ComparativeProbability.inducedGe`: the order a function induces.
* `ComparativeProbability.QualAddMeasure`: qualitatively additive measures, applied as functions
  `m A`.
* `MeasureTheory.Measure.toQualAdd`: a probability measure as a qualitatively additive measure.

## Main statements

* `ComparativeProbability.isLikelihoodMono_inducedGe_iff`,
  `ComparativeProbability.isQualitativeAdditive_inducedGe_iff`,
  `ComparativeProbability.isNontrivial_inducedGe_iff`,
  `ComparativeProbability.isComplementReversing_inducedGe_iff`: each axiom on the induced order as
  a condition on the function.
* `ComparativeProbability.isQualitativeProbability_inducedGe_iff`: when the induced order is a
  qualitative probability.
* `MeasureTheory.Measure.inducedGe_map`, `MeasureTheory.Measure.inducedGe_comap`: the orders
  induced by the image and by the preimage of a measure.

## Implementation notes

The induced order is an abbreviation of `Order.Preimage`, so mathlib's instances for preimages of
relations apply to it, and pulling it back along a map of events is a composition of functions.

A qualitatively additive measure is defined on every subset, where Holliday and Icard take a
σ-algebra of events; a measure is compared on a `DiscreteMeasurableSpace` for the same reason. It
is not a measure, so it stays a structure valued in an ordered field.

## References

* [holliday-icard-2013]
* [scott-1964]
-/

@[expose] public section

open MeasureTheory

namespace ComparativeProbability

/-! ### The order a function induces -/

section Induced

variable {α β : Type*}

/-- `inducedGe f` is the comparative likelihood `a ≿ b ↔ f b ≤ f a` that a function `f` on events
induces, the preimage of `≥` along `f`. -/
abbrev inducedGe [LE β] (f : α → β) : α → α → Prop := f ⁻¹'o (· ≥ ·)

theorem inducedGe_apply [LE β] {f : α → β} {a b : α} : inducedGe f a b ↔ f b ≤ f a := Iff.rfl

variable [BooleanAlgebra α] {f : α → β}

theorem isLikelihoodMono_inducedGe_iff [Preorder β] :
    IsLikelihoodMono (inducedGe f) ↔ Monotone f :=
  ⟨fun h _ _ hab ↦ h.mono _ _ hab, fun h ↦ ⟨fun _ _ hab ↦ h hab⟩⟩

theorem isComplementReversing_inducedGe_iff [LE β] :
    IsComplementReversing (inducedGe f) ↔ ∀ a b, f a ≤ f b → f bᶜ ≤ f aᶜ :=
  ⟨fun h a b ↦ h.complRev b a, fun h ↦ ⟨fun a b ↦ h b a⟩⟩

theorem isQualitativeAdditive_inducedGe_iff [LE β] :
    IsQualitativeAdditive (inducedGe f) ↔ ∀ a b, f a ≤ f b ↔ f (a \ b) ≤ f (b \ a) :=
  ⟨fun h a b ↦ h.qadd b a, fun h ↦ ⟨fun a b ↦ h b a⟩⟩

theorem isNontrivial_inducedGe_iff [LinearOrder β] : IsNontrivial (inducedGe f) ↔ f ⊥ < f ⊤ :=
  ⟨fun h ↦ lt_of_not_ge h.bot_not_ge_top, fun h ↦ ⟨not_le.2 h⟩⟩

/-- The order a function `f` induces is a qualitative probability iff `f ⊥ < f ⊤`, `f ⊥ ≤ f a` for
every `a`, and `f` compares two events as it compares their differences. These are de Finetti's
axioms (i), (ii) and (v) read through `f`; every induced order is total and transitive. -/
theorem isQualitativeProbability_inducedGe_iff [LinearOrder β] :
    IsQualitativeProbability (inducedGe f) ↔
      f ⊥ < f ⊤ ∧ (∀ a, f ⊥ ≤ f a) ∧ ∀ a b, f a ≤ f b ↔ f (a \ b) ≤ f (b \ a) :=
  ⟨fun _ ↦ ⟨isNontrivial_inducedGe_iff.1 inferInstance, rel_bot (r := inducedGe f),
      isQualitativeAdditive_inducedGe_iff.1 inferInstance⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦
      { toIsNontrivial := isNontrivial_inducedGe_iff.2 h₁
        toIsQualitativeAdditive := isQualitativeAdditive_inducedGe_iff.2 h₃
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
instance : IsQualitativeProbability (inducedGe m) :=
  isQualitativeProbability_inducedGe_iff.2 ⟨by simp, fun A ↦ by simpa using m.nonneg A, m.qualAdd⟩

protected theorem monotone : Monotone m := isLikelihoodMono_inducedGe_iff.1 inferInstance

instance : OrderHomClass (QualAddMeasure K W) (Set W) K where
  map_rel m _ _ h := m.monotone h

theorem apply_le_one (A : Set W) : m A ≤ 1 := m.apply_univ ▸ m.monotone (Set.subset_univ A)

/-- A function with `f ∅ = 0` and `f Set.univ = 1` whose induced order is a qualitative
probability is a qualitatively additive measure. -/
def ofInduced (f : Set W → K) [h : IsQualitativeProbability (inducedGe f)] (h0 : f ∅ = 0)
    (h1 : f Set.univ = 1) : QualAddMeasure K W where
  toFun := f
  nonneg' A := h0 ▸ (isQualitativeProbability_inducedGe_iff.1 h).2.1 A
  empty' := h0
  univ' := h1
  qualAdd' := (isQualitativeProbability_inducedGe_iff.1 h).2.2

@[simp] theorem coe_ofInduced (f : Set W → K) [IsQualitativeProbability (inducedGe f)]
    (h0 : f ∅ = 0) (h1 : f Set.univ = 1) : ⇑(ofInduced f h0 h1) = f := rfl

end QualAddMeasure

end ComparativeProbability

/-! ### Probability measures -/

namespace MeasureTheory.Measure

open ComparativeProbability

variable {W : Type*} [MeasurableSpace W]

theorem inducedGe_iff_real (μ : Measure W) [IsFiniteMeasure μ] {A B : Set W} :
    inducedGe μ A B ↔ μ.real B ≤ μ.real A :=
  (ENNReal.toReal_le_toReal (measure_ne_top μ B) (measure_ne_top μ A)).symm

/-- A finite measure and its real values induce the same order. -/
theorem inducedGe_real (μ : Measure W) [IsFiniteMeasure μ] : inducedGe μ.real = inducedGe μ :=
  funext₂ fun _ _ ↦ propext μ.inducedGe_iff_real.symm

theorem asymmRel_inducedGe_iff_real (μ : Measure W) [IsFiniteMeasure μ] {A B : Set W} :
    AsymmRel (inducedGe μ) A B ↔ μ.real B < μ.real A := by
  rw [AsymmRel, μ.inducedGe_iff_real, μ.inducedGe_iff_real, not_le]
  exact ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩

theorem measure_le_iff_sdiff_le (μ : Measure W) [IsFiniteMeasure μ] {A B : Set W}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : μ A ≤ μ B ↔ μ (A \ B) ≤ μ (B \ A) := by
  rw [← measure_sdiff_add_inter A hB, ← measure_sdiff_add_inter B hA, Set.inter_comm B A]
  exact ENNReal.add_le_add_iff_right (measure_ne_top μ _)

section Discrete

variable [DiscreteMeasurableSpace W]

/-- The image of a measure under `f` compares two sets as the measure compares their preimages. -/
theorem inducedGe_map {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] (μ : Measure α)
    (f : α → W) : inducedGe (μ.map f) = Set.preimage f ⁻¹'o inducedGe μ :=
  funext₂ fun A B ↦ by
    rw [Order.Preimage, inducedGe_apply, inducedGe_apply, map_apply .of_discrete .of_discrete,
      map_apply .of_discrete .of_discrete]

/-- The preimage of a measure under an injection `f` compares two sets as the measure compares
their images. -/
theorem inducedGe_comap {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] (μ : Measure α)
    {f : W → α} (hf : Function.Injective f) :
    inducedGe (μ.comap f) = Set.image f ⁻¹'o inducedGe μ :=
  funext₂ fun A B ↦ by
    rw [Order.Preimage, inducedGe_apply, inducedGe_apply,
      comap_apply _ hf (fun _ _ ↦ .of_discrete) μ .of_discrete,
      comap_apply _ hf (fun _ _ ↦ .of_discrete) μ .of_discrete]

variable (μ : Measure W) [IsProbabilityMeasure μ]

/-- A probability measure on a discrete space induces a qualitative probability. -/
instance : IsQualitativeProbability (inducedGe μ) :=
  isQualitativeProbability_inducedGe_iff.2
    ⟨by simp, fun _ ↦ by simp, fun _ _ ↦ μ.measure_le_iff_sdiff_le .of_discrete .of_discrete⟩

/-- A probability measure is qualitatively additive through its real values. -/
noncomputable def toQualAdd : QualAddMeasure ℝ W :=
  have : IsQualitativeProbability (inducedGe μ.real) := μ.inducedGe_real ▸ inferInstance
  .ofInduced μ.real measureReal_empty probReal_univ

@[simp] theorem coe_toQualAdd : ⇑μ.toQualAdd = μ.real := rfl

end Discrete

end MeasureTheory.Measure
