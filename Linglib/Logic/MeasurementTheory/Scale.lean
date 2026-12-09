module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Image
public import Linglib.Logic.MeasurementTheory.CresswellDegree
public import Linglib.Logic.MeasurementTheory.Homogeneity

import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Order.Monotone.Extension

/-!
# Ordinal scales

A measure `μ : E → D` represents the order `μ ⁻¹'o (· ≤ ·)` that it induces on the things measured.
The classes of things measuring the same are the degrees of that order, and they are the values of
the measure in their order. Two measures represent one order exactly when the second is the first
followed by an order embedding of its range, which is what makes the scale ordinal. On a finite
domain that embedding extends to an order automorphism of the degrees, taken from any set of
automorphisms that is homogeneous at every length.

A function of measures is reference invariant when it depends only on the order the measure
induces. That is invariance under every order embedding of the range of a measure, and it implies
invariance under every order embedding of the degrees. The two agree on a finite domain when the
automorphisms of the degrees are homogeneous at every length, and on any domain when the degrees
are the real numbers; they differ on a two-element scale, which has no change of scale but the
identity.

## Main results

* `MeasurementTheory.forall_le_iff_le_iff_exists_orderEmbedding`: two measures induce one order
  exactly when the second is the first followed by an order embedding of its range.
* `MeasurementTheory.exists_mem_eq_comp`: on a finite domain, two measures inducing one order
  differ by a member of any set of order automorphisms homogeneous at every length.
* `MeasurementTheory.factorsThrough_preimage_le_iff_forall_orderEmbedding`: depending only on the
  induced order is invariance under every order embedding of the range of a measure.
* `Function.FactorsThrough.invariant_univ`: a function of the induced order is invariant under
  every order embedding of the degrees.
* `MeasurementTheory.invariant_iff_factorsThrough`: on a finite domain, invariance under a set of
  order automorphisms homogeneous at every length is dependence on the induced order.
* `MeasurementTheory.invariant_univ_iff_factorsThrough_real`: for real-valued measures on any
  domain, invariance under every order embedding of the reals is dependence on the induced order.
* `MeasurementTheory.exists_invariant_univ_not_factorsThrough`: on a two-element scale a function
  invariant under every order embedding need not depend only on the induced order.

## Implementation notes

A measure is a bare function and the order it represents is the one it induces, so that two
measures represent one order when `∀ a b, ν a ≤ ν b ↔ μ a ≤ μ b`. Depending only on that order is
`Function.FactorsThrough`. The reparametrization is an order embedding of the range of the first
measure, and need not extend to the whole degree type. A measure whose values are an increasing
sequence of reals and its limit orders alike with one whose values are the same sequence and a
point above the limit, and no order embedding of the reals carries the second to the first. For
real-valued measures the invariance theorem therefore passes through a third measure, the sum of
bounded copies of the two, which is each of them followed by an order embedding of the reals.

## TODO

* Invariance under every order embedding of the degrees is dependence on the induced order whenever
  any two measures that order alike are joined by a chain of such embeddings. Prove that they are
  in a countable dense order, by amalgamation of linear orders, and settle it for an arbitrary
  ordered field.

## References

* [krantz-1971]
* [luce-krantz-suppes-tversky-1990]
-/

@[expose] public section

open Function Set

namespace MeasurementTheory

variable {E D D' β : Type*}

/-! ### Uniqueness -/

/-- Two measures order alike exactly when the second is the first followed by an order embedding
of its range. -/
-- [luce-krantz-suppes-tversky-1990] Theorem 22.2, p. 287, for an order
theorem forall_le_iff_le_iff_exists_orderEmbedding [PartialOrder D] [PartialOrder D'] {μ : E → D}
    {ν : E → D'} :
    (∀ a b, ν a ≤ ν b ↔ μ a ≤ μ b) ↔ ∃ g : range μ ↪o D', ν = g ∘ rangeFactorization μ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hμ (a b : E) : (Preorder.trace fun a b ↦ μ b ≤ μ a).le a b ↔ μ a ≤ μ b :=
      Preorder.trace_le_iff_of_le fun _ _ ↦ .rfl
    have hν (a b : E) := (hμ a b).trans (h a b).symm
    exact ⟨(CresswellDegree.orderIsoRange μ hμ).symm.toOrderEmbedding.trans
      (CresswellDegree.lift ν hν), funext fun a ↦ by simp⟩
  · rintro ⟨g, rfl⟩ a b
    exact g.le_iff_le

/-- On a finite domain two measures that order alike differ by a member of any set of order
automorphisms that is homogeneous at every length. -/
theorem exists_mem_eq_comp [Finite E] [LinearOrder D] {S : Set (D ≃o D)}
    (hS : ∀ M, IsPointHomogeneous S M) {μ ν : E → D} (h : ∀ a b, ν a ≤ ν b ↔ μ a ≤ μ b) :
    ∃ g ∈ S, ν = g ∘ μ := by
  classical
  obtain ⟨g₀, rfl⟩ := forall_le_iff_le_iff_exists_orderEmbedding.1 h
  have : Fintype E := Fintype.ofFinite E
  let T : Finset D := Finset.univ.image μ
  have hmem (i : Fin T.card) : (T.orderEmbOfFin rfl i : D) ∈ range μ := by
    obtain ⟨e, -, he⟩ := Finset.mem_image.1 (T.orderEmbOfFin_mem rfl i)
    exact ⟨e, he⟩
  obtain ⟨g, hgS, hg⟩ := hS T.card (fun i ↦ T.orderEmbOfFin rfl i)
    (fun i ↦ g₀ ⟨_, hmem i⟩) (T.orderEmbOfFin rfl).strictMono
    fun i j hij ↦ g₀.strictMono (Subtype.mk_lt_mk.2 ((T.orderEmbOfFin rfl).strictMono hij))
  refine ⟨g, hgS, funext fun e ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, T.orderEmbOfFin rfl i = μ e := by
    have he : μ e ∈ (T : Set D) := Finset.mem_image_of_mem μ (Finset.mem_univ e)
    rwa [← Finset.range_orderEmbOfFin T rfl] at he
  calc g₀ (rangeFactorization μ e) = g₀ ⟨T.orderEmbOfFin rfl i, hmem i⟩ :=
        congrArg g₀ (Subtype.ext hi.symm)
    _ = g (T.orderEmbOfFin rfl i) := (hg i).symm
    _ = g (μ e) := by rw [hi]

/-- On a finite domain two measures in an ordered field that order alike differ by an order
automorphism of the field. -/
-- [krantz-1971] Theorem 1, p. 15
theorem exists_orderIso_eq_comp [Finite E] {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {μ ν : E → K} (h : ∀ a b, ν a ≤ ν b ↔ μ a ≤ μ b) :
    ∃ g : K ≃o K, ν = g ∘ μ :=
  let ⟨g, _, hg⟩ := exists_mem_eq_comp isPointHomogeneous_univ h
  ⟨g, hg⟩

/-! ### Reference invariance -/

/-- A function of measures depends only on the order the measure induces exactly when it agrees
on any two measures that order alike. -/
-- [luce-krantz-suppes-tversky-1990] Definition 22.1, p. 274
theorem factorsThrough_preimage_le_iff [LE D] {a : (E → D) → β} :
    FactorsThrough a (fun μ ↦ μ ⁻¹'o (· ≤ ·)) ↔
      ∀ μ ν : E → D, (∀ x y, μ x ≤ μ y ↔ ν x ≤ ν y) → a μ = a ν :=
  ⟨fun h _ _ hμν ↦ h (funext₂ fun x y ↦ propext (hμν x y)),
    fun h μ ν hμν ↦ h μ ν fun x y ↦ iff_of_eq (congrFun₂ hμν x y)⟩

/-- A function of measures depends only on the order the measure induces exactly when no order
embedding of the range of a measure changes its value. -/
-- [luce-krantz-suppes-tversky-1990] Theorem 22.3, p. 287, for an order
theorem factorsThrough_preimage_le_iff_forall_orderEmbedding [PartialOrder D]
    {a : (E → D) → β} :
    FactorsThrough a (fun μ ↦ μ ⁻¹'o (· ≤ ·)) ↔
      ∀ (μ : E → D) (g : range μ ↪o D), a (g ∘ rangeFactorization μ) = a μ := by
  rw [factorsThrough_preimage_le_iff]
  refine ⟨fun h μ g ↦ h _ _ fun x y ↦ g.le_iff_le, fun h μ ν hμν ↦ ?_⟩
  obtain ⟨g, rfl⟩ := forall_le_iff_le_iff_exists_orderEmbedding.1 fun x y ↦ (hμν x y).symm
  exact (h μ g).symm

/-! ### Invariance under changes of scale -/

/-- A function of measures that depends only on the induced order is invariant under every
strictly increasing change of scale. -/
theorem _root_.Function.FactorsThrough.invariant_univ [LE D] {a : (E → D) → β}
    (h : FactorsThrough a fun μ ↦ μ ⁻¹'o (· ≤ ·)) : Invariant (univ : Set (D ↪o D)) a :=
  h.invariant fun g _ μ ↦ preimage_le_smul g μ

/-- Comparing two measures is invariant under every strictly increasing change of scale. -/
theorem invariant_univ_lt [LinearOrder D] (x y : E) :
    Invariant (univ : Set (D ↪o D)) fun μ : E → D ↦ μ y < μ x :=
  (factorsThrough_preimage_le_iff.2 fun μ ν h ↦ by simp only [← not_le, h x y]).invariant_univ

/-- On a finite domain, invariance under a set of order automorphisms that is homogeneous at every
length is dependence on the induced order alone. -/
theorem invariant_iff_factorsThrough [Finite E] [LinearOrder D] {S : Set (D ≃o D)}
    (hS : ∀ M, IsPointHomogeneous S M) {a : (E → D) → β} :
    Invariant S a ↔ FactorsThrough a fun μ ↦ μ ⁻¹'o (· ≤ ·) :=
  invariant_iff_factorsThrough_of_eqvGen (fun g _ μ ↦ preimage_le_smul g.toOrderEmbedding μ)
    fun μ ν hμν ↦
      let ⟨g, hg, e⟩ := exists_mem_eq_comp hS (μ := μ) (ν := ν) fun x y ↦
        (iff_of_eq (congrFun₂ hμν x y)).symm
      .rel _ _ ⟨g, hg, e.symm⟩

/-- On a finite domain, invariance under every strictly increasing change of scale of an ordered
field is dependence on the induced order alone. -/
theorem invariant_univ_iff_factorsThrough [Finite E] {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a : (E → K) → β} :
    Invariant (univ : Set (K ↪o K)) a ↔ FactorsThrough a fun μ ↦ μ ⁻¹'o (· ≤ ·) :=
  ⟨fun h ↦ (invariant_iff_factorsThrough isPointHomogeneous_univ).1 fun g _ μ ↦
    h g.toOrderEmbedding (mem_univ _) μ, FactorsThrough.invariant_univ⟩

/-- A real-valued measure followed by an order embedding of the reals is its sum with any bounded
measure that orders alike. -/
private theorem exists_orderEmbedding_smul_eq_add {μ ν : E → ℝ}
    (h : ∀ a b, ν a ≤ ν b ↔ μ a ≤ μ b) (hl : BddBelow (range ν)) (hu : BddAbove (range ν)) :
    ∃ g : ℝ ↪o ℝ, g • μ = μ + ν := by
  classical
  obtain ⟨g₀, rfl⟩ := forall_le_iff_le_iff_exists_orderEmbedding.1 h
  let f : ℝ → ℝ := fun r ↦ if hr : r ∈ range μ then g₀ ⟨r, hr⟩ else 0
  have hf (e : E) : f (μ e) = g₀ (rangeFactorization μ e) := dite_eq_left (mem_range_self e)
  have hmono : MonotoneOn f (range μ) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [hf, hf]
    exact g₀.monotone hxy
  have himg : f '' range μ = range (g₀ ∘ rangeFactorization μ) := by
    rw [← range_comp]
    exact congrArg range (funext hf)
  obtain ⟨k, hk, hfk⟩ := hmono.exists_monotone_extension (himg ▸ hl) (himg ▸ hu)
  exact ⟨.ofStrictMono (fun x ↦ x + k x) (strictMono_id.add_monotone hk), funext fun e ↦
    congrArg (μ e + ·) ((hfk (mem_range_self e)).symm.trans (hf e))⟩

/-- For real-valued measures on any domain, invariance under every strictly increasing change of
scale is dependence on the induced order alone. -/
theorem invariant_univ_iff_factorsThrough_real {a : (E → ℝ) → β} :
    Invariant (univ : Set (ℝ ↪o ℝ)) a ↔ FactorsThrough a fun μ ↦ μ ⁻¹'o (· ≤ ·) := by
  refine invariant_iff_factorsThrough_of_eqvGen (fun g _ μ ↦ preimage_le_smul g μ) fun μ ν hμν ↦ ?_
  let b : ℝ ↪o ℝ := (orderIsoIooNegOneOne ℝ).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hb (ρ : E → ℝ) : BddBelow (range (b • ρ)) ∧ BddAbove (range (b • ρ)) :=
    ⟨⟨-1, by rintro _ ⟨e, rfl⟩; exact (orderIsoIooNegOneOne ℝ (ρ e)).2.1.le⟩,
      ⟨1, by rintro _ ⟨e, rfl⟩; exact (orderIsoIooNegOneOne ℝ (ρ e)).2.2.le⟩⟩
  have hbb (x y : E) : (b • μ) x ≤ (b • μ) y ↔ (b • ν) x ≤ (b • ν) y :=
    b.le_iff_le.trans ((iff_of_eq (congrFun₂ hμν x y)).trans b.le_iff_le.symm)
  obtain ⟨g, hg⟩ := exists_orderEmbedding_smul_eq_add (fun x y ↦ (hbb x y).symm) (hb ν).1 (hb ν).2
  obtain ⟨g', hg'⟩ := exists_orderEmbedding_smul_eq_add hbb (hb μ).1 (hb μ).2
  have step (g : ℝ ↪o ℝ) (ρ : E → ℝ) :
      Relation.EqvGen (fun μ ν ↦ ∃ g ∈ (univ : Set (ℝ ↪o ℝ)), g • μ = ν) ρ (g • ρ) :=
    .rel _ _ ⟨g, mem_univ _, rfl⟩
  have hν := ((step b ν).trans _ _ _ (step g' _)).symm
  rw [hg', add_comm, ← hg] at hν
  exact ((step b μ).trans _ _ _ (step g _)).trans _ _ _ hν

/-- On a two-element scale a function of measures invariant under every strictly increasing change
of scale need not depend only on the induced order. -/
theorem exists_invariant_univ_not_factorsThrough :
    ∃ a : (Unit → Bool) → Bool, Invariant (univ : Set (Bool ↪o Bool)) a ∧
      ¬ FactorsThrough a fun μ ↦ μ ⁻¹'o (· ≤ ·) := by
  refine ⟨fun μ ↦ μ (), fun g _ μ ↦ ?_, fun h ↦ Bool.false_ne_true <|
    @h (fun _ ↦ false) (fun _ ↦ true) (funext₂ fun _ _ ↦ propext ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩)⟩
  obtain ⟨h₀, h₁⟩ : g false = false ∧ g true = true :=
    (by decide : ∀ x y : Bool, x < y → x = false ∧ y = true) _ _ (g.lt_iff_lt.2 (by decide))
  change g (μ ()) = μ ()
  cases μ () <;> assumption

end MeasurementTheory
