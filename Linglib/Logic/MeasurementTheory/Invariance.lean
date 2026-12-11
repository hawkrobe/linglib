module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Logic.Relation

/-!
# Invariance under changes of scale

A change of scale acts on the degrees, and so on every measure. A function of measures is invariant
under a set of changes of scale when none of them changes its value, and a statement invariant
under the changes of a scale is meaningful on it. The changes of an ordinal scale are the strictly
increasing maps, those of an interval scale the positive affine maps, and those of a ratio scale,
whose degrees are positive, the similarities. These are the maps relating any two measures of an
order, of the differences of a torsor, and of an ordered group, as `Scale`, `Difference` and
`Extensive` show.

## Main definitions

* `MeasurementTheory.Invariant S a`: no change of scale in `S` changes the value of the function
  `a` of measures.
* `MeasurementTheory.positiveAffine`: the maps `t ↦ a * t + b` with `0 < a`.
* `MeasurementTheory.similarity`: the maps `t ↦ a * t` with `0 < a`.

## Main results

* `MeasurementTheory.invariant_rel_iff`: a relation between degrees, read at the measures of two
  distinct things, is invariant exactly when every change of scale preserves and reflects it.
* `MeasurementTheory.invariant_iff_factorsThrough_of_eqvGen`: when measures with the same value of
  an invariant are joined by chains of changes of scale, invariance is dependence on that
  invariant.

## Implementation notes

The changes of scale are elements of a type acting on the degrees, such as the order embeddings
`D ↪o D`, so that a vector of changes of scale acts on a vector of degrees coordinatewise.
`positiveAffine` and `similarity` are sets in any type of maps of an ordered semiring, so that the
same definition serves order embeddings and order automorphisms.

## References

* [stevens-1946]
* [luce-krantz-suppes-tversky-1990]
-/

@[expose] public section

open Set

namespace MeasurementTheory

variable {G D E β K F : Type*}

/-- A function of measures is invariant under a set of changes of scale when none of them changes
its value: invariance under the permissible transformations of a scale. -/
-- [luce-krantz-suppes-tversky-1990] section 22.3.1
def Invariant [SMul G D] (S : Set G) (a : (E → D) → β) : Prop :=
  ∀ g ∈ S, ∀ μ, a (g • μ) = a μ

theorem Invariant.mono [SMul G D] {S T : Set G} (h : S ⊆ T) {a : (E → D) → β}
    (ha : Invariant T a) : Invariant S a :=
  fun g hg ↦ ha g (h hg)

/-- A relation between degrees that every change of scale in a set preserves and reflects holds of
the measures of two things invariantly. -/
theorem invariant_of_forall_rel_iff [SMul G D] {S : Set G} {T : D → D → Prop}
    (h : ∀ g ∈ S, ∀ x y, T (g • x) (g • y) ↔ T x y) (a b : E) :
    Invariant S fun μ : E → D ↦ T (μ a) (μ b) :=
  fun g hg μ ↦ propext (h g hg (μ a) (μ b))

/-- A relation between degrees, read at the measures of two distinct things, is invariant under a
set of changes of scale exactly when each of them preserves and reflects the relation. -/
-- [luce-krantz-suppes-tversky-1990] section 22.3.2 states invariance for a relation on the numbers
theorem invariant_rel_iff [SMul G D] {S : Set G} {T : D → D → Prop} {a b : E} (hab : a ≠ b) :
    Invariant S (fun μ : E → D ↦ T (μ a) (μ b)) ↔ ∀ g ∈ S, ∀ x y, T (g • x) (g • y) ↔ T x y := by
  refine ⟨fun h g hg x y ↦ ?_, fun h ↦ invariant_of_forall_rel_iff h a b⟩
  classical
  simpa [hab.symm] using (h g hg fun e ↦ if e = a then x else y).to_iff

/-- A function of measures that depends only on an invariant of them is invariant. -/
theorem _root_.Function.FactorsThrough.invariant [SMul G D] {S : Set G} {γ : Type*}
    {a : (E → D) → β} {π : (E → D) → γ} (h : Function.FactorsThrough a π) (hπ : Invariant S π) :
    Invariant S a :=
  fun g hg μ ↦ h (hπ g hg μ)

/-- A function of measures invariant under a set of changes of scale agrees on any two measures
joined by a chain of them. -/
theorem Invariant.eq_of_eqvGen [SMul G D] {S : Set G} {a : (E → D) → β} (ha : Invariant S a)
    {μ ν : E → D} (h : Relation.EqvGen (fun μ ν ↦ ∃ g ∈ S, g • μ = ν) μ ν) : a μ = a ν := by
  induction h with
  | rel _ _ h => obtain ⟨g, hg, rfl⟩ := h; exact (ha g hg _).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- When any two measures with the same value of an invariant are joined by a chain of changes of
scale, invariance is dependence on that invariant alone. -/
theorem invariant_iff_factorsThrough_of_eqvGen [SMul G D] {S : Set G} {γ : Type*}
    {a : (E → D) → β} {π : (E → D) → γ} (hπ : Invariant S π)
    (h : ∀ μ ν, π μ = π ν → Relation.EqvGen (fun μ ν ↦ ∃ g ∈ S, g • μ = ν) μ ν) :
    Invariant S a ↔ Function.FactorsThrough a π :=
  ⟨fun ha μ ν e ↦ ha.eq_of_eqvGen (h μ ν e), fun ha ↦ ha.invariant hπ⟩

/-- The order a measure induces is unchanged by an order embedding of the degrees. -/
theorem preimage_le_smul [LE D] (g : D ↪o D) (μ : E → D) :
    (g • μ) ⁻¹'o (· ≤ ·) = μ ⁻¹'o (· ≤ ·) :=
  funext₂ fun x y ↦ propext (show g (μ x) ≤ g (μ y) ↔ μ x ≤ μ y from g.map_rel_iff)

section Semiring

variable [Semiring K] [PartialOrder K] [FunLike F K K]

/-- The positive affine maps `t ↦ a * t + b` with `0 < a`, the changes of scale of an interval
scale. -/
def positiveAffine : Set F := {g | ∃ a : K, 0 < a ∧ ∃ b : K, ∀ t, g t = a * t + b}

/-- The similarities `t ↦ a * t` with `0 < a`, the changes of unit of a scale with a zero; on
positive degrees they are the changes of scale of a ratio scale. -/
def similarity : Set F := {g | ∃ a : K, 0 < a ∧ ∀ t, g t = a * t}

theorem similarity_subset_positiveAffine : (similarity : Set F) ⊆ positiveAffine :=
  fun _ ⟨a, ha, hg⟩ ↦ ⟨a, ha, 0, fun t ↦ by rw [hg, add_zero]⟩

end Semiring

end MeasurementTheory
