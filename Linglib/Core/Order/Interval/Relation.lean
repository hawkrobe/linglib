module

public import Linglib.Core.Order.Interval.Basic
public import Linglib.Core.Order.Interval.Fintype
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Sort

/-!
# Relations between nonempty intervals

We define the relation of one nonempty interval of a linear order to another. How one interval
stands to another is the order type of their four endpoints, recorded as the comparisons among
them, and the relations are the comparisons that two intervals realize, those of two intervals
among four points. An interval may be a point, so there are twenty-six: three between two points,
five between a point and an interval and five the other way round, and Allen's thirteen between two
intervals that are not points. They are the relations of Vilain's calculus of points and
intervals, which Ligozat's calculus of generalized intervals writes $A(\{1, 2\})$. The relation of
two intervals survives an order embedding, and two pairs of intervals stand in the same relation
exactly when a partial isomorphism pairs their endpoints. The converse of a relation, how the
second interval stands to the first, is its inverse.

## Main definitions

* `NonemptyInterval.Comparisons`: the comparisons among the endpoints of two intervals.
* `NonemptyInterval.Relation`: the comparisons that two intervals realize.
* `NonemptyInterval.relation`: the relation of one interval to another.

## Main results

* `NonemptyInterval.card_relation`: there are twenty-six relations.
* `NonemptyInterval.relation_map`: the relation of two intervals survives an order embedding.
* `NonemptyInterval.exists_partialIso_of_relation_eq`: two pairs of intervals in the same relation
  have their endpoints paired by a partial isomorphism.

## Implementation notes

A relation records whether each interval is a point; with the four cross comparisons alone
composition is not exact. The relations are enumerated from the intervals of `Fin 4` rather than
derived from the comparisons, so that `decide` over sets of relations runs through twenty-six
values and not through every assignment of comparisons.

## References

* [allen-1983]
* [ligozat-1991]
-/

@[expose] public section

namespace NonemptyInterval

/-- The comparisons among the endpoints of two intervals: the first interval's start and end
against the second's start and end, and each interval's start against its own end, `lt` for a
proper interval and `eq` for a point. -/
structure Comparisons where
  /-- The first interval's start against the second's start. -/
  fstFst : Ordering
  /-- The first interval's start against the second's end. -/
  fstSnd : Ordering
  /-- The first interval's end against the second's start. -/
  sndFst : Ordering
  /-- The first interval's end against the second's end. -/
  sndSnd : Ordering
  /-- The first interval's start against its end. -/
  firstShape : Ordering
  /-- The second interval's start against its end. -/
  secondShape : Ordering
  deriving DecidableEq

namespace Comparisons

/-- The comparisons among the endpoints of an interval from `a` to `b` and one from `c` to `d`. -/
def ofEndpoints {α : Type*} [LinearOrder α] (a b c d : α) : Comparisons :=
  ⟨compare a c, compare a d, compare b c, compare b d, compare a b, compare c d⟩

/-- The comparisons among endpoints survive a strictly monotone map. -/
theorem ofEndpoints_map {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (a b c d : α) :
    ofEndpoints (f a) (f b) (f c) (f d) = ofEndpoints a b c d := by
  simp only [ofEndpoints, ← cmp_eq_compare, hf.cmp_map_eq]

/-- The inverse of the comparisons reads them the other way, from the second interval to the
first. -/
instance : InvolutiveInv Comparisons where
  inv c := ⟨c.fstFst.swap, c.sndFst.swap, c.fstSnd.swap, c.sndSnd.swap, c.secondShape, c.firstShape⟩
  inv_inv c := by simp

@[simp] theorem inv_ofEndpoints {α : Type*} [LinearOrder α] (a b c d : α) :
    (ofEndpoints a b c d)⁻¹ = ofEndpoints c d a b := by
  simp [ofEndpoints, Inv.inv, ← Std.OrientedCmp.eq_swap]

/-- The comparisons that two intervals realize, those of two intervals among four points. -/
def realizable : Finset Comparisons :=
  (Finset.univ : Finset (NonemptyInterval (Fin 4) × NonemptyInterval (Fin 4))).image
    fun p ↦ ofEndpoints p.1.fst p.1.snd p.2.fst p.2.snd

theorem ofEndpoints_mem_realizable {α : Type*} [LinearOrder α] {a b c d : α} (hab : a ≤ b)
    (hcd : c ≤ d) : ofEndpoints a b c d ∈ realizable := by
  classical
  let s : Finset α := {a, b, c, d}
  let e : s ↪o Fin 4 :=
    (s.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb Finset.card_le_four)
  let a' : s := ⟨a, by simp [s]⟩
  let b' : s := ⟨b, by simp [s]⟩
  let c' : s := ⟨c, by simp [s]⟩
  let d' : s := ⟨d, by simp [s]⟩
  exact Finset.mem_image.2 ⟨(⟨(e a', e b'), e.monotone hab⟩, ⟨(e c', e d'), e.monotone hcd⟩),
    Finset.mem_univ _,
    (ofEndpoints_map e.strictMono ..).trans (ofEndpoints_map (Subtype.strictMono_coe _) ..)⟩

theorem inv_mem_realizable {c : Comparisons} (h : c ∈ realizable) : c⁻¹ ∈ realizable := by
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
  rw [inv_ofEndpoints]
  exact ofEndpoints_mem_realizable p.2.fst_le_snd p.1.fst_le_snd

end Comparisons

open Comparisons

/-- A relation is how one interval of a linear order stands to another: comparisons among the
endpoints of two intervals that some two intervals realize. -/
@[ext (flat := false)]
structure Relation extends Comparisons where
  /-- Two intervals realize the comparisons. -/
  mem_realizable : toComparisons ∈ realizable
  deriving DecidableEq

namespace Relation

/-- The relations are the realizable comparisons. -/
def equivRealizable : Relation ≃ { c // c ∈ realizable } where
  toFun r := ⟨r.toComparisons, r.mem_realizable⟩
  invFun c := ⟨c.1, c.2⟩

instance : Fintype Relation := Fintype.ofEquiv _ equivRealizable.symm

/-- The converse of a relation, how the second interval stands to the first, is its inverse. -/
instance : InvolutiveInv Relation where
  inv r := ⟨r.toComparisons⁻¹, inv_mem_realizable r.mem_realizable⟩
  inv_inv _ := Relation.ext (inv_inv _)

@[simp] theorem toComparisons_inv (r : Relation) : r⁻¹.toComparisons = r.toComparisons⁻¹ := rfl

/-- The position of the first interval relative to the second: before it, after it, or
overlapping it. -/
def position (r : Relation) : Ordering :=
  if r.sndFst = .lt then .lt else if r.fstSnd = .gt then .gt else .eq

end Relation

/-- There are twenty-six relations: Allen's thirteen between proper intervals, five between a
point and a proper interval, five between a proper interval and a point, and three between
points. -/
theorem card_relation : Fintype.card Relation = 26 := by decide +kernel

/-! ### The relation of two intervals -/

section LinearOrder

variable {T : Type*} [LinearOrder T]

/-- The relation of the interval `i` to the interval `j`. -/
def relation (i j : NonemptyInterval T) : Relation :=
  ⟨ofEndpoints i.fst i.snd j.fst j.snd, ofEndpoints_mem_realizable i.fst_le_snd j.fst_le_snd⟩

@[simp] theorem toComparisons_relation (i j : NonemptyInterval T) :
    (i.relation j).toComparisons = ofEndpoints i.fst i.snd j.fst j.snd := rfl

/-- The relation of two intervals survives an order embedding. -/
theorem relation_map {β : Type*} [LinearOrder β] (f : T ↪o β) (i j : NonemptyInterval T) :
    (i.map f.toOrderHom).relation (j.map f.toOrderHom) = i.relation j :=
  Relation.ext (ofEndpoints_map f.strictMono ..)

@[simp] theorem inv_relation (i j : NonemptyInterval T) : (i.relation j)⁻¹ = j.relation i :=
  Relation.ext (inv_ofEndpoints _ _ _ _)

theorem position_relation (i j : NonemptyInterval T) : i.position j = (i.relation j).position := by
  simp only [NonemptyInterval.position, Relation.position, relation, ofEndpoints,
    NonemptyInterval.Precedes, compare_lt_iff_lt, compare_gt_iff_gt]

end LinearOrder

/-- Every relation is that of two intervals among four points. -/
theorem exists_relation_eq (r : Relation) :
    ∃ i j : NonemptyInterval (Fin 4), i.relation j = r := by
  obtain ⟨p, -, h⟩ := Finset.mem_image.1 r.mem_realizable
  exact ⟨p.1, p.2, Relation.ext h⟩

/-! ### Partial isomorphisms

Mathlib's `Order.PartialIso` pairs finitely many points of two linear orders that compare alike,
so intervals whose endpoints it pairs stand in the same relation. -/

section PartialIso

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Intervals whose endpoints a partial isomorphism pairs stand in the same relation. -/
theorem relation_eq_of_mem_partialIso (f : Order.PartialIso α β) {I J : NonemptyInterval α}
    {i j : NonemptyInterval β} (h₁ : (I.fst, i.fst) ∈ f.val) (h₂ : (I.snd, i.snd) ∈ f.val)
    (h₃ : (J.fst, j.fst) ∈ f.val) (h₄ : (J.snd, j.snd) ∈ f.val) : I.relation J = i.relation j := by
  have h {a c : α} {b d : β} (hp : (a, b) ∈ f.val) (hq : (c, d) ∈ f.val) :
      compare a c = compare b d := by
    simpa only [cmp_eq_compare] using f.prop _ hp _ hq
  exact Relation.ext (by
    simp only [toComparisons_relation, ofEndpoints, h h₁ h₃, h h₁ h₄, h h₂ h₃, h h₂ h₄, h h₁ h₂,
      h h₃ h₄])

/-- Two pairs of intervals in the same relation have their endpoints paired by a partial
isomorphism. -/
theorem exists_partialIso_of_relation_eq {I K : NonemptyInterval α} {i k : NonemptyInterval β}
    (h : I.relation K = i.relation k) :
    ∃ f : Order.PartialIso α β, (I.fst, i.fst) ∈ f.val ∧ (I.snd, i.snd) ∈ f.val ∧
      (K.fst, k.fst) ∈ f.val ∧ (K.snd, k.snd) ∈ f.val := by
  have h' := congrArg Relation.toComparisons h
  simp only [toComparisons_relation, ofEndpoints, Comparisons.mk.injEq, ← cmp_eq_compare] at h'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h'
  have r {a b : α} {c d : β} (h : cmp a b = cmp c d) : cmp b a = cmp d c := by
    rw [← cmp_swap, h, cmp_swap]
  refine ⟨⟨{(I.fst, i.fst), (I.snd, i.snd), (K.fst, k.fst), (K.snd, k.snd)}, ?_⟩,
    by simp, by simp, by simp, by simp⟩
  intro p hp q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    simp [h1, h2, h3, h4, h5, h6, r h1, r h2, r h3, r h4, r h5, r h6]

end PartialIso

end NonemptyInterval
