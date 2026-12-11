module

public import Linglib.Semantics.Tense.Defs
public import Linglib.Logic.Temporal.HistoricalNecessity.Alternatives
public import Linglib.Logic.Temporal.HistoricalNecessity.Basic

/-!
# Modal bases oriented by a tense

An oriented base relates an index to the historical alternatives of its world at the times a
tense cell admits: a step along historical equivalence followed by a step in time. The base of the
nonpast reaches the alternatives at the same or a later time, that of the nonfuture those at the
same or an earlier time, and that of the future those at a later time.

## Main definitions

* `Temporal.TWFrame.orientedBase`: historical alternatives at the times of a tense cell.
* `Temporal.TWFrame.historicalBase`, `Temporal.TWFrame.actualHistoryBase`,
  `Temporal.TWFrame.futureHistoryBase`: the bases of the nonpast, the nonfuture and the future.

## Main results

* `Temporal.TWFrame.box_orientedBase`: necessity along an oriented base is historical necessity
  of necessity at the times of the cell.
* `Temporal.TWFrame.mem_actualHistoryBase_union_futureHistoryBase`: on a linear order the
  nonfuture and future bases together reach the alternatives at every time.

## References

* [condoravdi-2002]
* [klecha-2016]
* [abusch-1997]
-/

@[expose] public section

open Set
open scoped Denotes SetRel ModalLogic

namespace Temporal.TWFrame

variable {W T : Type*}

section Oriented

variable {C : PointAlgebra}

section Preorder

variable [Preorder T] (F : TWFrame W T) {s s' : Index W T}

/-- `F.orientedBase C` relates an index `⟨w, t⟩` to the indices `⟨v, u⟩` with `v` a historical
alternative of `w` at `t` and `u` standing to `t` in a position of the cell `C`. -/
def orientedBase (C : PointAlgebra) : SetRel (Index W T) (Index W T) :=
  F.historical ○ Index.temporal (PointAlgebra.toSetRel C)

/-- The oriented base of the nonpast: historical alternatives at the same or a later time
([condoravdi-2002]). -/
abbrev historicalBase : SetRel (Index W T) (Index W T) := F.orientedBase Tense.nonpast

/-- The oriented base of the nonfuture: historical alternatives at the same or an earlier time,
the doxastic base of [klecha-2016]. -/
abbrev actualHistoryBase : SetRel (Index W T) (Index W T) := F.orientedBase Tense.nonfuture

/-- The oriented base of the future: historical alternatives at a later time, the circumstantial
base of [klecha-2016]. -/
abbrev futureHistoryBase : SetRel (Index W T) (Index W T) := F.orientedBase ⟦Tense.future⟧

variable {F}

theorem mem_orientedBase :
    s ~[F.orientedBase C] s' ↔
      s'.world ∈ F.alternatives s ∧ s.time ~[PointAlgebra.toSetRel C] s'.time :=
  Index.mem_modal_comp_temporal

/-- Necessity along an oriented base is historical necessity of necessity at the times of the
cell. -/
theorem box_orientedBase (P : Index W T → Prop) :
    □[F.orientedBase C] P =
      □[F.historical] (□[Index.temporal (PointAlgebra.toSetRel C)] P) :=
  ModalLogic.box_comp _ _ P

theorem mem_futureHistoryBase :
    s ~[F.futureHistoryBase] s' ↔ s'.world ∈ F.alternatives s ∧ s.time < s'.time := by
  rw [mem_orientedBase, Tense.mem_toSetRel_future]

theorem time_lt_of_mem_futureHistoryBase (h : s ~[F.futureHistoryBase] s') : s.time < s'.time :=
  (mem_futureHistoryBase.1 h).2

theorem orientedBase_sup (C D : PointAlgebra) :
    F.orientedBase (C ⊔ D) = F.orientedBase C ∪ F.orientedBase D := by
  ext ⟨s, s'⟩
  simp only [mem_orientedBase, PointAlgebra.toSetRel_sup, Set.mem_union, and_or_left]

end Preorder

section PartialOrder

variable [PartialOrder T] {F : TWFrame W T} {s s' : Index W T}

theorem mem_historicalBase :
    s ~[F.historicalBase] s' ↔ s'.world ∈ F.alternatives s ∧ s.time ≤ s'.time := by
  rw [mem_orientedBase, Tense.nonpast_eq_present_sup_future, PointAlgebra.toSetRel_sup,
    Set.mem_union, Tense.mem_toSetRel_present, Tense.mem_toSetRel_future, le_iff_eq_or_lt, eq_comm]

theorem mem_actualHistoryBase :
    s ~[F.actualHistoryBase] s' ↔ s'.world ∈ F.alternatives s ∧ s'.time ≤ s.time := by
  rw [mem_orientedBase, Tense.nonfuture_eq_past_sup_present, PointAlgebra.toSetRel_sup,
    Set.mem_union, Tense.mem_toSetRel_past, Tense.mem_toSetRel_present, le_iff_lt_or_eq]

/-- An index accessible along the actual-history base is no later than the index it is accessible
from, the Upper Limit Constraint of [abusch-1997]. -/
theorem time_le_of_mem_actualHistoryBase (h : s ~[F.actualHistoryBase] s') : s'.time ≤ s.time :=
  (mem_actualHistoryBase.1 h).2

end PartialOrder

section LinearOrder

variable [LinearOrder T] {F : TWFrame W T} {s s' : Index W T}

/-- On a linear order, the time of an index accessible along an oriented base stands to the time
of the index it is accessible from in a position of the cell. -/
theorem compare_mem_of_mem_orientedBase (h : s ~[F.orientedBase C] s') :
    compare s'.time s.time ∈ C :=
  PointAlgebra.mem_toSetRel_iff.1 (mem_orientedBase.1 h).2

/-- On a linear order, the actual-history and future-history bases together relate an index to
the historical alternatives of its world at every time. -/
theorem mem_actualHistoryBase_union_futureHistoryBase :
    s ~[F.actualHistoryBase ∪ F.futureHistoryBase] s' ↔ s'.world ∈ F.alternatives s := by
  rw [← orientedBase_sup, Tense.nonfuture_eq_compl_future, compl_sup_eq_top, mem_orientedBase]
  simp

end LinearOrder

end Oriented

end Temporal.TWFrame
