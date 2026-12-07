module

public import Linglib.Semantics.Events.Basic
public import Linglib.Semantics.Mereology.Overlap
public import Mathlib.Order.Hom.Lattice

/-!
# Temporal precedence on a part structure of events

This file defines temporal precedence on a part structure of events as an interval order in
which a sum of events precedes an event exactly when both summands do, and follows one exactly
when both do. Parts of an event that precedes another then precede it too, so no event precedes
one it overlaps. Krifka derives these facts from the temporal trace of an event structure, a map
from events to their run times that preserves sums.

The temporal precedences are exactly the relations so derived: precedence by the run times of a
trace that preserves sums is a temporal precedence, and every temporal precedence is precedence
by the run times of such a trace into some line of time. The times of that line are the starts
and ends of the events, ordered by which events precede and follow them.

## Main definitions

* `IsTemporalPrecedence`: an interval order on events in which a sum precedes or follows an event
  exactly when its summands do.
* `IsTemporalPrecedence.trace`: the sum-preserving trace of a temporal precedence, from each
  event to the interval between its start and its end.

## Main statements

* `IsTemporalPrecedence.not_of_overlap`: overlapping events do not precede each other.
* `isTemporalPrecedence_iff_exists_supHom`: the temporal precedences are the precedences by
  run times of the sum-preserving traces.

## Implementation notes

The relation is stated without run times, so it applies to event structures given by their
precedence alone, as in the reconstructions of times from events. Krifka's precedence holds
between temporally contiguous events only, and the precedence here holds of a sum of events
whenever it holds of its summands, contiguous or not.

## References

* [krifka-1998]
* [fishburn-1970]
-/

@[expose] public section

universe u

open Mereology IsIntervalOrder

/-- A temporal precedence on a part structure of events: an interval order in which a sum
precedes an event exactly when its summands do, and follows one exactly when its summands do. -/
class IsTemporalPrecedence (E : Type*) [SemilatticeSup E] (r : E → E → Prop) : Prop
    extends IsIntervalOrder E r where
  /-- A sum precedes an event exactly when its summands do. -/
  sup_left_iff {a b c : E} : r (a ⊔ b) c ↔ r a c ∧ r b c
  /-- A sum follows an event exactly when its summands do. -/
  sup_right_iff {a b c : E} : r c (a ⊔ b) ↔ r c a ∧ r c b

namespace IsTemporalPrecedence

variable {E : Type*} [SemilatticeSup E] {r : E → E → Prop} [IsTemporalPrecedence E r] {a b c : E}

/-- A part of an event that precedes `c` precedes `c`. -/
theorem mono_left (hab : a ≤ b) (hb : r b c) : r a c := by
  rw [← sup_eq_right.2 hab] at hb
  exact (sup_left_iff.1 hb).1

/-- An event that precedes `b` precedes each part of `b`. -/
theorem mono_right (hab : a ≤ b) (hb : r c b) : r c a := by
  rw [← sup_eq_right.2 hab] at hb
  exact (sup_right_iff.1 hb).1

/-- Overlapping events do not precede each other ([krifka-1998] (35)). -/
theorem not_of_overlap (h : Overlap a b) : ¬ r a b := fun hr ↦
  let ⟨c, hca, hcb⟩ := h
  irrefl_of r c (mono_right hcb (mono_left hca hr))

variable (r) in
/-- The trace of a temporal precedence sends each event to the interval between its start and its
end, in the line of the starts and ends of events, and preserves sums. -/
noncomputable def trace :
    SupHom E (NonemptyInterval (Antisymmetrization (Endpoint r) (· ≤ ·))) where
  toFun := toInterval r
  map_sup' a b := by
    refine NonemptyInterval.toProd_injective (Prod.ext ?_ ?_)
    · refine (le_antisymm (le_inf ?_ ?_) (inf_le_iff.2 ?_)).trans
        (NonemptyInterval.fst_sup _ _).symm
      · exact fst_toInterval_le_iff.2 fun x hx ↦ (sup_right_iff.1 hx).1
      · exact fst_toInterval_le_iff.2 fun x hx ↦ (sup_right_iff.1 hx).2
      · exact (le_total (toInterval r a).fst (toInterval r b).fst).imp
          (fun h ↦ fst_toInterval_le_iff.2 fun x hx ↦
            sup_right_iff.2 ⟨hx, fst_toInterval_le_iff.1 h x hx⟩)
          (fun h ↦ fst_toInterval_le_iff.2 fun x hx ↦
            sup_right_iff.2 ⟨fst_toInterval_le_iff.1 h x hx, hx⟩)
    · refine (le_antisymm (le_sup_iff.2 ?_) (sup_le ?_ ?_)).trans
        (NonemptyInterval.snd_sup _ _).symm
      · exact (le_total (toInterval r a).snd (toInterval r b).snd).symm.imp
          (fun h ↦ snd_toInterval_le_iff.2 fun y hy ↦
            sup_left_iff.2 ⟨hy, snd_toInterval_le_iff.1 h y hy⟩)
          (fun h ↦ snd_toInterval_le_iff.2 fun y hy ↦
            sup_left_iff.2 ⟨snd_toInterval_le_iff.1 h y hy, hy⟩)
      · exact snd_toInterval_le_iff.2 fun y hy ↦ (sup_left_iff.1 hy).1
      · exact snd_toInterval_le_iff.2 fun y hy ↦ (sup_left_iff.1 hy).2

@[simp]
theorem trace_apply (a : E) : trace r a = toInterval r a := rfl

/-- A temporal precedence is precedence by the run times of its trace. -/
@[simp]
theorem precedes_trace : Event.Precedes (trace r) = r :=
  funext₂ fun _ _ ↦ propext precedes_toInterval_iff

end IsTemporalPrecedence

/-- Under a trace that preserves sums, precedence by run times is a temporal precedence on the
part structure of events. -/
theorem Event.isTemporalPrecedence_precedes {E T : Type*} [LinearOrder T] [SemilatticeSup E]
    (τ : SupHom E (NonemptyInterval T)) : IsTemporalPrecedence E (Event.Precedes τ) where
  sup_left_iff := by
    simp only [Event.precedes_iff, map_sup]
    exact max_lt_iff
  sup_right_iff := by
    simp only [Event.precedes_iff, map_sup]
    exact lt_min_iff

/-- The temporal precedences on a part structure of events are the precedences by run times of
the traces that preserve sums. -/
theorem isTemporalPrecedence_iff_exists_supHom {E : Type u} [SemilatticeSup E]
    {r : E → E → Prop} :
    IsTemporalPrecedence E r ↔ ∃ (T : Type u) (_ : LinearOrder T)
      (τ : SupHom E (NonemptyInterval T)), r = Event.Precedes τ :=
  ⟨fun _ ↦ ⟨_, inferInstance, IsTemporalPrecedence.trace r,
      (IsTemporalPrecedence.precedes_trace (r := r)).symm⟩,
    fun ⟨_, _, τ, h⟩ ↦ h ▸ Event.isTemporalPrecedence_precedes τ⟩
