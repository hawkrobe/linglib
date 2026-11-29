module

public import Linglib.Core.Order.Crossing
public import Linglib.Semantics.Events.Basic
public import Mathlib.Order.LatticeIntervals

/-!
# The path of an event

A trajectory is a map `γ : T → P` from times, the location of a moving object at each time or its
degree on a scale. The path of an event along a trajectory is the trajectory over the run time of
the event, a map from the times of the run time, which are a bounded linear order, so the notions
of `Core/Order/Crossing.lean` apply to it: an event's path enters a region when the object is
outside the region when the event starts, inside when it ends, and stays inside once in.

The path starts where the object is when the event starts and ends where it is when the event
ends. The ground that an event covers is the range of its path, and a part of an event covers a
part of what the event covers, Krifka's mapping to objects. Along a monotone trajectory on a scale
an event's path enters an upper set exactly when its ends lie on opposite sides of it.

## Main definitions

* `Event.path`: the trajectory over the run time of an event.

## Main results

* `Event.range_path_subset`: a part of an event covers a part of what the event covers.
* `Event.enters_path_iff_of_monotone`: along a monotone trajectory, the path of an event enters
  an upper set if and only if its ends lie on opposite sides of it.

## Implementation notes

The trajectory is an argument, as the temporal trace is, and where it depends on a participant or
on a scale it is the trajectory of that participant on that scale. A path here is fixed by the run
time, so two events with one run time have one path along a trajectory. This is Kracht's semantics
of locatives, on which the mover of an event has a location at each time and a mode is a
condition on the times of the event at which that location is in a region. Zwarts's trace and
Krifka's movement relation instead assign a path to each event directly, with no trajectory of
times.

## References

* [kracht-2002]
* [krifka-1998]
* [zwarts-2005]
-/

@[expose] public section

namespace Event

open Set Order

variable {E T P : Type*} [LinearOrder T] (τ : E → NonemptyInterval T) (γ : T → P)

/-- The path of the event `e` along the trajectory `γ`: the trajectory over the run time of
`e`. -/
def path (e : E) : Icc (τ e).fst (τ e).snd → P := fun i ↦ γ i

variable {τ γ} {e e' : E}

@[simp] theorem path_apply (i : Icc (τ e).fst (τ e).snd) : path τ γ e i = γ i := rfl

/-- The path of an event starts where the trajectory is when the event starts. -/
@[simp] theorem path_bot : path τ γ e ⊥ = γ (τ e).fst := rfl

/-- The path of an event ends where the trajectory is when the event ends. -/
@[simp] theorem path_top : path τ γ e ⊤ = γ (τ e).snd := rfl

theorem range_path : range (path τ γ e) = γ '' Icc (τ e).fst (τ e).snd :=
  (image_eq_range γ _).symm

/-- A part of an event covers a part of the ground that the event covers. -/
theorem range_path_subset [Preorder E] (hτ : Monotone τ) (h : e' ≤ e) :
    range (path τ γ e') ⊆ range (path τ γ e) := by
  rw [range_path, range_path]
  exact image_mono (Icc_subset_Icc (NonemptyInterval.le_def.1 (hτ h)).1
    (NonemptyInterval.le_def.1 (hτ h)).2)

theorem monotone_path [Preorder P] (hγ : Monotone γ) : Monotone (path τ γ e) :=
  fun _ _ h ↦ hγ h

/-- Along a monotone trajectory, the path of an event enters an upper set if and only if the
trajectory is outside the set when the event starts and inside it when the event ends. -/
theorem enters_path_iff_of_monotone [Preorder P] (hγ : Monotone γ) {R : Set P}
    (hR : IsUpperSet R) : Enters (path τ γ e) R ↔ γ (τ e).fst ∉ R ∧ γ (τ e).snd ∈ R :=
  enters_iff_of_monotone (monotone_path hγ) hR

end Event
