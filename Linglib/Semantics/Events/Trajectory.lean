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

The source of an event is where the object is when the event starts and its goal where the object
is when the event ends, and the path runs from the one to the other. The ground that an event
covers is the range of its path, and a part of an event covers a part of what the event covers,
Krifka's mapping to objects. Along a monotone trajectory on a scale an event's path enters an
upper set exactly when its ends lie on opposite sides of it, and the stretch of the event is the
interval from its source to its goal.

## Main definitions

* `Event.source`, `Event.goal`: where the trajectory is when an event starts and when it ends.
* `Event.path`: the trajectory over the run time of an event.
* `Event.stretch`: the interval from the source of an event to its goal, along a monotone
  trajectory.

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

/-- The source of the event `e` along the trajectory `γ`: where the trajectory is when `e`
starts. -/
def source (e : E) : P := γ (τ e).fst

/-- The goal of the event `e` along the trajectory `γ`: where the trajectory is when `e` ends. -/
def goal (e : E) : P := γ (τ e).snd

/-- The path of the event `e` along the trajectory `γ`: the trajectory over the run time of
`e`. -/
def path (e : E) : Icc (τ e).fst (τ e).snd → P := fun i ↦ γ i

variable {τ γ} {e e' : E}

theorem source_le_goal [Preorder P] (hγ : Monotone γ) (e : E) : source τ γ e ≤ goal τ γ e :=
  hγ (τ e).fst_le_snd

/-- Along an injective trajectory, events with one source and one goal have one run time. -/
theorem runTime_eq_of_source_eq_of_goal_eq (hγ : Function.Injective γ)
    (hs : source τ γ e' = source τ γ e) (hg : goal τ γ e' = goal τ γ e) : τ e' = τ e :=
  NonemptyInterval.ext (Prod.ext (hγ hs) (hγ hg))

@[simp] theorem path_apply (i : Icc (τ e).fst (τ e).snd) : path τ γ e i = γ i := rfl

/-- The path of an event starts at its source. -/
@[simp] theorem path_bot : path τ γ e ⊥ = source τ γ e := rfl

/-- The path of an event ends at its goal. -/
@[simp] theorem path_top : path τ γ e ⊤ = goal τ γ e := rfl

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

/-- Along a monotone trajectory, the path of an event enters an upper set if and only if its
source is outside the set and its goal inside it. -/
theorem enters_path_iff_of_monotone [Preorder P] (hγ : Monotone γ) {R : Set P}
    (hR : IsUpperSet R) : Enters (path τ γ e) R ↔ source τ γ e ∉ R ∧ goal τ γ e ∈ R :=
  enters_iff_of_monotone (monotone_path hγ) hR

/-! ### The stretch of an event -/

section Stretch

variable [Preorder P] (τ) (γ : T →o P)

/-- The stretch of the event `e` along the monotone trajectory `γ`: the interval from its source
to its goal, the run time of `e` pushed forward along `γ`. -/
def stretch (e : E) : NonemptyInterval P := (τ e).map γ

variable {τ γ}

@[simp] theorem fst_stretch (e : E) : (stretch τ γ e).fst = source τ γ e := rfl

@[simp] theorem snd_stretch (e : E) : (stretch τ γ e).snd = goal τ γ e := rfl

/-- A part of an event covers a part of the stretch that the event covers. -/
theorem monotone_stretch [Preorder E] (hτ : Monotone τ) : Monotone (stretch τ γ) := fun _ _ h ↦
  NonemptyInterval.le_def.2 ⟨γ.mono (NonemptyInterval.le_def.1 (hτ h)).1,
    γ.mono (NonemptyInterval.le_def.1 (hτ h)).2⟩

/-- When a proper part of an event has a shorter run time and the trajectory is strictly
monotone, a proper part of an event covers a proper part of its stretch. -/
theorem strictMono_stretch [PartialOrder E] (hτ : StrictMono τ) (hγ : StrictMono γ) :
    StrictMono (stretch τ γ) := fun _ _ h ↦
  lt_of_le_not_ge (monotone_stretch hτ.monotone h.le) fun h' ↦ (hτ h).not_ge
    (NonemptyInterval.le_def.2 ⟨hγ.le_iff_le.1 (NonemptyInterval.le_def.1 h').1,
      hγ.le_iff_le.1 (NonemptyInterval.le_def.1 h').2⟩)

end Stretch

end Event
