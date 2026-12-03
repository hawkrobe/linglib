/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Harmony.Basic
public import Linglib.Phonology.Segmental.Basic
public import Linglib.Phonology.SearchCopy

/-!
# Harmony systems

A harmony system is a harmony pattern together with the targets of the process and a write of the
harmonic value into them. The pattern states which words are harmonic; the targets are the
segments the process fills in, which a fully specified segment need not be even where it must
agree with its neighbours.

A system is read as a search-and-copy rule: the pattern's tier gives the visible segments, the
targets on it search, its triggers are the sources, and its direction is the direction of search.
A blocker, on the tier and no trigger, halts the search, and the target takes the default.
Without a default, and with targets that are undergoers, a harmonic word is a fixed point of the
run, and where moreover the targets on the tier are all the undergoers and every trigger has a
value, the fixed points are exactly the harmonic words. A system is saturated when every visible
segment is a target that participates and has a value. On a saturated system the run's output is
harmonic, and without a default the run writes the value of the first visible segment into every
visible segment.

## Main definitions

* `Phonology.Harmony.System`: a pattern, the targets and a write.
* `Phonology.Harmony.System.searchCopy`: the search-and-copy rule of a system.
* `Phonology.Harmony.System.ofFeature`: the system over segments whose value is a feature's.
* `Phonology.Harmony.System.mk'`: the system of a feature, its targets, its transparent segments
  and its blockers.
* `Phonology.Harmony.System.Saturated`: every visible segment is a participating target with a
  value.

## Main results

* `Phonology.Harmony.System.apply_eq_self_of_harmonic`: a harmonic word is a fixed point.
* `Phonology.Harmony.System.harmonic_iff_apply_eq_self`: where the targets on the tier are the
  undergoers and every trigger has a value, the harmonic words are the fixed points.
* `Phonology.Harmony.System.apply_eq_map`: on a saturated system the run writes the value of
  the first visible segment into every visible segment.
* `Phonology.Harmony.System.harmonic_apply`: on a saturated system the run's output is
  harmonic.

## Implementation notes

A system commits to no mechanism: autosegmental spreading, Agreement by Correspondence and
alignment are not derived here. A transparent target does not undergo. A pattern read from the
right edge is run from it. A single tier is not always enough: Uyghur backness harmony is not
tier-based strictly local.

## References

* [rose-walker-2011]
* [nevins-2010]
* [ritter-vanderhulst-2024-themes]
* [burness-mcmullin-nevins-2024]
* [belth-2026]
* [goldsmith-1976]
* [rose-walker-2004]
* [mayer-major-2018]
-/

@[expose] public section

namespace Phonology.Harmony

/-! ### Systems -/

/-- A harmony system consists of a pattern, the targets, a write of the harmonic value into
a target, which with the pattern's valuation forms a lens on the targets, and a last-resort
default. -/
structure System (α : Type*) where
  /-- The descriptive pattern. -/
  pattern : Pattern α Bool
  /-- The segments that undergo. -/
  IsTarget : α → Prop
  [decTarget : DecidablePred IsTarget]
  /-- The segment with the harmonic value written into it. -/
  write : Bool → α → α
  /-- Reading back a value written into a target gives that value. -/
  value_write : ∀ v s, IsTarget s → pattern.value (write v s) = some v
  /-- Writing the value a target already carries leaves it unchanged. -/
  write_value : ∀ v s, IsTarget s → pattern.value s = some v → write v s = s
  /-- The value a target takes when no source reaches it. -/
  default : Option Bool := none

attribute [instance] System.decTarget

namespace System

variable {α : Type*} (sys : System α)

/-- The search-and-copy rule of a system takes the pattern's tier as the visible segments, the
targets on it as the needy segments, its triggers as the sources, and its direction as the
direction of search. -/
def searchCopy : SearchCopy α where
  tier := sys.pattern.OnTier
  IsTarget s := sys.IsTarget s ∧ sys.pattern.OnTier s
  IsSource s _ := sys.pattern.IsTrigger s
  value := sys.pattern.value
  write := sys.write
  value_write v s h := sys.value_write v s h.1
  write_value v s h := sys.write_value v s h.1
  default := sys.default
  direction := sys.pattern.direction

@[simp] theorem searchCopy_tier : sys.searchCopy.tier = sys.pattern.OnTier := rfl

@[simp] theorem searchCopy_direction :
    sys.searchCopy.direction = sys.pattern.direction := rfl

theorem found_some_of_isTrigger {a : α} (h : sys.pattern.IsTrigger a) (t : α) :
    sys.searchCopy.found t (some a) = sys.pattern.value a :=
  sys.searchCopy.found_some_of_isSource h

theorem found_some_of_not_isTrigger {a : α} (h : ¬ sys.pattern.IsTrigger a) (t : α) :
    sys.searchCopy.found t (some a) = none :=
  sys.searchCopy.found_some_of_not_isSource h

theorem emit_eq_write_of_found_eq_some {s : α} (h : sys.IsTarget s) (hs : sys.pattern.OnTier s)
    {w : Option α} {v : Bool} (hf : sys.searchCopy.found s w = some v) :
    sys.searchCopy.emit w s = sys.write v s := by
  rw [sys.searchCopy.emit_of_isTarget ⟨h, hs⟩, SearchCopy.copied, hf]; rfl

theorem emit_of_not_onTier {s : α} (h : ¬ sys.pattern.OnTier s) (w : Option α) :
    sys.searchCopy.emit w s = s :=
  sys.searchCopy.emit_of_not_isTarget (fun ht ↦ h ht.2) w

/-- The system over `Phonology.Segment` whose harmonic value is the value of `feature`, with a
given tier, triggers, undergoers and targets. -/
def ofFeature (feature : Feature) (OnTier IsTrigger IsUndergoer IsTarget : Segment → Prop)
    [DecidablePred OnTier] [DecidablePred IsTrigger] [DecidablePred IsUndergoer]
    [DecidablePred IsTarget] (direction : Edge := .left) (default : Option Bool := none) :
    System Segment where
  pattern :=
    { value := fun s ↦ s feature
      OnTier := OnTier
      IsTrigger := IsTrigger
      IsUndergoer := IsUndergoer
      direction := direction }
  IsTarget := IsTarget
  write v s := s.setFeature feature v
  value_write _ s _ := Segment.setFeature_apply_self s feature _
  write_value _ _ _ h := Segment.setFeature_eq_self_iff.2 h
  default := default

/-- The system of a feature given by its targets, its transparent segments and its blockers. The
blockers and the segments that are not transparent are on the tier, and every segment but a
blocker is a trigger and an undergoer. -/
def mk' (feature : Feature) (IsTarget IsTransparent : Segment → Prop) [DecidablePred IsTarget]
    [DecidablePred IsTransparent] (direction : Edge := .left)
    (IsBlocker : Segment → Prop := fun _ ↦ False) [DecidablePred IsBlocker]
    (default : Option Bool := none) : System Segment :=
  ofFeature feature (fun s ↦ IsBlocker s ∨ ¬ IsTransparent s) (¬ IsBlocker ·) (¬ IsBlocker ·)
    IsTarget direction default

/-! ### Fixed points and image -/

private theorem isChain_toList_append_cons {R : α → α → Prop} (a? : Option α) (x : α)
    (l : List α) :
    (a?.toList ++ x :: l).IsChain R ↔ (∀ a ∈ a?, R a x) ∧ (x :: l).IsChain R := by
  cases a? with
  | none => simp
  | some a => simp [List.isChain_cons_cons]

/-- Without a default and with targets that are undergoers, a segment compatible with the one
before it is output unchanged. -/
theorem emit_some_eq_self_of_compatible (hd : sys.default = none)
    (hu : ∀ s, sys.IsTarget s → sys.pattern.OnTier s → sys.pattern.IsUndergoer s) {a x : α}
    (h : sys.pattern.Compatible a x) : sys.searchCopy.emit (some a) x = x := by
  by_cases ht : sys.IsTarget x ∧ sys.pattern.OnTier x
  · by_cases hs : sys.pattern.IsTrigger a
    · have hval := h hs (hu x ht.1 ht.2)
      rcases hv : sys.pattern.value a with _ | v
      · exact sys.searchCopy.emit_of_found_eq_none hd (by rw [sys.found_some_of_isTrigger hs, hv])
      · exact sys.searchCopy.emit_eq_self
          (by rw [sys.found_some_of_isTrigger hs, hv]) (hval ▸ hv)
    · exact sys.searchCopy.emit_of_found_eq_none hd (sys.found_some_of_not_isTrigger hs x)
  · exact sys.searchCopy.emit_of_not_isTarget ht _

/-- A harmonic word is a fixed point of the run, provided there is no default and the targets
are undergoers. -/
theorem apply_eq_self_of_harmonic (hd : sys.default = none)
    (hu : ∀ s, sys.IsTarget s → sys.pattern.OnTier s → sys.pattern.IsUndergoer s) {w : List α}
    (h : sys.pattern.Harmonic w) : sys.searchCopy.apply w = w := by
  rw [sys.pattern.harmonic_iff_isChain_orient] at h
  rw [sys.searchCopy.apply_eq_self_iff_isChain (fun _ h ↦ h.2) hd]
  exact h.imp fun _ _ ↦ sys.emit_some_eq_self_of_compatible hd hu

/-- A system is saturated when every visible segment is a target that participates and has a
value; on such a system the run decides the surface language. -/
def Saturated : Prop :=
  ∀ s, sys.pattern.OnTier s →
    sys.IsTarget s ∧ sys.pattern.Participates s ∧ (sys.pattern.value s).isSome

/-- Where the undergoers on the tier are targets and every trigger has a value, a visible
segment output unchanged after a segment is compatible with it. -/
theorem compatible_of_emit_some_eq_self
    (ht : ∀ s, sys.pattern.OnTier s → sys.pattern.IsUndergoer s → sys.IsTarget s)
    (hv : ∀ s, sys.pattern.IsTrigger s → (sys.pattern.value s).isSome) {a x : α}
    (hx : sys.pattern.OnTier x) (h : sys.searchCopy.emit (some a) x = x) :
    sys.pattern.Compatible a x := fun hta hux ↦ by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hv a hta)
  rw [sys.emit_eq_write_of_found_eq_some (ht x hx hux) hx
    (by rw [sys.found_some_of_isTrigger hta, hv])] at h
  have hvx : sys.pattern.value x = some v := by
    have := sys.value_write v x (ht x hx hux); rwa [h] at this
  exact hv.trans hvx.symm

/-- Without a default, where the targets on the tier are the undergoers and every trigger has a
value, the harmonic words are exactly the fixed points of the run. -/
theorem harmonic_iff_apply_eq_self (hd : sys.default = none)
    (ht : ∀ s, sys.pattern.OnTier s → (sys.IsTarget s ↔ sys.pattern.IsUndergoer s))
    (hv : ∀ s, sys.pattern.IsTrigger s → (sys.pattern.value s).isSome) (w : List α) :
    sys.pattern.Harmonic w ↔ sys.searchCopy.apply w = w := by
  rw [sys.pattern.harmonic_iff_isChain_orient,
    sys.searchCopy.apply_eq_self_iff_isChain (fun _ h ↦ h.2) hd]
  exact List.IsChain.iff_of_mem_imp fun a b _ hb ↦
    ⟨sys.emit_some_eq_self_of_compatible hd fun s h hs ↦ (ht s hs).1 h,
      sys.compatible_of_emit_some_eq_self (fun s hs ↦ (ht s hs).2) hv
        (of_decide_eq_true (List.mem_filter.1 hb).2)⟩

private theorem runFrom_some_eq_map (hs : sys.Saturated) (hw : sys.searchCopy.PreservesTier)
    (v : Bool) : ∀ (w : List α) (a : α), sys.pattern.OnTier a → sys.pattern.value a = some v →
      sys.searchCopy.toMealy.runFrom (some a) w =
        w.map fun s ↦ if sys.pattern.OnTier s then sys.write v s else s
  | [], _, _, _ => rfl
  | x :: xs, a, ha, hv => by
    rw [List.map_cons]
    by_cases hx : sys.pattern.OnTier x
    · have he : sys.searchCopy.emit (some a) x = sys.write v x :=
        sys.emit_eq_write_of_found_eq_some (hs x hx).1 hx
          (by rw [sys.found_some_of_isTrigger (hs a ha).2.1.1, hv])
      rw [sys.searchCopy.toMealy_runFrom_cons_of_tier hx, ite_eq_left hx, he,
        runFrom_some_eq_map hs hw v xs (sys.write v x) ((hw v x ⟨(hs x hx).1, hx⟩).2 hx)
          (sys.value_write v x (hs x hx).1)]
    · rw [sys.searchCopy.toMealy_runFrom_cons_of_not_tier hx, ite_eq_right hx,
        sys.emit_of_not_onTier hx, runFrom_some_eq_map hs hw v xs a ha hv]

private theorem scan_eq_map (hs : sys.Saturated) (hw : sys.searchCopy.PreservesTier)
    (hd : sys.default = none) (w : List α) : sys.searchCopy.scan w = w.map fun s ↦
      if sys.pattern.OnTier s then
        ((sys.pattern.tier w).head?.bind sys.pattern.value).elim s (sys.write · s)
      else s := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [SearchCopy.scan_eq_runFrom, List.map_cons]
    by_cases hx : sys.pattern.OnTier x
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hs x hx).2.2
      rw [sys.searchCopy.toMealy_runFrom_cons_of_tier hx, ite_eq_left hx,
        sys.searchCopy.emit_of_found_eq_none hd (sys.searchCopy.found_none x),
        sys.pattern.tier_cons_of_onTier hx, List.head?_cons, Option.bind_some, hv,
        Option.elim_some, sys.write_value v x (hs x hx).1 hv,
        sys.runFrom_some_eq_map hs hw v xs x hx hv]
      simp only [Option.elim_some]
    · rw [sys.searchCopy.toMealy_runFrom_cons_of_not_tier hx, ite_eq_right hx,
        sys.emit_of_not_onTier hx, sys.pattern.tier_cons_of_not_onTier hx]
      exact congrArg _ ih

private theorem runFrom_harmonic (hs : sys.Saturated) (hw : sys.searchCopy.PreservesTier) :
    ∀ (w : List α) (a? : Option α), (∀ a ∈ a?, sys.pattern.OnTier a) →
      (a?.toList ++ sys.pattern.tier (sys.searchCopy.toMealy.runFrom a? w)).IsChain
        sys.pattern.Compatible
  | [], none, _ => List.isChain_nil
  | [], some _, _ => List.isChain_singleton _
  | x :: xs, a?, ha => by
    by_cases hx : sys.pattern.OnTier x
    · rw [sys.searchCopy.toMealy_runFrom_cons_of_tier hx]
      have he : sys.pattern.OnTier (sys.searchCopy.emit a? x) :=
        (sys.searchCopy.tier_emit_iff hw _ x).2 hx
      rw [sys.pattern.tier_cons_of_onTier he, isChain_toList_append_cons]
      have ih := runFrom_harmonic hs hw xs (some (sys.searchCopy.emit a? x))
        (fun _ h ↦ Option.mem_some_iff.mp h ▸ he)
      refine ⟨fun a ha' ↦ ?_, by simpa using ih⟩
      obtain ⟨_, hpa, hv⟩ := hs a (ha a ha')
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
      rw [Option.mem_def] at ha'
      subst ha'
      rw [sys.emit_eq_write_of_found_eq_some (hs x hx).1 hx
        (by rw [sys.found_some_of_isTrigger hpa.1, hv])]
      exact fun _ _ ↦ hv.trans (sys.value_write v x (hs x hx).1).symm
    · rw [sys.searchCopy.toMealy_runFrom_cons_of_not_tier hx, sys.emit_of_not_onTier hx,
        sys.pattern.tier_cons_of_not_onTier hx]
      exact runFrom_harmonic hs hw xs a? ha

/-- On a saturated system without a default whose writes stay visible, the run writes the
value of the first visible segment in the direction of spreading into every visible
segment. -/
theorem apply_eq_map (hs : sys.Saturated) (hw : sys.searchCopy.PreservesTier)
    (hd : sys.default = none) (w : List α) : sys.searchCopy.apply w = w.map fun s ↦
      if sys.pattern.OnTier s then
        ((sys.pattern.tier (sys.pattern.direction.orient w)).head?.bind
          sys.pattern.value).elim s (sys.write · s)
      else s := by
  rw [SearchCopy.apply, searchCopy_direction, sys.scan_eq_map hs hw hd, ← Edge.map_orient,
    Edge.orient_orient]

/-- On a saturated system whose writes stay visible, the run's output is harmonic. -/
theorem harmonic_apply (hs : sys.Saturated) (hw : sys.searchCopy.PreservesTier) (w : List α) :
    sys.pattern.Harmonic (sys.searchCopy.apply w) := by
  rw [sys.pattern.harmonic_iff_isChain_orient, SearchCopy.apply, searchCopy_direction,
    Edge.orient_orient]
  exact sys.runFrom_harmonic hs hw _ none (fun _ h ↦ by cases h)

end System

end Phonology.Harmony
