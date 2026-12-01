/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Voice.Apply

/-!
# Voice derivations

A derivation applies voices one after another to the participants of a clause. A *stage* records
the current frame and the slot each participant occupies. A voice moves each participant to the
slot its own corresponds to, suppresses those without one, and lets a fresh participant into the
first slot it adds. Applying two voices that add no participant is applying their composite.

A *run* is a list of steps from a stage, each a voice or an agreement. Two records are read off
a run. The participants agreement *registers* are the subjects of the stages at which it applied.
The participants a run *links* are those a voice moved into the slot of the subject, each with
that subject: the referential dependencies of a reflexive or reciprocal. Both records of a run
that continues another are the records of the first followed by those of the second from the
stage the first reaches. Baker's single-process architecture reads a word's morphology and its
grammatical functions off one such run.

## Main definitions

* `Voice.Stage`: participants at the slots of a frame.
* `Voice.Stage.apply`: the stage a voice derives.
* `Voice.Step`, `Voice.Stage.run`: a step of a derivation, and the stage a run reaches.
* `Voice.Stage.registered`, `Voice.Stage.links`: the participants agreement registers along a
  run, and the dependencies its voices establish.
* `Voice.Stage.linking`: the slot each participant occupies.

## Main results

* `Voice.Stage.apply_apply`: applying two voices that add no participant is applying their
  composite.
* `Voice.Stage.registered_append`, `Voice.Stage.links_append`: the records of a run that
  continues another.
* `Voice.Stage.extends_linking_apply`: the linking of the stage a voice derives extends the
  linking of the stage along the voice.

## References

* [baker-1985]
-/

@[expose] public section

open ArgumentFrame (Slot) in
private theorem List.lookup_filterMap_snd {α β γ : Type*} [DecidableEq α] (f : β → Option γ)
    (a : α) :
    ∀ l : List (α × β), (l.map (·.1)).Nodup →
      (l.filterMap fun p ↦ (f p.2).map (p.1, ·)).lookup a = (l.lookup a).bind f
  | [], _ => rfl
  | (b, s) :: l, h => by
    have ih := List.lookup_filterMap_snd f a l (List.nodup_cons.mp h).2
    by_cases hb : a = b
    · subst hb
      have hl : l.lookup a = none := List.lookup_eq_none_iff.mpr fun p hp ↦ by
        have : a ≠ p.1 := fun h' ↦
          (List.nodup_cons.mp h).1 (List.mem_map.mpr ⟨p, hp, h'.symm⟩)
        simpa using this
      cases hf : f s <;> simp [hf, ih, hl]
    · have hab : (a == b) = false := by simpa using hb
      cases hf : f s <;> simp [hf, List.lookup_cons, ih, hab]

namespace Voice

open ArgumentFrame (Slot)

/-- A derivational stage over participants `α` records the current frame and the slot each
participant occupies. -/
structure Stage (α : Type*) where
  /-- The current frame. -/
  frame : ArgumentFrame
  /-- The slot each participant occupies. -/
  slots : List (α × Slot)
  deriving DecidableEq, Repr

/-- A step of a derivation applies a voice, with the participant it lets in if any, or applies
agreement. -/
inductive Step (α : Type*) where
  | voice (v : Voice) (fresh : Option α := none)
  | agree
  deriving DecidableEq, Repr

namespace Stage

variable {α : Type*} (s : Stage α)

/-- The subjects are the participants in the external slot, the frame's subject position; a
frame without one has none. -/
def subjects : List α :=
  (s.slots.filter fun p ↦ p.2 = .external).map (·.1)

theorem mem_subjects {a : α} : a ∈ s.subjects ↔ (a, .external) ∈ s.slots := by
  simp [subjects]

/-- In the stage a voice derives, each participant moves to the slot its own corresponds to or
is suppressed if none, and a fresh participant enters the first slot the voice adds. -/
def apply (v : Voice) (fresh : Option α := none) : Stage α where
  frame := v.derived.toArgumentFrame
  slots := (fresh.bind fun a ↦ v.newSlots.head?.map (a, ·)).toList ++
    s.slots.filterMap fun p ↦ (v.image p.2).map (p.1, ·)

@[simp] theorem frame_apply (v : Voice) (a : Option α) :
    (s.apply v a).frame = v.derived.toArgumentFrame := rfl

/-- Applying two voices that add no participant is applying their composite. -/
theorem apply_apply (v w : Voice) : (s.apply v).apply w = s.apply (v.comp w) := by
  simp only [apply, Option.bind_none, Option.toList_none, List.nil_append,
    List.filterMap_filterMap, Stage.mk.injEq]
  refine ⟨rfl, List.filterMap_congr fun p _ ↦ ?_⟩
  rw [image_comp]
  cases v.image p.2 <;> rfl

/-! ### Runs -/

/-- The stage a step derives; agreement leaves the stage as it is. -/
def step : Step α → Stage α
  | .voice v a => s.apply v a
  | .agree => s

/-- The stage a run reaches. -/
def run (xs : List (Step α)) : Stage α := xs.foldl step s

@[simp] theorem run_nil : s.run [] = s := rfl

@[simp] theorem run_cons (x : Step α) (xs : List (Step α)) :
    s.run (x :: xs) = (s.step x).run xs := rfl

theorem run_append (xs ys : List (Step α)) : s.run (xs ++ ys) = (s.run xs).run ys :=
  List.foldl_append ..

/-- The dependencies a voice establishes at a stage: the subject with each participant the
voice moves into the slot the subject moves to. -/
def newLinks (v : Voice) : List (α × α) :=
  s.slots.flatMap fun p ↦
    if some p.2 = s.frame.coreSlots.head? ∧ (v.image p.2).isSome then
      s.slots.filterMap fun q ↦
        if q.2 ≠ p.2 ∧ v.image q.2 = v.image p.2 then some (p.1, q.1) else none
    else []

/-- The participants agreement registers along a run, the subjects of the stages at which it
applied, in order. -/
def registered : Stage α → List (Step α) → List α
  | _, [] => []
  | s, .agree :: xs => s.subjects ++ registered s xs
  | s, .voice v a :: xs => registered (s.apply v a) xs

/-- The dependencies the voices of a run establish, in order. -/
def links : Stage α → List (Step α) → List (α × α)
  | _, [] => []
  | s, .agree :: xs => links s xs
  | s, .voice v a :: xs => s.newLinks v ++ links (s.apply v a) xs

/-- Agreement in a run that continues another registers what it registers in the first and
then in the second from the stage the first reaches. -/
theorem registered_append (xs ys : List (Step α)) :
    s.registered (xs ++ ys) = s.registered xs ++ (s.run xs).registered ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [registered, step, ih]

/-- A run that continues another establishes the dependencies of the first and then those of
the second from the stage the first reaches. -/
theorem links_append (xs ys : List (Step α)) :
    s.links (xs ++ ys) = s.links xs ++ (s.run xs).links ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [links, step, ih]

section Linking

variable [DecidableEq α]

/-- The slot each participant occupies. -/
def linking (a : α) : Option Slot := s.slots.lookup a

/-- The linking of the stage a voice derives extends the linking of the stage along the voice,
when each participant has one slot and the fresh participant has none. -/
theorem extends_linking_apply (v : Voice) (fresh : Option α)
    (hs : (s.slots.map (·.1)).Nodup) (hf : ∀ a ∈ fresh, s.linking a = none) :
    v.Extends s.linking (s.apply v fresh).linking := fun a ↦ by
  have key : (s.apply v fresh).linking a =
      ((fresh.bind fun b ↦ v.newSlots.head?.map (b, ·)).toList.lookup a).or
        ((s.linking a).bind v.image) := by
    simp only [linking, apply, List.lookup_append, List.lookup_filterMap_snd v.image a s.slots hs]
  refine ⟨fun s₀ hs₀ ↦ ?_, fun hl t ht ↦ ?_⟩
  · have hne : (fresh.bind fun b ↦ v.newSlots.head?.map (b, ·)).toList.lookup a = none := by
      cases fresh with
      | none => rfl
      | some b =>
        have hba : (a == b) = false := by
          have : a ≠ b := fun h' ↦ by
            have := hf b rfl
            rw [← h', Option.mem_def.mp hs₀] at this
            exact absurd this (by simp)
          simpa using this
        cases v.newSlots.head? <;> simp [List.lookup_cons, hba]
    rw [key, hne, Option.mem_def.mp hs₀]; rfl
  · rw [key, hl] at ht
    cases fresh with
    | none => simp at ht
    | some b =>
      cases hh : v.newSlots.head? with
      | none => simp [hh] at ht
      | some u =>
        have : t = u := by
          by_cases hab : a = b
          · subst hab; simpa [List.lookup_cons, hh] using ht.symm
          · have hab' : (a == b) = false := by simpa using hab
            simp [List.lookup_cons, hh, hab'] at ht
        exact this ▸ List.mem_of_mem_head? hh
end Linking

end Stage

end Voice
