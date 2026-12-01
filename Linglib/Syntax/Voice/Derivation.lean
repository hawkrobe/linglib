/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Voice.Classification

/-!
# Voice derivations

This file defines the stages of a derivation that applies voices one after another to a clause's
participants. A `Stage` records where each participant sits in the current frame, the
referential dependencies established and the agreements registered so far. Applying a voice
moves each participant to the slot its own corresponds to (`Voice.image`), suppresses those
without one, lets a fresh participant into the slot the voice adds (`Voice.newSlots`) and links
a subject the voice cumulates (`Voice.fate`) to each participant cumulated with it. Agreement
registers the subjects, the participants in the frame's external slot. Baker's single-process
architecture reads a word's morphology and its grammatical functions off one such sequence.

## Main definitions

* `Voice.Stage`: participants at the slots of a frame, with links and registrations.
* `Voice.Stage.apply`: the stage a voice derives.
* `Voice.Stage.agree`: agreement registration.
* `Voice.Stage.linking`: the slot each participant occupies.

## Main results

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

/-- A derivational stage over participants `α` records the current frame, the slot each
participant occupies, the referential dependencies established and the agreements registered so
far. -/
structure Stage (α : Type*) where
  /-- The current frame. -/
  frame : ArgumentFrame
  /-- The slot each participant occupies. -/
  slots : List (α × Slot)
  /-- The referential dependencies established, a subject with each participant bound to it. -/
  links : List (α × α) := []
  /-- The participants agreement has registered, in order. -/
  registered : List α := []
  deriving DecidableEq, Repr

namespace Stage

variable {α : Type*} (s : Stage α)

/-- The subjects are the participants in the external slot, the frame's subject position; a
frame without one has none. -/
def subjects : List α :=
  (s.slots.filter fun p ↦ p.2 = .external).map (·.1)

/-- In the stage a voice derives, each participant moves to the slot its own corresponds to or
is suppressed if none, a fresh participant enters the first slot the voice adds, and a subject
the voice cumulates is linked to each participant cumulated with it. -/
def apply (v : Voice) (fresh : Option α) : Stage α where
  frame := v.derived.toArgumentFrame
  slots := (fresh.bind fun a ↦ v.newSlots.head?.map (a, ·)).toList ++
    s.slots.filterMap fun p ↦ (v.image p.2).map (p.1, ·)
  links := s.links ++ s.slots.flatMap fun p ↦
    if some p.2 = s.frame.coreSlots.head? ∧ v.fate p.2 = .cumulated then
      s.slots.filterMap fun q ↦
        if q.2 ≠ p.2 ∧ v.image q.2 = v.image p.2 then some (p.1, q.1) else none
    else []
  registered := s.registered

/-- Agreement registers the subject. -/
def agree : Stage α := { s with registered := s.registered ++ s.subjects }

@[simp] theorem frame_apply (v : Voice) (a : Option α) :
    (s.apply v a).frame = v.derived.toArgumentFrame := rfl

@[simp] theorem registered_apply (v : Voice) (a : Option α) :
    (s.apply v a).registered = s.registered := rfl

@[simp] theorem frame_agree : s.agree.frame = s.frame := rfl

@[simp] theorem slots_agree : s.agree.slots = s.slots := rfl

@[simp] theorem registered_agree : s.agree.registered = s.registered ++ s.subjects := rfl

@[simp] theorem subjects_agree : s.agree.subjects = s.subjects := rfl

theorem mem_subjects {a : α} : a ∈ s.subjects ↔ (a, .external) ∈ s.slots := by
  simp [subjects]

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
