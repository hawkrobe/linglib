/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Morphology.Morph.Basic

/-!
# Attachment of affixes

A word built by affixation is built from the inside outward: affixes are attached to a root one
at a time, each before or after the form built so far, as in `[[[[derive] ation] al] ly]`. We
define `Morph.attachAll root ms`, the sequence of morphs obtained by attaching the morphs `ms` to
`root` in order, each on the side its kind gives.

The form has the morphs bound before the root outermost first, then the root, then the morphs
bound after it innermost first. It keeps the order of attachment on each side and loses the
order between the two sides: a prefix and a suffix attached in either order give one form. The
form is one word.

## Main definitions

* `Morphology.Morph.attach`: attachment of a morph to a form, on the side its kind gives.
* `Morphology.Morph.attachAll`: attachment of a list of morphs to a root, innermost first.

## Main results

* `Morphology.Morph.attachAll_eq`: the form of an attachment.
* `Morphology.Morph.attach_attach_comm`: attachment before and attachment after commute.
* `Morphology.Morph.attachAll_eq_attachAll_iff`: two lists of morphs attached to a root give one
  form exactly when they have the same morphs on each side, in the same order.
* `Morphology.Morph.attachAll_injOn`: the form determines the order of attachment of morphs that
  are all on one side.
* `Morphology.Morph.wordsAt_attachAll`: the form is one word.

## Implementation notes

The order of attachment is a list, and no type of bracketed structures is defined: a bracketing
in which every step attaches one affix is its root with the list of its affixes. A morph bound
on no side, an infix or a free form, is not attached.

## References

* [baker-1985]
* [booij-2012]
-/

@[expose] public section

namespace Morphology.Morph

/-- Attach a morph to a form, on the side its kind gives. -/
def attach (w : List Morph) (m : Morph) : List Morph :=
  match m.kind.side? with
  | some .before => m :: w
  | some .after => w ++ [m]
  | none => w

variable {w : List Morph} {m a b : Morph} {ms ms₁ ms₂ : List Morph}

theorem attach_of_before (h : m.kind.side? = some .before) : attach w m = m :: w := by
  simp [attach, h]

theorem attach_of_after (h : m.kind.side? = some .after) : attach w m = w ++ [m] := by
  simp [attach, h]

/-- Attachment before and attachment after commute. -/
theorem attach_attach_comm (ha : a.kind.side? = some .before) (hb : b.kind.side? = some .after) :
    attach (attach w a) b = attach (attach w b) a := by
  simp [attach, ha, hb]

/-- Attach morphs to a root in order, innermost first. -/
def attachAll (root : Morph) (ms : List Morph) : List Morph := ms.foldl attach [root]

@[simp] theorem attachAll_nil (root : Morph) : attachAll root [] = [root] := rfl

private theorem foldl_attach (w : List Morph) : ∀ ms : List Morph,
    ms.foldl attach w = (ms.filter (·.kind.side? = some .before)).reverse ++ w ++
      ms.filter (·.kind.side? = some .after)
  | [] => by simp
  | m :: ms => by
    rw [List.foldl_cons, foldl_attach (attach w m) ms]
    cases h : m.kind.side? with
    | none => simp [attach, h]
    | some s => cases s <;> simp [attach, h]

/-- The morphs bound before the root are outermost first, and those bound after it innermost
first. -/
theorem attachAll_eq (root : Morph) (ms : List Morph) :
    attachAll root ms = (ms.filter (·.kind.side? = some .before)).reverse ++
      root :: ms.filter (·.kind.side? = some .after) := by
  rw [attachAll, foldl_attach]; simp

theorem attachAll_of_forall_after (root : Morph) (h : ∀ m ∈ ms, m.kind.side? = some .after) :
    attachAll root ms = root :: ms := by
  rw [attachAll_eq, List.filter_eq_nil_iff.2 fun m hm ↦ by simp [h m hm],
    List.filter_eq_self.2 fun m hm ↦ by simp [h m hm]]
  rfl

/-- Two lists of morphs attached to a root give one form exactly when they have the same morphs
bound before the root, in the same order, and the same morphs bound after it. -/
theorem attachAll_eq_attachAll_iff (root : Morph) :
    attachAll root ms₁ = attachAll root ms₂ ↔
      ms₁.filter (·.kind.side? = some .before) = ms₂.filter (·.kind.side? = some .before) ∧
        ms₁.filter (·.kind.side? = some .after) = ms₂.filter (·.kind.side? = some .after) := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, ha⟩ ↦ by rw [attachAll_eq, attachAll_eq, hb, ha]⟩
  rw [attachAll_eq, attachAll_eq] at h
  have key : ∀ {P P' S S' : List Morph}, (∀ m ∈ P', m.kind.side? = some .before) →
      (∀ m ∈ S, m.kind.side? = some .after) → ∀ x a, P' = P ++ x :: a →
      root :: S = x :: a ++ root :: S' → False := by
    rintro P P' S S' hP' hS x a rfl h
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
    exact absurd ((hP' root (by simp)).symm.trans (hS root (by simp))) (by simp)
  have hP (ms : List Morph) : ∀ m ∈ (ms.filter (·.kind.side? = some .before)).reverse,
      m.kind.side? = some .before := by simp
  have hS (ms : List Morph) : ∀ m ∈ ms.filter (·.kind.side? = some .after),
      m.kind.side? = some .after := by simp
  obtain ⟨a, h₁, h₂⟩ | ⟨a, h₁, h₂⟩ := List.append_eq_append_iff.1 h
  · cases a with
    | nil => simpa using And.intro h₁.symm h₂
    | cons x a => exact (key (hP ms₂) (hS ms₁) x a h₁ h₂).elim
  · cases a with
    | nil => simpa using And.intro h₁ h₂.symm
    | cons x a => exact (key (hP ms₁) (hS ms₂) x a h₁ h₂).elim

/-- The form determines the order of attachment of morphs that are all bound on one side of
the root. -/
theorem attachAll_injOn (root : Morph) (s : Side) :
    Set.InjOn (attachAll root) {ms | ∀ m ∈ ms, m.kind.side? = some s} := by
  intro ms₁ h₁ ms₂ h₂ h
  have key : ∀ ms : List Morph, (∀ m ∈ ms, m.kind.side? = some s) →
      ms.filter (·.kind.side? = some s) = ms := fun ms hms ↦
    List.filter_eq_self.2 fun m hm ↦ by simpa using hms m hm
  obtain ⟨hb, ha⟩ := (attachAll_eq_attachAll_iff root).1 h
  cases s
  · rwa [key ms₁ h₁, key ms₂ h₂] at hb
  · rwa [key ms₁ h₁, key ms₂ h₂] at ha

/-- A root with the morphs attached to it, none more loosely than `l`, is one word at `l`. -/
theorem wordsAt_attachAll {l : Attachment} (root : Morph)
    (h : ∀ m ∈ ms, ∀ a ∈ m.kind.attachment?, a ≤ l) :
    wordsAt l (attachAll root ms) = [attachAll root ms] := by
  rw [attachAll_eq]
  refine wordsAt_append_cons root (fun p hp ↦ ?_) fun q hq ↦ ?_
  · obtain ⟨hp, hs⟩ := List.mem_filter.1 (List.mem_reverse.1 hp)
    obtain ⟨a, ha⟩ := Kind.side?_eq_some_iff.1 (of_decide_eq_true hs)
    exact ⟨a, h p hp a (by simp [ha]), ha⟩
  · obtain ⟨hq, hs⟩ := List.mem_filter.1 hq
    obtain ⟨a, ha⟩ := Kind.side?_eq_some_iff.1 (of_decide_eq_true hs)
    exact ⟨.after, by decide, a, h q hq a (by simp [ha]), ha⟩

end Morphology.Morph
