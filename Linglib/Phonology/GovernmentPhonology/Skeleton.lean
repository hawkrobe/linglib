/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Autosegmental.Skeleton
public import Mathlib.Data.List.Basic

/-!
# Strict CV skeletons

In Strict CV the skeleton is a sequence of CV units, a consonantal slot followed by a vocalic
one ([lowenstamm-1996]). Strict skeletons are
[closed under concatenation](##Autosegmental.Skeleton.IsStrict.append), so a word built from
strict morphs is strict. Unit `j` has its onset at slot `2j`, which
[is consonantal](##Autosegmental.Skeleton.IsStrict.getElem_two_mul), and its nucleus at slot
`2j + 1`, which [is vocalic](##Autosegmental.Skeleton.IsStrict.getElem_two_mul_add_one).

## References

* [lowenstamm-1996]
-/

@[expose] public section

namespace Autosegmental

namespace Skeleton

variable {s t : Skeleton}

/-- A skeleton is strict when it is a sequence of CV units ([lowenstamm-1996]). -/
def IsStrict (t : Skeleton) : Prop := ∃ n, t = (List.replicate n [Slot.C, .V]).flatten

private theorem length_units (n : ℕ) : (List.replicate n [Slot.C, .V]).flatten.length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; simp; omega

theorem isStrict_iff : IsStrict t ↔ t = (List.replicate (t.length / 2) [Slot.C, .V]).flatten := by
  refine ⟨fun ⟨n, h⟩ ↦ ?_, fun h ↦ ⟨_, h⟩⟩
  have : t.length / 2 = n := by rw [h, length_units]; omega
  rw [this, ← h]

instance : DecidablePred IsStrict := fun _ ↦ decidable_of_iff' _ isStrict_iff

@[simp] theorem isStrict_nil : IsStrict [] := ⟨0, rfl⟩

/-- A CV unit is a strict skeleton. -/
theorem isStrict_unit : IsStrict [.C, .V] := ⟨1, rfl⟩

/-- Strict skeletons are closed under concatenation. -/
theorem IsStrict.append : IsStrict s → IsStrict t → IsStrict (s ++ t) := by
  rintro ⟨m, rfl⟩ ⟨n, rfl⟩
  exact ⟨m + n, by rw [List.replicate_add, List.flatten_append]⟩

theorem IsStrict.two_mul_length_div_two (h : IsStrict t) : 2 * (t.length / 2) = t.length := by
  obtain ⟨n, rfl⟩ := h
  rw [length_units]
  omega

theorem IsStrict.getElem_two_mul (h : IsStrict t) (j : ℕ) (hj : 2 * j < t.length) :
    t[2 * j] = .C := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
        Nat.mul_add, Nat.mul_one, List.getElem_cons_succ]
      exact ih j _

theorem IsStrict.getElem_two_mul_add_one (h : IsStrict t) (j : ℕ) (hj : 2 * j + 1 < t.length) :
    t[2 * j + 1] = .V := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
        Nat.mul_add, Nat.mul_one, List.getElem_cons_succ]
      exact ih j _

end Skeleton

end Autosegmental
