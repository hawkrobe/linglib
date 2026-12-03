/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.InsertIdx

/-!
# Inserting into an append

`List.eraseIdx_append_of_length_le` moves an erasure past the first of two appended lists. This
file states the same for `List.insertIdx`. [UPSTREAM] candidate, beside the lemma for erasure.

## Main results

* `List.insertIdx_append_of_length_le`: inserting at a position past the first list inserts into
  the second.
-/

public section

namespace List

variable {α : Type*}

theorem insertIdx_append_of_length_le {l : List α} {i : ℕ} (h : l.length ≤ i) (l' : List α)
    (a : α) : (l ++ l').insertIdx i a = l ++ l'.insertIdx (i - l.length) a := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp at h; omega⟩
    simp [insertIdx_succ_cons, ih (by simpa using h)]

end List
