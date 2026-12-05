/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.List.DropRight
public import Mathlib.Data.Set.Finite.List

/-!
# Finitely many prefixes and suffixes of bounded length

Over a finite alphabet, the prefixes of length at most `k` of all words form a finite set, and so
do the suffixes. [UPSTREAM] candidates for `Mathlib/Data/Set/Finite/List.lean`.
-/

public section

namespace List

variable {α : Type*} [Finite α]

theorem finite_range_take (k : ℕ) : (Set.range (take k : List α → List α)).Finite :=
  (finite_length_le α k).subset (Set.range_subset_iff.2 fun w ↦ by simp)

theorem finite_range_rtake (k : ℕ) : (Set.range fun w : List α ↦ w.rtake k).Finite :=
  (finite_length_le α k).subset (Set.range_subset_iff.2 fun w ↦ by simp)

end List
