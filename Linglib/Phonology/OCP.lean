/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.List.Destutter

/-!
# The Obligatory Contour Principle

The Obligatory Contour Principle (OCP) bans two identical adjacent autosegments on one tier.
Here it is categorical and bans strict identity, either on the tier itself, after Leben and
McCarthy, or on a projection of it. A tier `xs` satisfies it when `xs.IsChain (· ≠ ·)`.

Fusion repairs a violation by merging each run of identical elements into one. On a list it is
`xs.destutter (· ≠ ·)`, which lands in the clean tiers and fixes exactly them
(`List.isChain_destutter`, `List.destutter_eq_self_iff`), so it has no name of its own here. The
run index of a position `k` says where `k` lands under fusion: it is the number of changes
`xs[j] ≠ xs[j + 1]` before `k`. On a tier of morphs the OCP is the repeated morph constraint,
which a language obeys by blocking the derivation, by fusion (affix haplology) or by
suppletion, or else tolerates.

The gradient OCP of Frisch, Pierrehumbert and Broe, which scales with the similarity of the two
consonants, is a different object and lives in that paper's study.

## Main definitions

* `OCP.IsClean`, `OCP.IsCleanOn`: no two identical adjacent elements, on the tier or on a
  projection of it.
* `OCP.runIdx`: the index of the run containing a position.

## Main results

* `OCP.runIdx_monotone`: the run index is monotone in the position.
* `OCP.getElem?_destutter_runIdx`: fusion keeps the label of each position, at its run index.
* `OCP.runIdx_clean`: on a clean tier the run index is the position.

## References

* [leben-1973]
* [goldsmith-1976]
* [mccarthy-1986]
* [frisch-pierrehumbert-broe-2004]
* [menn-macwhinney-1984]
-/

@[expose] public section

namespace OCP

variable {α β : Type*}

/-! ### The constraint -/

/-- A tier is **OCP-clean** when no two adjacent elements are identical. This is weaker than
`List.Nodup`, since `[1, 2, 1]` is clean. It is a reducible alias of `List.IsChain (· ≠ ·)`, so
that API applies. -/
abbrev IsClean (xs : List α) : Prop :=
  List.IsChain (· ≠ ·) xs

@[simp] theorem isClean_nil : IsClean ([] : List α) := List.isChain_nil

@[simp] theorem isClean_singleton (x : α) : IsClean [x] := List.isChain_singleton x

/-- The OCP on the tier projected from `xs` by keeping the `p`-elements and reading them
through `proj`. Flat `IsClean` is the case `p = ⊤`, `proj = id`. -/
def IsCleanOn (p : α → Prop) [DecidablePred p] (proj : α → β) (xs : List α) : Prop :=
  IsClean ((xs.filter (fun a ↦ decide (p a))).map proj)

instance decidableIsCleanOn [DecidableEq β] (p : α → Prop)
    [DecidablePred p] (proj : α → β) : DecidablePred (IsCleanOn p proj) :=
  fun _ ↦ inferInstanceAs (Decidable (IsClean _))

/-! ### The run index -/

section RunIndex
variable [DecidableEq α] {xs : List α} {k : ℕ}

/-- The **run index** of position `k` in `xs` is the 0-based index of the run of identical
elements containing it, one less than the number of runs in `xs.take (k + 1)`. -/
def runIdx (xs : List α) (k : ℕ) : ℕ := ((xs.take (k + 1)).destutter (· ≠ ·)).length - 1

@[simp] theorem runIdx_nil (k : ℕ) : runIdx ([] : List α) k = 0 := rfl

@[simp] theorem runIdx_zero (xs : List α) : runIdx xs 0 = 0 := by
  cases xs <;> simp [runIdx]

@[simp] theorem runIdx_singleton (x : α) (k : ℕ) : runIdx [x] k = 0 := by simp [runIdx]

/-- The run index steps by one at each change of label. -/
theorem runIdx_cons_cons_succ (x y : α) (xs : List α) (k : ℕ) :
    runIdx (x :: y :: xs) (k + 1) = runIdx (y :: xs) k + if x = y then 0 else 1 := by
  have h := List.length_pos_of_ne_nil (List.destutter'_ne_nil (xs.take k) (· ≠ ·) (a := y))
  simp only [runIdx, List.take_succ_cons, List.destutter_cons', List.destutter'_cons]
  split_ifs <;> first | omega | simp_all
  omega

theorem runIdx_monotone (xs : List α) : Monotone (runIdx xs) := by
  intro a b hab
  have hsub : ((xs.take (a + 1)).destutter (· ≠ ·)).Sublist (xs.take (b + 1)) :=
    (List.destutter_sublist _ _).trans (List.take_sublist_take_left (by omega))
  have := List.IsChain.length_le_length_destutter_ne hsub (List.isChain_destutter _ _)
  unfold runIdx
  omega

omit [DecidableEq α] in
private theorem head?_destutter' (R : α → α → Prop) [DecidableRel R] (a : α) (l : List α) :
    (l.destutter' R a).head? = some a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => by_cases h : R a b <;> simp [h, ih]

/-- Fusion keeps the label of each position, at its run index. -/
theorem getElem?_destutter_runIdx (hk : k < xs.length) :
    (xs.destutter (· ≠ ·))[runIdx xs k]? = xs[k]? := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rcases xs with _ | ⟨y, xs⟩
    · obtain rfl : k = 0 := by simpa using hk
      simp
    rcases k with _ | k
    · rw [runIdx_zero, ← List.head?_eq_getElem?, List.destutter_cons', head?_destutter']
      rfl
    · have := ih (k := k) (by simpa using hk)
      rw [List.destutter_cons'] at this
      rw [runIdx_cons_cons_succ, List.destutter_cons_cons, List.getElem?_cons_succ]
      by_cases hxy : x = y
      · subst hxy
        simpa using this
      · simpa [hxy] using this

theorem runIdx_lt_length_destutter (xs : List α) (hk : k < xs.length) :
    runIdx xs k < (xs.destutter (· ≠ ·)).length := by
  have h := getElem?_destutter_runIdx hk
  rw [List.getElem?_eq_getElem hk] at h
  exact (List.getElem?_eq_some_iff.1 h).1

@[simp] theorem runIdx_replicate (n : ℕ) (a : α) (k : ℕ) :
    runIdx (List.replicate n a) k = 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    rcases n with _ | n
    · simp
    · simpa [List.replicate_succ, runIdx_cons_cons_succ] using ih k

theorem runIdx_clean (hc : IsClean xs) (h : k < xs.length) : runIdx xs k = k := by
  unfold runIdx
  rw [List.destutter_of_isChain _ _ (hc.take (k + 1)), List.length_take_of_le (by omega)]
  omega

end RunIndex

end OCP
