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

The merging append of two words concatenates them and merges identical elements at the seam
only, as Jardine and Heinz's concatenation does on a melody tier. It is defined on all words, so
a violation inside either word survives it; the fusion of a concatenation is the merging append
of the fusions.

The gradient OCP of Frisch, Pierrehumbert and Broe, which scales with the similarity of the two
consonants, is a different object and lives in that paper's study.

## Main definitions

* `OCP.IsClean`, `OCP.IsCleanOn`: no two identical adjacent elements, on the tier or on a
  projection of it.
* `OCP.mergeAppend`: concatenation that merges identical elements at the seam.
* `OCP.runIdx`: the index of the run containing a position.

## Main results

* `OCP.destutter_append`: the fusion of a concatenation is the merging append of the fusions.
* `OCP.runIdx_monotone`: the run index is monotone in the position.
* `OCP.getElem?_destutter_runIdx`: fusion keeps the label of each position, at its run index.
* `OCP.runIdx_clean`: on a clean tier the run index is the position.
* `OCP.runIdx_append_left`, `OCP.runIdx_append_right`: the run indices of a concatenation.

## References

* [leben-1973]
* [goldsmith-1976]
* [mccarthy-1986]
* [frisch-pierrehumbert-broe-2004]
* [jardine-heinz-2015]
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

/-! ### Heads under fusion -/

section Head
variable (R : α → α → Prop) [DecidableRel R]

private theorem head?_destutter' (a : α) (l : List α) : (l.destutter' R a).head? = some a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => by_cases h : R a b <;> simp [h, ih]

private theorem destutter'_eq_cons (a : α) (l : List α) : ∃ t, l.destutter' R a = a :: t :=
  ⟨_, (List.cons_head?_tail (head?_destutter' R a l)).symm⟩

private theorem head?_destutter (l : List α) : (l.destutter R).head? = l.head? := by
  cases l <;> simp [List.destutter_cons', head?_destutter']

end Head

section Merge
variable [DecidableEq α]

/-! ### Merging at a seam

Appending with the seam merged drops the head of the second word when it repeats the last
element of the first; this is Jardine and Heinz's concatenation on a single tier. On clean words
it is the fusion of the concatenation, and the fusion of any concatenation is the merging append
of the fusions. -/

/-- Append `ys` to `xs`, dropping the head of `ys` when it repeats the last element of `xs`. -/
def mergeAppend (xs ys : List α) : List α :=
  if xs.getLast? = ys.head? then xs ++ ys.tail else xs ++ ys

/-- The position at which `ys` starts in `mergeAppend xs ys`. -/
def mergeOffset (xs ys : List α) : ℕ :=
  if xs.getLast? = ys.head? then xs.length - 1 else xs.length

/-- The position in `mergeAppend xs ys` of position `p` of `xs ++ ys`. -/
def mergeIdx (xs ys : List α) (p : ℕ) : ℕ :=
  if p < xs.length then p else mergeOffset xs ys + (p - xs.length)

variable {xs ys zs : List α}

@[simp] theorem nil_mergeAppend (ys : List α) : mergeAppend [] ys = ys := by
  cases ys <;> simp [mergeAppend]

@[simp] theorem mergeAppend_nil (xs : List α) : mergeAppend xs [] = xs := by
  unfold mergeAppend
  split_ifs with h <;> simp_all

theorem prefix_mergeAppend (xs ys : List α) : xs <+: mergeAppend xs ys := by
  unfold mergeAppend
  split_ifs <;> exact List.prefix_append _ _

@[simp] theorem mergeOffset_nil_left (ys : List α) : mergeOffset [] ys = 0 := by
  unfold mergeOffset
  split_ifs <;> rfl

theorem length_mergeAppend (xs ys : List α) :
    (mergeAppend xs ys).length = mergeOffset xs ys + ys.length := by
  unfold mergeAppend mergeOffset
  split_ifs with h
  · rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;> simp_all
    omega
  · simp

theorem getLast?_mergeAppend (hys : ys ≠ []) : (mergeAppend xs ys).getLast? = ys.getLast? := by
  obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hys
  unfold mergeAppend
  split_ifs with h
  · rcases t with _ | ⟨z, t⟩
    · simpa using h
    · exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z t)
  · exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y t)

theorem head?_mergeAppend (hxs : xs ≠ []) : (mergeAppend xs ys).head? = xs.head? := by
  unfold mergeAppend
  split_ifs <;> exact List.head?_append_of_ne_nil _ hxs

theorem mergeAppend_assoc (xs ys zs : List α) :
    mergeAppend (mergeAppend xs ys) zs = mergeAppend xs (mergeAppend ys zs) := by
  rcases eq_or_ne ys [] with rfl | hys
  · simp
  have hl := getLast?_mergeAppend (xs := xs) hys
  have hh := head?_mergeAppend (ys := zs) hys
  conv_lhs => rw [mergeAppend, hl]
  conv_rhs => rw [mergeAppend, hh]
  obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hys
  unfold mergeAppend
  split_ifs <;> simp

theorem mergeOffset_congr_right (h : ys.head? = zs.head?) :
    mergeOffset xs ys = mergeOffset xs zs := by
  simp [mergeOffset, h]

theorem mergeOffset_mergeAppend_right (hys : ys ≠ []) :
    mergeOffset xs (mergeAppend ys zs) = mergeOffset xs ys :=
  mergeOffset_congr_right (head?_mergeAppend hys)

theorem mergeOffset_mergeAppend_left (xs ys zs : List α) :
    mergeOffset (mergeAppend xs ys) zs =
      mergeOffset xs (mergeAppend ys zs) + mergeOffset ys zs := by
  rcases eq_or_ne ys [] with rfl | hys
  · simp
  have hpos := List.length_pos_iff.mpr hys
  rw [mergeOffset_mergeAppend_right hys]
  conv_lhs => rw [mergeOffset, getLast?_mergeAppend hys, length_mergeAppend]
  conv_rhs => arg 2; rw [mergeOffset]
  split_ifs <;> omega

theorem mergeIdx_of_lt {p : ℕ} (h : p < xs.length) : mergeIdx xs ys p = p := by
  simp [mergeIdx, h]

@[simp] theorem mergeIdx_length_add (a : ℕ) :
    mergeIdx xs ys (xs.length + a) = mergeOffset xs ys + a := by
  simp [mergeIdx]

theorem mergeIdx_monotone : Monotone (mergeIdx xs ys) := by
  intro p q hpq
  have : xs.length - 1 ≤ mergeOffset xs ys := by unfold mergeOffset; split_ifs <;> omega
  unfold mergeIdx
  split_ifs <;> omega

theorem mergeIdx_lt {p : ℕ} (h : p < xs.length + ys.length) :
    mergeIdx xs ys p < (mergeAppend xs ys).length := by
  rw [length_mergeAppend]
  unfold mergeIdx mergeOffset
  split_ifs with hp hc
  · have : ys ≠ [] := by rintro rfl; rcases xs with _ | ⟨x, xs⟩ <;> simp_all
    have := List.length_pos_iff.mpr this
    omega
  all_goals omega

theorem mergeAppend_cons_cons (x y : α) (xs ys : List α) :
    mergeAppend (x :: y :: xs) ys = x :: mergeAppend (y :: xs) ys := by
  unfold mergeAppend
  rw [List.getLast?_cons_cons]
  split_ifs <;> rfl

/-- The fusion of a concatenation is the merging append of the fusions. -/
theorem destutter_append (xs ys : List α) :
    (xs ++ ys).destutter (· ≠ ·) =
      mergeAppend (xs.destutter (· ≠ ·)) (ys.destutter (· ≠ ·)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases xs with _ | ⟨y, xs⟩
    · rcases ys with _ | ⟨y, ys⟩
      · simp
      obtain ⟨t, ht⟩ := destutter'_eq_cons (· ≠ ·) y ys
      by_cases h : x = y
      · subst h
        simp [List.destutter_cons', ht, mergeAppend]
      · simp [List.destutter_cons', ht, mergeAppend, h]
    · obtain ⟨t, ht⟩ := destutter'_eq_cons (· ≠ ·) y xs
      simp only [List.cons_append, List.destutter_cons'] at ih
      rw [List.cons_append, List.cons_append, List.destutter_cons_cons, List.destutter_cons_cons]
      by_cases h : x = y
      · subst h
        simpa using ih
      · rw [ite_eq_left h, ite_eq_left h, ih, ht, mergeAppend_cons_cons]

protected theorem IsClean.destutter_append (hx : IsClean xs) (hy : IsClean ys) :
    (xs ++ ys).destutter (· ≠ ·) = mergeAppend xs ys := by
  rw [destutter_append, List.destutter_of_isChain _ _ hx, List.destutter_of_isChain _ _ hy]

theorem isClean_mergeAppend (hx : IsClean xs) (hy : IsClean ys) : IsClean (mergeAppend xs ys) :=
  hx.destutter_append hy ▸ List.isChain_destutter _ _

end Merge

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

theorem destutter_replicate_succ (n : ℕ) (a : α) :
    (List.replicate (n + 1) a).destutter (· ≠ ·) = [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.destutter_cons_cons]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact ih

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

/-! ### Run indices of a concatenation

A position of `xs ++ ys` keeps its run index in `xs` when it lies in `xs`; a position in `ys`
moves to its run index in `ys`, offset by where the fusion of `ys` starts in the merging append
of the fusions. -/

variable {ys : List α}

theorem runIdx_append_left (h : k < xs.length) : runIdx (xs ++ ys) k = runIdx xs k := by
  unfold runIdx
  rw [List.take_append_of_le_length (by omega)]

private theorem length_destutter_take_succ (hk : k < xs.length) :
    ((xs.take (k + 1)).destutter (· ≠ ·)).length = runIdx xs k + 1 := by
  have := runIdx_lt_length_destutter (xs.take (k + 1)) (k := k) (by simp; omega)
  have h : runIdx (xs.take (k + 1)) k = runIdx xs k := by simp [runIdx, List.take_take]
  unfold runIdx at *
  omega

theorem runIdx_append_right {a : ℕ} (ha : a < ys.length) :
    runIdx (xs ++ ys) (xs.length + a) =
      mergeOffset (xs.destutter (· ≠ ·)) (ys.destutter (· ≠ ·)) + runIdx ys a := by
  have h := length_destutter_take_succ (xs := xs ++ ys) (k := xs.length + a) (by simp; omega)
  have hhead : ((ys.take (a + 1)).destutter (· ≠ ·)).head? = (ys.destutter (· ≠ ·)).head? := by
    rw [head?_destutter, head?_destutter]
    cases ys <;> simp_all
  rw [show xs.length + a + 1 = xs.length + (a + 1) by omega, List.take_length_add_append,
    destutter_append, length_mergeAppend, length_destutter_take_succ ha,
    mergeOffset_congr_right hhead] at h
  omega

end RunIndex

end OCP
