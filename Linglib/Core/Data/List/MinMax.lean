/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.List.Find
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.MinMax
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The first maximizer of a list

`List.argmax f l` is the first element of `l` at which `f` is greatest.
`Mathlib/Data/List/MinMax.lean` characterizes it by `List.idxOf`, which asks for decidable
equality on the elements. Here it is characterized by position: `argmax f l = some m` exactly
when `l = l₁ ++ m :: l₂` with `f` strictly smaller than `f m` on `l₁` and at most `f m` on `l₂`.
So the maximizer depends only on how `f` compares each element with the later ones, and two
scores that agree on those comparisons have the same maximizer. Every statement has its dual for
`List.argmin`. [UPSTREAM] candidates for that file.

## Main results

* `List.argmax_map`: `argmax` commutes with `map`.
* `List.argmax_eq_find?`: the maximizer is the first element whose score no element exceeds.
* `List.argmax_eq_some_iff_append`: the maximizer splits the list into strictly smaller elements
  before it and elements at most as large after it.
* `List.argmax_filter_of_mem`: the maximizer of `l` is the maximizer of any filter of `l` that
  keeps it.
* `List.argmax_eq_head?`: on a list sorted by decreasing score the maximizer is the head.
* `List.argmax_eq_argmax_of_pairwise`: a score that keeps the comparison of each element with the
  later ones has the same maximizer.
* `List.argmax_congr`: scores that order `l` the same way have the same maximizer.
* `List.argmax_toLex`: breaking ties by a second score that does not increase along the list does
  not change the maximizer.
* `List.maximum_map_of_monotone`: `maximum` commutes with a monotone `map`.
-/

public section

namespace List

variable {α β γ δ : Type*}

section Preorder

variable [Preorder β] [DecidableLT β] {f : α → β}

@[to_dual]
theorem argmax_map (g : δ → α) (l : List δ) : argmax f (l.map g) = (argmax (f ∘ g) l).map g := by
  suffices ∀ o : Option δ, foldl (argAux fun b c ↦ f c < f b) (o.map g) (l.map g) =
      (foldl (argAux fun b c ↦ (f ∘ g) c < (f ∘ g) b) o l).map g from this none
  intro o
  induction l generalizing o with
  | nil => rfl
  | cons a t ih =>
    rw [map_cons, foldl_cons, foldl_cons, ← ih]
    congr 1
    cases o with
    | none => rfl
    | some b => simp only [argAux, Option.map_some, Function.comp]; split_ifs <;> rfl

end Preorder

section LinearOrder

variable [LinearOrder β] [LinearOrder γ] {f : α → β} {g : α → γ} {l : List α} {m : α}

/-- The maximizer of a list is its first element whose score no element exceeds. -/
@[to_dual /-- The minimizer of a list is its first element whose score exceeds no element's. -/]
theorem argmax_eq_find? (f : α → β) (l : List α) :
    argmax f l = l.find? fun a ↦ l.all fun b ↦ decide (f b ≤ f a) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [argmax_cons, find?_cons]
    by_cases ha : ∀ b ∈ t, f b ≤ f a
    · have : ((a :: t).all fun b ↦ decide (f b ≤ f a)) = true := by simpa using ha
      rw [this]
      rcases hc : argmax f t with - | c
      · rfl
      · simp [not_lt.mpr (ha c (argmax_mem hc))]
    · have : ((a :: t).all fun b ↦ decide (f b ≤ f a)) = false := by simpa using ha
      rw [this]
      push Not at ha
      obtain ⟨b, hb, hab⟩ := ha
      rcases hc : argmax f t with - | c
      · simp [argmax_eq_none.mp hc] at hb
      · have hac : f a < f c := hab.trans_le (le_of_mem_argmax hb hc)
        simp only [hac, ite_true]
        refine (find?_eq_some_of_imp (ih ▸ hc) ?_ fun x _ hx ↦ ?_).symm
        · simpa [hac.le] using fun b hb ↦ le_of_mem_argmax hb hc
        · simp only [all_cons, Bool.and_eq_true] at hx; exact hx.2

/-- The maximizer of a list is the element with strictly smaller scores before it and scores at
most as large after it. -/
@[to_dual /-- The minimizer of a list is the element with strictly larger scores before it and
scores at least as large after it. -/]
theorem argmax_eq_some_iff_append : argmax f l = some m ↔
    ∃ l₁ l₂, l = l₁ ++ m :: l₂ ∧ (∀ a ∈ l₁, f a < f m) ∧ ∀ a ∈ l₂, f a ≤ f m := by
  rw [argmax_eq_find?, find?_eq_some_iff_append]
  constructor
  · rintro ⟨hm, l₁, l₂, rfl, h₁⟩
    simp only [all_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, not_forall,
      not_le] at hm h₁
    exact ⟨l₁, l₂, rfl, fun a ha ↦ let ⟨b, hb, hab⟩ := h₁ a ha; hab.trans_le (hm b hb),
      fun a ha ↦ hm a (by simp [ha])⟩
  · rintro ⟨l₁, l₂, rfl, h₁, h₂⟩
    refine ⟨?_, l₁, l₂, rfl, fun a ha ↦ ?_⟩
    · simpa using ⟨fun a ha ↦ (h₁ a ha).le, h₂⟩
    · simpa using .inr (.inl (h₁ a ha))

/-- The maximizer of a list is the maximizer of any filter that keeps it. -/
@[to_dual /-- The minimizer of a list is the minimizer of any filter that keeps it. -/]
theorem argmax_filter_of_mem {p : α → Bool} (h : m ∈ argmax f l) (hp : p m) :
    m ∈ argmax f (l.filter p) := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := argmax_eq_some_iff_append.1 h
  exact argmax_eq_some_iff_append.2 ⟨l₁.filter p, l₂.filter p, by simp [hp],
    fun a ha ↦ h₁ a (mem_of_mem_filter ha), fun a ha ↦ h₂ a (mem_of_mem_filter ha)⟩

/-- On a list sorted by decreasing score, `argmax` is the head. -/
@[to_dual /-- On a list sorted by increasing score, `argmin` is the head. -/]
theorem argmax_eq_head? (h : l.Pairwise fun a b ↦ f b ≤ f a) : argmax f l = l.head? := by
  cases l with
  | nil => rfl
  | cons a t => exact argmax_eq_some_iff_append.2 ⟨[], t, rfl, by simp, (pairwise_cons.1 h).1⟩

/-- A score that keeps the comparison of each element with the later ones has the same
`argmax`. -/
@[to_dual /-- A score that keeps the comparison of each element with the later ones has the same
`argmin`. -/]
theorem argmax_eq_argmax_of_pairwise
    (h : l.Pairwise fun a b ↦ (f a < f b → g a < g b) ∧ (f b ≤ f a → g b ≤ g a)) :
    argmax g l = argmax f l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [argmax_cons, argmax_cons, ih (pairwise_cons.mp h).2]
    rcases hc : argmax f t with - | c
    · rfl
    · have := (pairwise_cons.mp h).1 c (argmax_mem hc)
      by_cases hac : f a < f c
      · simp [hac, this.1 hac]
      · simp [hac, not_lt.2 (this.2 (not_lt.1 hac))]

/-- Scores that order `l` the same way have the same `argmax`. -/
@[to_dual /-- Scores that order `l` the same way have the same `argmin`. -/]
theorem argmax_congr (h : ∀ a ∈ l, ∀ b ∈ l, f a ≤ f b ↔ g a ≤ g b) : argmax f l = argmax g l :=
  .symm <| argmax_eq_argmax_of_pairwise <| pairwise_of_forall_mem_list fun a ha b hb ↦
    ⟨fun hab ↦ lt_of_not_ge fun hba ↦ hab.not_ge ((h b hb a ha).2 hba), (h b hb a ha).1⟩

/-- Breaking ties of `f` by a score that does not increase along the list does not change
`argmax`. -/
theorem argmax_toLex (h : l.Pairwise fun a b ↦ g b ≤ g a) :
    argmax (fun a ↦ toLex (f a, g a)) l = argmax f l :=
  argmax_eq_argmax_of_pairwise <| h.imp fun hba ↦
    ⟨fun hab ↦ Prod.Lex.toLex_lt_toLex.2 (.inl hab), fun hfba ↦
      Prod.Lex.toLex_le_toLex.2 (hfba.lt_or_eq.imp_right fun he ↦ ⟨he, hba⟩)⟩

/-- Breaking ties of `f` by a score that does not decrease along the list does not change
`argmin`. -/
theorem argmin_toLex (h : l.Pairwise fun a b ↦ g a ≤ g b) :
    argmin (fun a ↦ toLex (f a, g a)) l = argmin f l :=
  argmin_eq_argmin_of_pairwise <| h.imp fun hab ↦
    ⟨fun hba ↦ Prod.Lex.toLex_lt_toLex.2 (.inl hba), fun hfab ↦
      Prod.Lex.toLex_le_toLex.2 (hfab.lt_or_eq.imp_right fun he ↦ ⟨he, hab⟩)⟩

@[to_dual]
theorem maximum_map_of_monotone {g : β → γ} (hg : Monotone g) (l : List β) :
    (l.map g).maximum = l.maximum.map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [map_cons, maximum_cons, maximum_cons, ih,
      Monotone.map_max (WithBot.monotone_map_iff.mpr hg), WithBot.map_coe]

end LinearOrder

theorem pairwise_snd_lt_zipIdx (l : List α) (k : ℕ) :
    (l.zipIdx k).Pairwise fun a b ↦ a.2 < b.2 :=
  pairwise_map.1 <| by simpa using pairwise_lt_range'

end List
