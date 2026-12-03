/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.SearchCopy.Basic
public import Linglib.Phonology.Subregular.Function.OSL

/-!
# Search and copy as a strictly local function

The run of a search-and-copy rule is a strictly 2-local function on the rule's tier. Where no
write changes a target's visibility, each target copies from the previous visible output, and
the run is tier-based output strictly local. Where the targets are invisible, each copies from
the previous visible input, and the run is tier-based input strictly local.

## Main definitions

* `Phonology.SearchCopy.toOSLRule`: the output strictly 2-local rule of a search-and-copy rule.
* `Phonology.SearchCopy.toISLRule`: its input strictly 2-local rule.

## Main results

* `Phonology.SearchCopy.toOSLRule_applyOnTier`: where writes preserve visibility, the output
  strictly local rule run on the tier is the left-to-right run.
* `Phonology.SearchCopy.filter_scan`: the visible part of the run is the rule applied to the
  visible part of the word.
* `Phonology.SearchCopy.scan_eq_toOSLRule_apply`: on a word whose segments are all visible the
  run is the output strictly local rule with no projection.
* `Phonology.SearchCopy.toISLRule_applyOnTier`: where the targets are invisible, the input
  strictly local rule run on the tier is the left-to-right run.

## References

* [chandlee-eyraud-heinz-2015]
* [burness-mcmullin-2019]
* [andersson-dolatian-hao-2020]
* [belth-2026]
-/

@[expose] public section

namespace Phonology

namespace SearchCopy

variable {α : Type*} (r : SearchCopy α)

/-! ### Output strictly local -/

/-- The rule as a 2-OSL rule ([chandlee-eyraud-heinz-2015]) in which each target copies from
the previous output segment. -/
def toOSLRule : Subregular.OSLRule 2 α α where
  windowOutput window s := [r.emit window.getLast? s]

@[simp] theorem toOSLRule_windowOutput (window : List α) (s : α) :
    r.toOSLRule.windowOutput window s = [r.emit window.getLast? s] :=
  rfl

/-- When writes preserve visibility, the OSL rule run with its window over the visible output
([burness-mcmullin-2019]) is the Mealy run, the last visible output segment being the machine's
state. -/
theorem toOSLRule_applyOnTier (hw : r.PreservesTier) :
    r.toOSLRule.applyOnTier r.tier = r.scan := by
  funext w
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    have hv : ((r.scan w).filter (r.tier ·)).getLast? = r.toMealy.evalFrom none w :=
      r.getLast?_filter_scan hw w
    rw [Subregular.OSLRule.applyOnTier_append_singleton, ih, toOSLRule_windowOutput,
      List.getLast?_rtake]
    simp only [Nat.reduceSub, one_ne_zero, ↓reduceIte, hv]
    rw [scan_eq_runFrom, scan_eq_runFrom, Mealy.runFrom_append]
    simp

/-- When writes preserve visibility, the run restricted to the visible segments is the 2-OSL
rule on their projection, Belth's composition of a local rule with a tier projection. -/
theorem filter_scan (hw : r.PreservesTier) (w : List α) :
    (r.scan w).filter (decide <| r.tier ·) = r.toOSLRule.apply (w.filter (decide <| r.tier ·)) := by
  rw [← toOSLRule_applyOnTier r hw]
  refine r.toOSLRule.filter_applyOnTier (fun _ s y hy ↦ ?_) w
  rw [toOSLRule_windowOutput, List.mem_singleton] at hy
  exact hy ▸ r.tier_emit_iff hw _ s

theorem eval_toMealy_of_forall_tier {w : List α} (h : ∀ s ∈ w, r.tier s) :
    r.toMealy.eval w = (r.scan w).getLast? := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x _ =>
    rw [Mealy.eval, Mealy.evalFrom_append, scan_eq_runFrom, Mealy.runFrom_append]
    simp [h x (by simp)]

/-- On a word whose segments are all visible the run is the 2-OSL rule with no projection: a
rule over the whole alphabet as its tier is strictly local. -/
theorem scan_eq_toOSLRule_apply {w : List α} (h : ∀ s ∈ w, r.tier s) :
    r.scan w = r.toOSLRule.apply w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    have hw : ∀ s ∈ w, r.tier s := fun s hs ↦ h s (List.mem_append_left _ hs)
    rw [Subregular.OSLRule.apply_append_singleton, ← ih hw, toOSLRule_windowOutput,
      List.getLast?_rtake, ← r.eval_toMealy_of_forall_tier hw, scan_eq_runFrom,
      Mealy.runFrom_append]
    rfl

/-! ### Input strictly local -/

/-- The rule as a 2-ISL rule in which each target copies from the previous input segment. -/
def toISLRule : Subregular.ISLRule 2 α α where
  windowOutput window s := [r.emit window.getLast? s]

@[simp] theorem toISLRule_windowOutput (window : List α) (s : α) :
    r.toISLRule.windowOutput window s = [r.emit window.getLast? s] :=
  rfl

/-- When the targets are invisible, the ISL rule run with its window over the visible input
([andersson-dolatian-hao-2020]) is the Mealy run, a visible segment being emitted as read. -/
theorem toISLRule_applyOnTier (h : ∀ s, r.IsTarget s → ¬ r.tier s) :
    r.toISLRule.applyOnTier r.tier = r.scan := by
  have he : ∀ w s, r.tier s → r.emit w s = s := fun w s hs ↦
    r.emit_of_not_isTarget (fun ht ↦ h s ht hs) w
  funext w
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    have hv : (w.filter (r.tier ·)).getLast? = r.toMealy.evalFrom none w := by
      clear ih
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w y ihw =>
        rw [Mealy.evalFrom_append, List.filter_append]
        by_cases hy : r.tier y
        · simp [hy, he _ y hy]
        · simp [hy, ihw]
    rw [Subregular.ISLRule.applyOnTier_append_singleton, ih, toISLRule_windowOutput,
      List.getLast?_rtake]
    simp only [Nat.reduceSub, one_ne_zero, ↓reduceIte, hv]
    rw [scan_eq_runFrom, scan_eq_runFrom, Mealy.runFrom_append]
    simp

end SearchCopy

end Phonology
