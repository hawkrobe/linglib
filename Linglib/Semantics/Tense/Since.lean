module

public import Linglib.Semantics.Presupposition.Strawson
public import Mathlib.Order.Interval.Set.Basic

/-!
# The *since*-construction

This file defines the *since*-construction, *it has been five years since p*, with the meaning
von Fintel gives it: it presupposes that `p` held at the time five years before the evaluation
time and asserts that it has not held since. [It is true exactly
when](##Tense.since_eq_true_iff_isGreatest) that time is the last one at which `p` held. It is
[Strawson anti-additive](##Tense.isStrawsonAntiAdditive_since) in `p`, but [not classically
downward entailing](##Tense.not_antitone_posExt_since) on any time line, since its presupposition
fails at the empty clause, and [Strawson upward entailing only
when](##Tense.isStrawsonUE_since_iff) the shift back never moves to an earlier time.

## Implementation notes

The measure phrase is a function `ago` on times, sending the evaluation time to the time the
measure before it; nothing requires `ago t ≤ t`, and the results that need it say so. The
presupposition is the one von Fintel states, that `p` held at `ago t`. Iatridou, who names the
construction, has the clause describe an event presupposed to exist and to be unique, and the
sentence assert the size of the span back to it. The proof of Strawson anti-additivity uses only
the assertion.

## References

* [von-fintel-1999]
* [iatridou-2014]
-/

@[expose] public section

namespace Tense

open Presupposition Trivalent

section Since

variable {T : Type*} [LinearOrder T] {ago : T → T} {p : Set T} {t : T}

open Classical in
/-- *It has been five years since p* presupposes that `p` held at the time `ago t` five years
before the evaluation time `t` and asserts that it has not held since ([von-fintel-1999], after
Iatridou). -/
noncomputable def since (ago : T → T) (p : Set T) : T → Trivalent :=
  Trivalent.condEvent (fun t ↦ ago t ∈ p) (fun t ↦ Disjoint (Set.Ioc (ago t) t) p)

@[simp] theorem since_eq_undefined_iff : since ago p t = .undefined ↔ ago t ∉ p := by
  simp [since]

@[simp] theorem since_eq_true_iff :
    since ago p t = .true ↔ ago t ∈ p ∧ Disjoint (Set.Ioc (ago t) t) p := by
  simp [since]

@[simp] theorem since_eq_false_iff :
    since ago p t = .false ↔ ago t ∈ p ∧ ¬ Disjoint (Set.Ioc (ago t) t) p := by
  simp [since]

/-- *It has been five years since p* is true exactly when five years ago is the last time up to
now at which `p` held. -/
theorem since_eq_true_iff_isGreatest (h : ago t ≤ t) :
    since ago p t = .true ↔ IsGreatest (p ∩ Set.Iic t) (ago t) := by
  rw [since_eq_true_iff]
  refine and_congr ⟨fun hp ↦ ⟨hp, h⟩, fun hp ↦ hp.1⟩ ⟨fun H u hu ↦ ?_, fun H ↦ ?_⟩
  · exact not_lt.1 fun hlt ↦ Set.disjoint_left.1 H ⟨hlt, hu.2⟩ hu.1
  · exact Set.disjoint_left.2 fun u hu hup ↦ (H ⟨hup, hu.2⟩).not_gt hu.1

variable (ago)

open Classical in
/-- The *since*-construction is Strawson anti-additive in its clause. -/
theorem isStrawsonAntiAdditive_since : IsStrawsonAntiAdditive (since ago) :=
  .of_map_sup (a := fun p t ↦ Disjoint (Set.Ioc (ago t) t) p)
    (fun _ _ ↦ funext fun _ ↦ propext Set.disjoint_union_right) fun _ _ ↦ condEvent_kLE

theorem not_antitone_posExt_since [Nonempty T] :
    ¬ Antitone fun p : Set T ↦ Trivalent.posExt (since ago p) :=
  let ⟨t⟩ := ‹Nonempty T›
  not_antitone_posExt (p := ∅) (q := {ago t}) (w := t) (Set.empty_subset _) (by simp) (by simp)

variable {ago}

theorem not_isStrawsonUE_since (h : ago t < t) : ¬ IsStrawsonUE (since ago) :=
  not_isStrawsonUE (p := {ago t}) (q := .univ) (w := t) (Set.subset_univ _) (by simp)
    (by simp [Set.Ioc_eq_empty_iff, h])

/-- The *since*-construction is Strawson upward entailing only when the span it speaks of is
always empty. *It's been five years since I saw an eagle* does not Strawson-entail *it's been five
years since I saw a bird*, defined and false when a sparrow was seen since. -/
theorem isStrawsonUE_since_iff : IsStrawsonUE (since ago) ↔ ∀ t, t ≤ ago t :=
  ⟨fun h _ ↦ not_lt.1 fun hlt ↦ not_isStrawsonUE_since hlt h, fun h _ _ hpq t hp _ ↦ by
    rw [since_eq_true_iff] at hp ⊢
    exact ⟨hpq hp.1, by simp [Set.Ioc_eq_empty (h t).not_gt]⟩⟩

end Since

end Tense
