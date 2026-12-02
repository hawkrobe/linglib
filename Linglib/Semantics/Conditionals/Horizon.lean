module

public import Linglib.Semantics.Conditionals.Basic
public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Presupposition.Strawson

/-!
# The modal-horizon counterfactual

On von Fintel's dynamic strict analysis, a counterfactual quantifies over a modal horizon, a set
of worlds accessible from each evaluation point that the context widens as needed. *If p, would
q* presupposes that the horizon admits `p` and asserts that every `p`-world of the horizon is a
`q`-world, the strict conditional `Conditional.strictImp` over the horizon. Strengthening the
antecedent is then not classically valid, since the strengthened antecedent may fall outside the
horizon, but it is valid wherever the conclusion's presupposition holds.

## Main definitions

* `Conditional.horizonCounterfactual`: the counterfactual over a modal horizon, a trivalent
  proposition.

## Main results

* `Conditional.exists_mem_of_horizonCounterfactual_eq_true`: a true counterfactual has a
  horizon-world where antecedent and consequent hold together.
* `Conditional.antitone_posExt_horizonCounterfactual_iff`: strengthening the antecedent is
  classically valid only where no horizon meets the consequent.
* `Conditional.isStrawsonUE_horizonCounterfactual_iff`: the antecedent is a Strawson upward
  entailing position only where each horizon lies within the consequent or misses it.

## Implementation notes

The admissibility of the horizon with respect to an ordering source, a condition on the context
that does not mention the antecedent, is left to the caller. Von Fintel's page prints the
consequent as evaluated at `w`; it is evaluated at the horizon-world `w'`, as here.

## References

* [von-fintel-1999]
* [von-fintel-2000]
-/

@[expose] public section

namespace Conditional

variable {I W : Type*} (horizon : I → Set W) (p q : Set W)

open Classical in
/-- *If p, would q* over a modal horizon presupposes that the horizon admits `p` and asserts the
strict conditional over the horizon ([von-fintel-1999]'s (82) and (83)). -/
noncomputable def horizonCounterfactual : I → Trivalent :=
  Trivalent.condEvent (fun i ↦ (horizon i ∩ p).Nonempty) (· ∈ strictImp horizon p q)

variable {horizon p q} {i : I}

@[simp] theorem horizonCounterfactual_eq_undefined_iff :
    horizonCounterfactual horizon p q i = .undefined ↔ ¬ (horizon i ∩ p).Nonempty := by
  simp [horizonCounterfactual]

@[simp] theorem horizonCounterfactual_eq_true_iff :
    horizonCounterfactual horizon p q i = .true ↔ (horizon i ∩ p).Nonempty ∧ horizon i ∩ p ⊆ q := by
  simp [horizonCounterfactual]

@[simp] theorem horizonCounterfactual_eq_false_iff :
    horizonCounterfactual horizon p q i = .false ↔
      (horizon i ∩ p).Nonempty ∧ ¬ horizon i ∩ p ⊆ q := by
  simp [horizonCounterfactual]

/-- A true counterfactual has a horizon-world where its antecedent and consequent hold together. -/
theorem exists_mem_of_horizonCounterfactual_eq_true
    (h : horizonCounterfactual horizon p q i = .true) :
    ∃ w ∈ horizon i, w ∈ p ∧ w ∈ q :=
  let ⟨⟨w, hw⟩, hs⟩ := horizonCounterfactual_eq_true_iff.1 h
  ⟨w, hw.1, hw.2, hs hw⟩

end Conditional

/-! ### Conditional antecedents -/

namespace Conditional

open Presupposition Trivalent

variable {I W : Type*} (horizon : I → Set W) (q : Set W)

open Classical in
/-- The modal-horizon counterfactual is Strawson anti-additive in its antecedent ([gajewski-2011],
Appendix 1). -/
theorem isStrawsonAntiAdditive_horizonCounterfactual :
    IsStrawsonAntiAdditive (horizonCounterfactual horizon · q) :=
  .of_map_sup (a := fun p i ↦ i ∈ strictImp horizon p q)
    (fun p p' ↦ funext fun i ↦ propext <| by
      show i ∈ strictImp horizon (p ∪ p') q ↔ i ∈ strictImp horizon p q ∧ i ∈ strictImp horizon p' q
      rw [strictImp_union_left]
      exact Iff.rfl)
    fun _ _ ↦ condEvent_kLE

variable {horizon q} {i : I}

/-- Strengthening the antecedent is not classically valid, since a strengthened antecedent can
fall outside the horizon ([von-fintel-1999], §4.3). -/
theorem not_antitone_posExt_horizonCounterfactual (h : (horizon i ∩ q).Nonempty) :
    ¬ Antitone fun p ↦ Trivalent.posExt (horizonCounterfactual horizon p q) :=
  let ⟨w, hw⟩ := h
  not_antitone_posExt (p := ∅) (q := {w}) (w := i) (Set.empty_subset _)
    (by simpa [Set.inter_singleton_nonempty, hw.1] using hw.2) (by simp)

/-- Strengthening the antecedent is classically valid only where the counterfactual is never
true, no horizon meeting the consequent. -/
theorem antitone_posExt_horizonCounterfactual_iff :
    (Antitone fun p ↦ Trivalent.posExt (horizonCounterfactual horizon p q)) ↔
      ∀ i, Disjoint (horizon i) q := by
  refine ⟨fun h i ↦ Set.disjoint_iff_inter_eq_empty.2 <| Set.not_nonempty_iff_eq_empty.1 fun hn ↦
    not_antitone_posExt_horizonCounterfactual hn h, fun h p p' _ i hi ↦ ?_⟩
  obtain ⟨⟨w, hw⟩, hs⟩ := horizonCounterfactual_eq_true_iff.1 hi
  exact ((h i).notMem_of_mem_left hw.1 (hs hw)).elim

/-- Weakening the antecedent is not Strawson valid either, since the weaker antecedent can admit
worlds the consequent excludes. -/
theorem not_isStrawsonUE_horizonCounterfactual (h : (horizon i ∩ q).Nonempty)
    (h' : ¬ horizon i ⊆ q) : ¬ IsStrawsonUE (horizonCounterfactual horizon · q) :=
  let ⟨w, hw⟩ := h
  let ⟨w', hw', hq'⟩ := Set.not_subset.1 h'
  not_isStrawsonUE (p := {w}) (q := {w, w'}) (w := i) (by simp)
    (by simpa [Set.inter_singleton_nonempty, hw.1] using hw.2)
    (horizonCounterfactual_eq_false_iff.2
      ⟨⟨w, hw.1, by simp⟩, fun hs ↦ hq' (hs ⟨hw', by simp⟩)⟩)

/-- The counterfactual is Strawson upward entailing in its antecedent only where each horizon
lies within the consequent or misses it. -/
theorem isStrawsonUE_horizonCounterfactual_iff :
    IsStrawsonUE (horizonCounterfactual horizon · q) ↔
      ∀ i, horizon i ⊆ q ∨ Disjoint (horizon i) q := by
  refine ⟨fun h i ↦ or_iff_not_imp_left.2 fun hs ↦ Set.disjoint_iff_inter_eq_empty.2 <|
    Set.not_nonempty_iff_eq_empty.1 fun hn ↦ not_isStrawsonUE_horizonCounterfactual hn hs h,
    fun h p p' hpp' i hi _ ↦ ?_⟩
  obtain ⟨⟨w, hw⟩, hs⟩ := horizonCounterfactual_eq_true_iff.1 hi
  have hsub := (h i).resolve_right fun hd ↦ hd.notMem_of_mem_left hw.1 (hs hw)
  exact horizonCounterfactual_eq_true_iff.2
    ⟨⟨w, hw.1, hpp' hw.2⟩, Set.inter_subset_left.trans hsub⟩

end Conditional
