module

public import Linglib.Logic.Nonmonotonic.Selection.Basic
public import Linglib.Semantics.Conditionals.Basic

/-!
# Conditionals as the consequence of a selection

A conditional that quantifies over a domain of antecedent-worlds is the consequence relation of a
family of selections when the domain lies in the antecedent. The strict conditional selects the
accessible worlds, the conditional of the closest worlds the minimal ones, and the conditional
over the best accessible worlds composes the two. Lewis's variably strict conditional, without
the Limit Assumption, is the consequence relation of no selection.

## Main results

* `Conditional.strictImp_eq_ofDomain`, `Conditional.closestImp_eq_ofDomain`,
  `Conditional.orderingImp_eq_ofDomain`: three conditionals as quantification over a selection.
* `Conditional.not_exists_select_subset_iff_variablyStrictImp`: on the integers the variably
  strict conditional is the consequence relation of no selection.

## References

* [lewis-1973b]
* [kratzer-1981]
-/

@[expose] public section

namespace Conditional

open Nonmonotonic Set

variable {I W : Type*}

/-- The strict conditional quantifies over the selection of the accessible worlds. -/
theorem strictImp_eq_ofDomain (access : I → Set W) :
    strictImp access = ofDomain fun i ↦ (Selection.restrict (access i)).select := rfl

/-- The conditional of the closest antecedent-worlds quantifies over the selection of the minimal
worlds. -/
theorem closestImp_eq_ofDomain (ord : W → Preorder W) :
    closestImp ord = ofDomain fun w ↦ (Selection.minimals (ord w)).select := rfl

/-- The conditional over the best accessible antecedent-worlds quantifies over the selection of
the minimal worlds within the accessible ones. -/
theorem orderingImp_eq_ofDomain (access : I → Set W) (ord : I → Preorder W) :
    orderingImp access ord =
      ofDomain fun i ↦ ((Selection.minimals (ord i)).comp (Selection.restrict (access i))).select :=
  rfl

private theorem notMem_variablyStrictImp_empty :
    () ∉ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ (inferInstance : Preorder ℤ)) univ ∅ :=
  fun h ↦ by
    rw [mem_variablyStrictImp, Filter.mem_atBotOn] at h
    obtain ⟨v, hv, -, hvt⟩ := h 0 ⟨trivial, trivial⟩
    exact hvt v hv le_rfl

private theorem mem_variablyStrictImp_Iic (n : ℤ) :
    () ∈ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ (inferInstance : Preorder ℤ)) univ (Iic n) := by
  rw [mem_variablyStrictImp, Filter.mem_atBotOn]
  exact fun u _ ↦ ⟨min u n, ⟨trivial, trivial⟩, min_le_left u n,
    fun _ _ hw ↦ hw.trans (min_le_right u n)⟩

/-- Without the Limit Assumption the variably strict conditional is the consequence relation of no
selection: on the integers it holds of every down-ray under the trivial restrictor and not of the
empty matrix, so the selected cases would lie in every down-ray and be none. -/
theorem not_exists_select_subset_iff_variablyStrictImp :
    ¬ ∃ N : Selection ℤ, ∀ R S,
      N.select R ⊆ S ↔ () ∈ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ inferInstance) R S := by
  rintro ⟨N, hN⟩
  refine notMem_variablyStrictImp_empty ((hN _ _).1 fun x hx ↦ ?_)
  exact absurd (mem_Iic.1 ((hN _ _).2 (mem_variablyStrictImp_Iic (x - 1)) hx)) (by omega)

end Conditional
