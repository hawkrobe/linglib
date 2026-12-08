module

public import Linglib.Logic.Nonmonotonic.Selection.Basic
public import Linglib.Semantics.Conditionals.Basic

/-!
# Conditionals as the consequence of a selection

The conditional of a family of selections is true at an index when the consequent holds at every
world the selection there selects from the antecedent. The strict conditional selects the
accessible worlds, the conditional of the closest worlds the minimal ones, and the conditional
over the best accessible worlds composes the two. Lewis's variably strict conditional, without
the Limit Assumption, is the consequence relation of no selection.

## Main definitions

* `Conditional.selectionImp`: the conditional of a family of selections.

## Main results

* `Conditional.strictImp_eq_selectionImp`, `Conditional.closestImp_eq_selectionImp`,
  `Conditional.orderingImp_eq_selectionImp`: three conditionals as conditionals of selections.
* `Conditional.not_exists_select_subset_iff_variablyStrictImp`: on the integers the variably
  strict conditional is the consequence relation of no selection.

## References

* [stalnaker-1968]
* [lewis-1973b]
* [kratzer-1981]
-/

@[expose] public section

namespace Conditional

open Nonmonotonic Set

variable {I W : Type*} {D : I → Selection W} {p q : Set W} {i : I}

/-- The conditional of a family of selections, true at `i` when `q` holds at every world that
the selection at `i` selects from `p`. With one world selected it is the conditional of
[stalnaker-1968]. -/
def selectionImp (D : I → Selection W) : Set W → Set W → Set I :=
  ofDomain fun i ↦ (D i).select

@[simp]
theorem mem_selectionImp : i ∈ selectionImp D p q ↔ (D i).select p ⊆ q := Iff.rfl

/-- The strict conditional is the conditional of the selection of the accessible worlds. -/
theorem strictImp_eq_selectionImp (access : I → Set W) :
    strictImp access = selectionImp fun i ↦ Selection.restrict (access i) := rfl

/-- The conditional of the closest antecedent-worlds is the conditional of the selection of the
minimal worlds. -/
theorem closestImp_eq_selectionImp (ord : W → Preorder W) :
    closestImp ord = selectionImp fun w ↦ Selection.minimals (ord w) := rfl

/-- The conditional over the best accessible antecedent-worlds is the conditional of the
selection of the minimal worlds within the accessible ones. -/
theorem orderingImp_eq_selectionImp (access : I → Set W) (ord : I → Preorder W) :
    orderingImp access ord =
      selectionImp fun i ↦ (Selection.minimals (ord i)).comp (Selection.restrict (access i)) :=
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
