module

public import Linglib.Logic.Nonmonotonic.Selection
public import Linglib.Semantics.Conditionals.Basic

/-!
# Conditionals as the consequence of a selection

A family of selections indexed by worlds expresses, for an antecedent and a consequent, the
proposition that the consequent holds of the selected cases of the antecedent. The conditional
over the best accessible antecedent-worlds is the case of the minimal cases of a preorder within
the accessible ones. Lewis's variably strict conditional, without the Limit Assumption, is the
consequence relation of no selection.

## Main results

* `Nonmonotonic.Selection.gen_minimals_comp_restrict`: the ordering conditional is the
  consequence of minimal cases within the accessible ones.
* `Nonmonotonic.Selection.not_exists_gen_iff_variablyStrictImp`: on the integers the variably
  strict conditional is the consequence relation of no selection.

## References

* [lewis-1973b]
* [kratzer-1981]
-/

@[expose] public section

namespace Nonmonotonic.Selection

open Conditional Set

variable {X : Type*} {R S : Set X}

/-- GEN over the minimal cases of a preorder within a set of accessible cases is the conditional
over the best accessible cases. -/
theorem gen_minimals_comp_restrict {I : Type*} (access : I → Set X) (ord : I → Preorder X) :
    {i | ((minimals (ord i)).comp (restrict (access i))).gen R S} = orderingImp access ord R S :=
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

/-- Without the Limit Assumption the variably strict conditional is the GEN of no normality: on the
integers it holds of every down-ray under the trivial restrictor and not of the empty matrix, so
the selected cases would lie in every down-ray and be none. -/
theorem not_exists_gen_iff_variablyStrictImp :
    ¬ ∃ N : Selection ℤ, ∀ R S,
      N.gen R S ↔ () ∈ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ inferInstance) R S := by
  rintro ⟨N, hN⟩
  refine notMem_variablyStrictImp_empty ((hN _ _).1 fun x hx ↦ ?_)
  exact absurd (mem_Iic.1 ((hN _ _).2 (mem_variablyStrictImp_Iic (x - 1)) hx)) (by omega)

end Nonmonotonic.Selection
