module

public import Linglib.Logic.Nonmonotonic.Selection.Rational
public import Linglib.Logic.Nonmonotonic.Model
public import Linglib.Semantics.Conditionals.VariablyStrict

/-!
# The consequence relation of a conditional

At a world `i` a conditional relates each antecedent to its consequents, and this relation is a
nonmonotonic consequence relation. The variably strict conditional relates an antecedent to the
necessities over its accessible worlds, so it satisfies the rules of system P on every preorder,
with no Limit Assumption, and rational monotonicity on every total one. The conditional of the
closest worlds is the relation of the minimal worlds, which has these rules when the preorder is
well-founded but not in general. On a preorder that is not total, such as an ordering source can
induce, rational monotonicity can fail.

## Main results

* `Conditional.isPreferential_variablyStrictImp`, `Conditional.isRational_variablyStrictImp`: the
  variably strict conditional at a world satisfies system P on every preorder, and rational
  monotonicity on every total one.
* `Conditional.isPreferential_closestImp`, `Conditional.isRational_closestImp`: the conditional
  of the closest worlds on a well-founded preorder.
* `Conditional.exists_not_isRational_closestImp`: rational monotonicity fails on some preorder
  that is not total.
* `Conditional.not_exists_select_subset_iff_variablyStrictImp`,
  `Conditional.not_forall_consequence_iff_variablyStrictImp`: on the integers the variably strict
  conditional is the consequence relation of no selection, and so of no preferential model.

## References

* [kraus-lehmann-magidor-1990]
* [lehmann-magidor-1992]
* [burgess-1981]
* [lewis-1973b]
-/

@[expose] public section

namespace Conditional

open scoped Filter

variable {I W : Type*} {access : I → Set W} {i : I} {w : W}

theorem isPreferential_variablyStrictImp {ord : I → Preorder W} :
    Nonmonotonic.IsPreferential fun p q ↦ i ∈ variablyStrictImp access ord p q where
  refl _ := Filter.mem_of_superset Filter.self_mem_atBotOn Set.inter_subset_right
  rightWeakening h hψχ := Filter.mem_of_superset (f := atBotOn[ord i] _) h hψχ
  and h h' := Filter.inter_mem (f := atBotOn[ord i] _) h h'
  or h h' := by
    let := ord i
    rw [mem_variablyStrictImp, Set.inter_union_distrib_left]
    exact Filter.atBotOn_union_le (Filter.mem_sup.2 ⟨h, h'⟩)
  cautiousMonotonicity h h' := by
    let := ord i
    rw [mem_variablyStrictImp, ← Set.inter_assoc, Filter.atBotOn_inter_of_mem h]
    exact h'

theorem isRational_variablyStrictImp {ord : I → Preorder W} [Std.Total (ord i).le] :
    Nonmonotonic.IsRational fun p q ↦ i ∈ variablyStrictImp access ord p q where
  toIsPreferential := isPreferential_variablyStrictImp
  rationalMonotonicity h h' := by
    let := ord i
    rw [mem_variablyStrictImp, ← Set.inter_assoc, Filter.atBotOn_inter_of_frequently h']
    exact Filter.mem_inf_of_left h

variable {ord : W → Preorder W}

/-- On a well-founded preorder the conditional of the closest worlds is preferential. -/
theorem isPreferential_closestImp (hwf : WellFounded (ord w).lt) :
    Nonmonotonic.IsPreferential fun p q ↦ w ∈ closestImp ord p q :=
  Nonmonotonic.isPreferential_minimals hwf

/-- On a well-founded total preorder the conditional of the closest worlds is rational. -/
theorem isRational_closestImp (hwf : WellFounded (ord w).lt) [Std.Total (ord w).le] :
    Nonmonotonic.IsRational fun p q ↦ w ∈ closestImp ord p q :=
  Nonmonotonic.isRational_minimals hwf

theorem exists_not_isRational_closestImp :
    ∃ ord : Fin 3 → Preorder (Fin 3),
      ¬ Nonmonotonic.IsRational fun p q ↦ (0 : Fin 3) ∈ closestImp ord p q := by
  obtain ⟨p, hp⟩ := Nonmonotonic.exists_not_isRational_atBotOn
  refine ⟨fun _ ↦ p, ?_⟩
  let := p
  simp only [Filter.atBotOn_eq_principal_of_wellFoundedLT, Filter.mem_principal,
    minimalFor_id] at hp
  exact hp

/-! ### No selection for the variably strict conditional -/

open Nonmonotonic Set in
private theorem notMem_variablyStrictImp_empty :
    () ∉ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ (inferInstance : Preorder ℤ)) univ ∅ :=
  fun h ↦ by
    rw [mem_variablyStrictImp, Filter.mem_atBotOn] at h
    obtain ⟨v, hv, -, hvt⟩ := h 0 ⟨trivial, trivial⟩
    exact hvt v hv le_rfl

open Set in
private theorem mem_variablyStrictImp_Iic (n : ℤ) :
    () ∈ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ (inferInstance : Preorder ℤ)) univ (Iic n) := by
  rw [mem_variablyStrictImp, Filter.mem_atBotOn]
  exact fun u _ ↦ ⟨min u n, ⟨trivial, trivial⟩, min_le_left u n,
    fun _ _ hw ↦ hw.trans (min_le_right u n)⟩

open Nonmonotonic Set in
/-- Without the Limit Assumption the variably strict conditional is the consequence relation of no
selection: on the integers it holds of every down-ray under the trivial restrictor and not of the
empty matrix, so the selected cases would lie in every down-ray and be none. -/
theorem not_exists_select_subset_iff_variablyStrictImp :
    ¬ ∃ N : Selection ℤ, ∀ R S,
      N.select R ⊆ S ↔ () ∈ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ inferInstance) R S := by
  rintro ⟨N, hN⟩
  refine notMem_variablyStrictImp_empty ((hN _ _).1 fun x hx ↦ ?_)
  exact absurd (mem_Iic.1 ((hN _ _).2 (mem_variablyStrictImp_Iic (x - 1)) hx)) (by omega)

open Nonmonotonic Set in
/-- Without the Limit Assumption the variably strict conditional, a rational relation, is the
consequence relation of no preferential model. -/
theorem not_forall_consequence_iff_variablyStrictImp {S : Type*} (M : PreferentialModel S ℤ) :
    ¬ ∀ R T, M.consequence R T ↔
      () ∈ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ inferInstance) R T :=
  fun h ↦ not_exists_select_subset_iff_variablyStrictImp
    ⟨M.selection, fun R T ↦ M.consequence_iff_select_selection_subset.symm.trans (h R T)⟩

end Conditional
