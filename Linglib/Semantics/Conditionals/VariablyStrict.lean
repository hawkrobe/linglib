module

public import Linglib.Semantics.Conditionals.Basic
public import Linglib.Core.Order.WellFoundedSet
public import Linglib.Core.Order.Filter.AtBotOn
public import Linglib.Logic.Nonmonotonic.Rational
public import Linglib.Logic.Nonmonotonic.Model

/-!
# The variably strict conditional

Lewis's variably strict conditional selects no worlds: *if p, q* is true when `q` holds at every
accessible `p`-world from some point on as the `p`-worlds come closer, that is, when `q` is in
the filter `Filter.atBotOn` of the accessible `p`-worlds. It entails truth at the best
accessible antecedent-worlds and is that conditional exactly where the Limit Assumption holds.

## Main definitions

* `variablyStrictImp`: Lewis's variably strict conditional over an accessibility assignment and a
  family of preorders.
* `StalnakerAssumption`: that each possible antecedent has exactly one closest world.

## Main results

* `variablyStrictImp_subset_orderingImp`, `mem_variablyStrictImp_iff_mem_orderingImp`: the
  variably strict conditional entails truth at the best accessible antecedent-worlds, and is it
  under the Limit Assumption.
* `forall_mem_variablyStrictImp_iff_mem_orderingImp`: the antecedents at which the two agree are
  those satisfying the Limit Assumption.
* `stalnakerAssumption_iff`: Stalnaker's Assumption says that the preorder well-orders the
  accessible worlds.
* `mem_variablyStrictImp_iff_exists`: on a total preorder it is Lewis's clause over
  comparative similarity.
* `variablyStrictImp_subset_materialImp_iff`: the pairs of an accessibility assignment and a
  family of preorders that modus ponens defines.
* `inter_subset_variablyStrictImp`: conjunctive sufficiency on a centered family.
* `isPreferential_variablyStrictImp`, `isRational_variablyStrictImp`: at a world the conditional
  satisfies system P on every preorder, and rational monotonicity on every total one.
* `not_exists_select_subset_iff_variablyStrictImp`, `not_forall_consequence_iff_variablyStrictImp`:
  on the integers it is the consequence relation of no selection, and so of no preferential model.
* `mem_variablyStrictImp_compl_singleton`: without closest antecedent-worlds, *if p, it would not
  be v* holds for every world `v`.

## References

* [lewis-1973b]
* [lewis-1975]
* [stalnaker-1968]
* [kratzer-1981]
* [kratzer-1986]
* [burgess-1981]
-/

@[expose] public section

namespace Conditional

open Nonmonotonic
open scoped Filter

variable {I W : Type*} {access : I → Set W} {p p' q q' : Set W} {i : I} {w : W}

/-! ### Variably strict conditionals

[lewis-1973b] interprets the counterfactual over an assignment to each world of a set of accessible
worlds and a total preorder of comparative similarity (§2.3), and a modal base and an ordering
source ([kratzer-1981]) give each evaluation point the same two items. *If p, q* is true at `i` when
`q` holds toward the bottom of `ord i` on the accessible `p`-worlds: every accessible `p`-world has
one at least as close all of whose accessible `p`-worlds at least as close are `q`-worlds. The
clause needs neither the Limit Assumption nor a total preorder, and on a total preorder it is
§2.3's. Under the Limit Assumption it is truth at the best accessible antecedent-worlds, the
restrictor analysis of [lewis-1975] and [kratzer-1986]. The strict conditional is the case of the
preorder relating every two worlds, and the conditional of the closest worlds the case in which
every world is accessible. -/

section Ordering

variable {ord : I → Preorder W}

/-- The variably strict conditional, true at `i` when the consequent holds toward the bottom of
the preorder `ord i` on the accessible antecedent-worlds. -/
def variablyStrictImp (access : I → Set W) (ord : I → Preorder W) (p q : Set W) : Set I :=
  {i | q ∈ atBotOn[ord i] (access i ∩ p)}

@[simp]
theorem mem_variablyStrictImp :
    i ∈ variablyStrictImp access ord p q ↔ q ∈ atBotOn[ord i] (access i ∩ p) :=
  Iff.rfl

/-- On a total preorder the variably strict conditional holds when no antecedent-world is
accessible, or some accessible antecedent-world has only consequent-worlds among the accessible
antecedent-worlds at least as close ([lewis-1973b] §2.3). -/
theorem mem_variablyStrictImp_iff_exists [Std.Total (ord i).le] :
    i ∈ variablyStrictImp access ord p q ↔ access i ∩ p = ∅ ∨
      ∃ v ∈ access i ∩ p, ∀ w ∈ access i ∩ p, (ord i).le w v → w ∈ q := by
  let := ord i
  rw [mem_variablyStrictImp]
  rcases (access i ∩ p).eq_empty_or_nonempty with h | h
  · exact iff_of_true (fun u hu ↦ absurd (h ▸ hu) (Set.notMem_empty u)) (.inl h)
  · rw [or_iff_right h.ne_empty]
    exact Filter.mem_atBotOn_iff_exists h

theorem variablyStrictImp_subset_orderingImp :
    variablyStrictImp access ord p q ⊆ orderingImp access ord p q :=
  fun _ hi ↦ Filter.setOf_minimalFor_subset_of_mem_atBotOn hi

/-! ### The Limit Assumption and Stalnaker's Assumption

[lewis-1973b]'s Limit Assumption for an antecedent says that every accessible antecedent-world has a
closest one at least as close; for every antecedent it says that the strict order is well founded
on the accessible worlds. Stalnaker's Assumption adds that the closest one is unique. -/

/-- The variably strict conditional with antecedent `p` is truth at the best accessible
antecedent-worlds exactly when every accessible `p`-world has a closest accessible `p`-world at
least as close, the Limit Assumption for `p` ([lewis-1973b] §1.4). -/
theorem forall_mem_variablyStrictImp_iff_mem_orderingImp :
    (∀ q, i ∈ variablyStrictImp access ord p q ↔ i ∈ orderingImp access ord p q) ↔
      ∀ u ∈ access i ∩ p, ∃ v ∈ (ord i).minimals (access i ∩ p), (ord i).le v u := by
  let := ord i
  refine Iff.trans ?_ (Filter.atBotOn_eq_principal_iff (f := id) (s := access i ∩ p))
  exact ⟨fun h ↦ Filter.ext fun q ↦ h q, fun h q ↦ by rw [mem_variablyStrictImp, h]; rfl⟩

theorem mem_variablyStrictImp_iff_mem_orderingImp
    (hlim : ∀ u ∈ access i ∩ p, ∃ v ∈ (ord i).minimals (access i ∩ p), (ord i).le v u) :
    i ∈ variablyStrictImp access ord p q ↔ i ∈ orderingImp access ord p q :=
  forall_mem_variablyStrictImp_iff_mem_orderingImp.2 hlim q

/-- Where each preorder is well founded on the accessible worlds, the variably strict conditional
is the conditional over the best accessible antecedent-worlds. -/
theorem orderingImp_eq_variablyStrictImp (hlim : ∀ i, (access i).WellFoundedOn (ord i).lt) :
    orderingImp access ord p q = variablyStrictImp access ord p q :=
  Set.ext fun i ↦ (mem_variablyStrictImp_iff_mem_orderingImp fun _ hu ↦
    Preorder.exists_le_mem_minimals_of_wellFoundedOn (hlim i) Set.inter_subset_left hu).symm

theorem orderingImp_eq_variablyStrictImp_of_finite (hfin : ∀ i, (access i).Finite) :
    orderingImp access ord p q = variablyStrictImp access ord p q :=
  orderingImp_eq_variablyStrictImp fun i ↦ (hfin i).wellFoundedOn

/-- Stalnaker's Assumption at `i`: an antecedent true at some accessible world has exactly one
closest accessible antecedent-world ([lewis-1973b] §3.4). -/
def StalnakerAssumption (access : I → Set W) (ord : I → Preorder W) (i : I) : Prop :=
  ∀ p : Set W, (access i ∩ p).Nonempty → ∃ v, (ord i).minimals (access i ∩ p) = {v}

/-- Stalnaker's Assumption implies the Limit Assumption for every antecedent. -/
theorem StalnakerAssumption.wellFoundedOn (h : StalnakerAssumption access ord i) :
    (access i).WellFoundedOn (ord i).lt :=
  Preorder.wellFoundedOn_lt_iff.2 fun t ht hne ↦ by
    obtain ⟨v, hv⟩ := h t (by rwa [Set.inter_eq_right.2 ht])
    exact ⟨v, by rw [Set.inter_eq_right.2 ht] at hv; exact hv ▸ rfl⟩

/-- Stalnaker's Assumption holds exactly when the preorder well-orders the accessible worlds: it is
antisymmetric on them, and every nonempty set of them has a closest member
([lewis-1973b] §3.4). -/
theorem stalnakerAssumption_iff [Std.Total (ord i).le] :
    StalnakerAssumption access ord i ↔
      (∀ j ∈ access i, ∀ k ∈ access i, (ord i).le j k → (ord i).le k j → j = k) ∧
        ∀ B ⊆ access i, B.Nonempty → ∃ b ∈ B, ∀ x ∈ B, (ord i).le b x := by
  have hmin (s : Set W) (a : W) : a ∈ (ord i).minimals s ↔ a ∈ s ∧ ∀ b ∈ s, (ord i).le a b :=
    Preorder.mem_minimals_iff_forall_le
  refine ⟨fun h ↦ ⟨fun j hj k hk hjk hkj ↦ ?_, fun B hB hne ↦ ?_⟩, fun ⟨hanti, hleast⟩ p hp ↦ ?_⟩
  · -- two tied accessible worlds are both closest among themselves
    obtain ⟨v, hv⟩ := h {j, k} ⟨j, hj, .inl rfl⟩
    have hjv : j ∈ (ord i).minimals (access i ∩ {j, k}) := (hmin _ _).2 ⟨⟨hj, .inl rfl⟩,
      fun y hy ↦ by rcases hy.2 with rfl | rfl; exacts [(ord i).le_refl _, hjk]⟩
    have hkv : k ∈ (ord i).minimals (access i ∩ {j, k}) := (hmin _ _).2 ⟨⟨hk, .inr rfl⟩,
      fun y hy ↦ by rcases hy.2 with rfl | rfl; exacts [hkj, (ord i).le_refl _]⟩
    rw [hv] at hjv hkv
    exact (Set.mem_singleton_iff.1 hjv).trans (Set.mem_singleton_iff.1 hkv).symm
  · rw [← Set.inter_eq_right.2 hB] at hne ⊢
    obtain ⟨v, hv⟩ := h B hne
    exact ⟨v, (hmin _ _).1 (hv ▸ Set.mem_singleton v)⟩
  · obtain ⟨b, hb, hbl⟩ := hleast _ Set.inter_subset_left hp
    refine ⟨b, Set.eq_singleton_iff_unique_mem.2 ⟨(hmin _ _).2 ⟨hb, hbl⟩, fun m hm ↦ ?_⟩⟩
    have hm' := (hmin _ _).1 hm
    exact hanti m hm'.1.1 b hb.1 (hm'.2 b hb) (hbl m hm'.1)

section Centering

variable {ord : W → Preorder W} {access : W → Set W}

/-- Modus ponens holds for the variably strict conditional when every world is accessible from
itself and the family is weakly centered, [lewis-1973b]'s condition (W). -/
theorem variablyStrictImp_subset_materialImp [(SetRel.cgraph access).IsRefl]
    [IsWeaklyCentered ord] : variablyStrictImp access ord p q ⊆ materialImp p q := fun w h hp ↦
  have hw : w ∈ access w := (SetRel.cgraph access).rfl
  let ⟨v, _, _, hvq⟩ := h w ⟨hw, hp⟩
  hvq w ⟨hw, hp⟩ (IsWeaklyCentered.le ord w v)

/-- Modus ponens for the variably strict conditional defines the pairs in which every world is
accessible from itself and no accessible world is strictly closer to it than itself. -/
theorem variablyStrictImp_subset_materialImp_iff :
    (∀ p q, variablyStrictImp access ord p q ⊆ materialImp p q) ↔
      ∀ w, w ∈ access w ∧ ∀ v ∈ access w, (ord w).le v w → (ord w).le w v := by
  refine ⟨fun h w ↦ ?_, fun h p q w hw hp ↦ ?_⟩
  · have hw : w ∈ access w := by_contra fun hw ↦
      h {w} ∅ (fun u hu ↦ absurd (by obtain ⟨hu, rfl⟩ := hu; exact hu) hw) rfl
    refine ⟨hw, fun v hv hvw ↦ by_contra fun hwv ↦ ?_⟩
    have key : w ∈ variablyStrictImp access ord {w, v} {v} := by
      rintro u hu
      refine ⟨v, ⟨hv, .inr rfl⟩, ?_, ?_⟩
      · rcases hu.2 with rfl | rfl
        exacts [hvw, (ord w).le_refl _]
      · rintro x ⟨-, rfl | rfl⟩ hx
        exacts [absurd hx hwv, rfl]
    exact hwv (h {w, v} {v} key (Set.mem_insert w _) ▸ (ord w).le_refl w)
  · obtain ⟨v, hv, hvw, hvq⟩ := hw w ⟨(h w).1, hp⟩
    exact hvq w ⟨(h w).1, hp⟩ ((h w).2 v hv.1 hvw)

/-- Conjunctive sufficiency: on a centered family a conditional with true antecedent and true
consequent holds, [lewis-1973b]'s condition (C). -/
theorem inter_subset_variablyStrictImp [(SetRel.cgraph access).IsRefl] [IsCentered ord] :
    p ∩ q ⊆ variablyStrictImp access ord p q := fun w ⟨hp, hq⟩ ↦
  have hw : w ∈ access w ∩ p := ⟨(SetRel.cgraph access).rfl, hp⟩
  (Filter.mem_atBotOn_iff_of_least hw fun v _ ↦ IsWeaklyCentered.le ord w v).2 fun x _ hxw ↦
    by_contra fun hxq ↦ IsCentered.not_le ord (w := w) (v := x) (fun e ↦ hxq (e ▸ hq)) hxw

end Centering

end Ordering

/-! ### Every world accessible -/

section Universal

variable {ord : W → Preorder W}

theorem variablyStrictImp_subset_closestImp :
    variablyStrictImp (fun _ ↦ Set.univ) ord p q ⊆ closestImp ord p q := fun _ hw ↦ by
  rw [closestImp_eq_orderingImp]
  exact variablyStrictImp_subset_orderingImp hw

/-- On a total ordering satisfying the Limit Assumption for `p`, the two conditionals coincide
([lewis-1973b] §1.4). -/
theorem closestImp_eq_variablyStrictImp [∀ w, Std.Total (ord w).le]
    (hlim : ∀ w, p.Nonempty → ((ord w).minimals p).Nonempty) :
    closestImp ord p q = variablyStrictImp (fun _ ↦ Set.univ) ord p q := by
  refine subset_antisymm (fun w hw ↦ ?_) variablyStrictImp_subset_closestImp
  rw [mem_variablyStrictImp, Set.univ_inter]
  let := ord w
  refine Filter.mem_atBotOn_of_setOf_minimalFor_subset (fun u hu ↦ ?_) hw
  obtain ⟨v, hv⟩ := hlim w ⟨u, hu⟩
  exact ⟨v, hv, (Preorder.mem_minimals_iff_forall_le.1 hv).2 u hu⟩

theorem closestImp_eq_variablyStrictImp_of_finite [∀ w, Std.Total (ord w).le] (hp : p.Finite) :
    closestImp ord p q = variablyStrictImp (fun _ ↦ Set.univ) ord p q :=
  closestImp_eq_variablyStrictImp fun w ↦ (ord w).minimals_nonempty_of_finite hp

/-- Where an antecedent has no closest worlds, as for [lewis-1973b]'s line more than an inch long,
*if p, it would not be v* is true for every world `v`, since every antecedent-world has a
strictly closer one. -/
theorem mem_variablyStrictImp_compl_singleton {w : W} (h : (ord w).minimals p = ∅) (v : W) :
    w ∈ variablyStrictImp (fun _ ↦ Set.univ) ord p {v}ᶜ := by
  rw [mem_variablyStrictImp, Set.univ_inter]
  intro u hu
  by_cases hvu : v ∈ p ∧ (ord w).le v u
  · have hvm : v ∉ (ord w).minimals p := h ▸ Set.notMem_empty v
    simp only [Preorder.mem_minimals_iff, hvu.1, true_and, not_forall] at hvm
    obtain ⟨x, hx, hxv, hvx⟩ := hvm
    exact ⟨x, hx, (ord w).le_trans _ _ _ hxv hvu.2, fun y _ hyx hyv ↦ hvx (hyv ▸ hyx)⟩
  · exact ⟨u, hu, (ord w).le_refl u, fun y hy hyu hyv ↦ hvu ⟨hyv ▸ hy, hyv ▸ hyu⟩⟩

theorem notMem_might_variablyStrictImp_singleton {w : W} (h : (ord w).minimals p = ∅) (v : W) :
    w ∉ might (variablyStrictImp (fun _ ↦ Set.univ) ord) p {v} :=
  fun hm ↦ hm (mem_variablyStrictImp_compl_singleton h v)

end Universal

/-! ### The consequence relation at a world

At a world the variably strict conditional relates each antecedent to its consequents. The
relation satisfies the rules of system P on every preorder, with no Limit Assumption, and
rational monotonicity on every total one ([burgess-1981]). -/

section Consequence

variable {ord : I → Preorder W}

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

end Consequence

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
