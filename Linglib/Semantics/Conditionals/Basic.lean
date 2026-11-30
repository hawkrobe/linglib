module

public import Mathlib.Data.Set.Basic
public import Linglib.Core.Order.WellFoundedSet
public import Linglib.Logic.Nonmonotonic.Preferential
public import Linglib.Logic.Modal.Definability

/-!
# Conditional operators

This file defines conditional operators on propositions, taken as sets of worlds. Most theories
of the conditional derive it from a domain of antecedent-worlds: *if p, q* is true when `q` holds
throughout the domain that `p` picks out from the evaluation point. The theories differ in the
domain, which is the accessible antecedent-worlds for the strict conditional and the closest
accessible antecedent-worlds under the Limit Assumption. Lewis's variably strict conditional
needs no such domain: *if p, q* is true when `q` holds at every accessible `p`-world from some
point on as the `p`-worlds come closer, and it reduces to the closest-world conditional exactly
where the Limit Assumption holds.

## Main definitions

* `ofDomain`: the conditional quantifying over a domain of antecedent-worlds.
* `materialImp`, `strictImp`: the material and strict conditionals.
* `variablyStrictImp`: Lewis's variably strict conditional over an accessibility assignment and a
  family of preorders.
* `IsWeaklyCentered`, `IsCentered`: weak centering and centering of a family of preorders.
* `closestImp`: the conditional of the minimal antecedent-worlds.
* `orderingImp`: the conditional over the best accessible antecedent-worlds under a preorder.
* `StalnakerAssumption`: that each possible antecedent has exactly one closest world.
* `might`: the *might* counterfactual of a *would* conditional.

## Main results

* `ofDomain_eq_core`: the conditional over a domain is necessity along the relation of its domain.
* `variablyStrictImp_subset_orderingImp`, `mem_variablyStrictImp_iff_mem_orderingImp`: the
  variably strict conditional entails truth at the best accessible antecedent-worlds, and is it
  under the Limit Assumption.
* `forall_mem_variablyStrictImp_iff_mem_orderingImp`: the antecedents at which the two agree are
  those satisfying the Limit Assumption.
* `stalnakerAssumption_iff`: Stalnaker's Assumption says that the preorder well-orders the
  accessible worlds.
* `mem_variablyStrictImp_iff_exists`: on a total preorder it is Lewis's clause over
  comparative similarity.
* `variablyStrictImp_subset_materialImp_iff`, `closestImp_subset_materialImp_iff`: the pairs of
  an accessibility assignment and a family of preorders that modus ponens defines.
* `inter_subset_variablyStrictImp`: conjunctive sufficiency on a centered family.
* `mem_variablyStrictImp_compl_singleton`: without closest antecedent-worlds, *if p, it would not
  be v* holds for every world `v`.
* `isPreferential_variablyStrictImp`, `isRational_variablyStrictImp`: the conditional at a world
  satisfies system P on every preorder, and rational monotonicity on every total one.

## References

* [D. Lewis, *Counterfactuals* (1973)][lewis-1973b]
* [D. Lewis, *Adverbs of Quantification* (1975)][lewis-1975]
* [R. C. Stalnaker, *A Theory of Conditionals* (1968)][stalnaker-1968]
* [R. C. Stalnaker, *Indicative conditionals* (1975)][stalnaker-1975]
* [R. C. Stalnaker, *A Defense of Conditional Excluded Middle* (1981)][stalnaker-1981]
* [A. Kratzer, *The Notional Category of Modality* (1981)][kratzer-1981]
* [S. Kraus, D. Lehmann and M. Magidor, *Nonmonotonic Reasoning, Preferential Models and
  Cumulative Logics* (1990)][kraus-lehmann-magidor-1990]
* [D. Lehmann and M. Magidor, *What Does a Conditional Knowledge Base Entail?*
  (1992)][lehmann-magidor-1992]
* [J. P. Burgess, *Quick Completeness Proofs for Some Logics of Conditionals* (1981)][burgess-1981]
* [A. Kratzer, *Conditionals* (1986)][kratzer-1986]
* [C. Condoravdi, *Temporal Interpretation of Modals: Modals for the Present and for the Past*
  (2002)][condoravdi-2002]
* [K. von Fintel, *NPI Licensing, Strawson Entailment, and Context Dependency*
  (1999)][von-fintel-1999]
* [B. Grusdt, D. Lassiter and M. Franke, *Probabilistic Modeling of Rational Communication with
  Conditionals* (2022)][grusdt-lassiter-franke-2022]
* [T. Mizuno, *Strategies for Anderson Conditionals: Their Implications for the Typology of
  O-Marking and X-Marking* (2024)][mizuno-2024]
-/

@[expose] public section


namespace Conditional

open scoped Filter

variable {I W : Type*} {access : I → Set W} {p p' q q' : Set W} {i : I} {w : W}

/-! ### Material conditional -/

/-- The material conditional, true wherever the antecedent fails or the consequent holds.
Classical semantics keeps this meaning and derives its apparent exceptions pragmatically
([grusdt-lassiter-franke-2022]). -/
def materialImp (p q : Set W) : Set W := {w | w ∈ p → w ∈ q}

@[simp]
theorem mem_materialImp : w ∈ materialImp p q ↔ (w ∈ p → w ∈ q) := Iff.rfl

theorem contraposition : materialImp p q ⊆ materialImp qᶜ pᶜ :=
  fun _ h hq hp ↦ hq (h hp)

/-! ### Conditionals over a domain

A theory of the conditional picks out, for an evaluation point `i` and an antecedent `p`, a domain
of `p`-worlds, and *if p, q* is true at `i` iff `q` holds throughout it: the accessible `p`-worlds
for the strict conditional, the closest ones for [lewis-1973b] under the Limit Assumption, the
selected one for [stalnaker-1968], the best worlds of the modal base restricted by the antecedent
for the restrictor analysis ([lewis-1975], [kratzer-1986]). Principles about a single antecedent are
properties of its domain: consequent monotonicity and agglomeration always hold, Conditional
Excluded Middle and distribution over a disjunctive consequent when the domain has at most one
world, and modus ponens when an antecedent-world lies in its own domain. Principles relating
antecedents, such as antecedent strengthening or reasoning by cases, depend on how the domain varies
with the antecedent. -/

section Domain

variable {D : I → Set W → Set W} {r : Set W}

/-- The conditional quantifying over the domain `D i p`, true at `i` when `q` holds at every
world of `D i p`. -/
def ofDomain (D : I → Set W → Set W) (p q : Set W) : Set I := {i | D i p ⊆ q}

@[simp]
theorem mem_ofDomain : i ∈ ofDomain D p q ↔ D i p ⊆ q := Iff.rfl

/-- The conditional over a domain is necessity along the relation sending `i` to the worlds of
its domain, `SetRel.core` of `SetRel.cgraph`. -/
theorem ofDomain_eq_core : ofDomain D p q = (SetRel.cgraph (D · p)).core q := rfl

theorem ofDomain_mono_right (hq : q ⊆ q') : ofDomain D p q ⊆ ofDomain D p q' :=
  fun _ h ↦ h.trans hq

theorem ofDomain_inter : ofDomain D p (q ∩ r) = ofDomain D p q ∩ ofDomain D p r :=
  Set.ext fun _ ↦ Set.subset_inter_iff

theorem ofDomain_eq_univ (h : ∀ i, D i p ⊆ q) : ofDomain D p q = Set.univ :=
  Set.eq_univ_of_forall h

/-- Antecedent strengthening holds when the domain of the stronger antecedent lies within the
domain of the weaker. -/
theorem ofDomain_anti_left (hD : ∀ i, D i p' ⊆ D i p) : ofDomain D p q ⊆ ofDomain D p' q :=
  fun i h ↦ (hD i).trans h

theorem mem_ofDomain_union (hD : D i (p ∪ p') ⊆ D i p ∪ D i p') (hp : i ∈ ofDomain D p q)
    (hp' : i ∈ ofDomain D p' q) : i ∈ ofDomain D (p ∪ p') q :=
  fun _ hv ↦ (hD hv).elim (hp ·) (hp' ·)

theorem mem_ofDomain_or (h : (D i p).Subsingleton) (hq : i ∈ ofDomain D p (q ∪ r)) :
    i ∈ ofDomain D p q ∨ i ∈ ofDomain D p r := by
  rcases h.eq_empty_or_singleton with h0 | ⟨v, hv⟩
  · exact .inl (by simp [h0])
  · simpa only [mem_ofDomain, hv, Set.singleton_subset_iff, Set.mem_union] using hq

theorem mem_ofDomain_or_compl (h : (D i p).Subsingleton) :
    i ∈ ofDomain D p q ∨ i ∈ ofDomain D p qᶜ :=
  mem_ofDomain_or h (by simp)

theorem not_mem_ofDomain_and_compl {v v' : W} (hv : v ∈ D i p) (hv' : v' ∈ D i p) (hq : v ∈ q)
    (hq' : v' ∉ q) : i ∉ ofDomain D p q ∧ i ∉ ofDomain D p qᶜ :=
  ⟨fun h ↦ hq' (h hv'), fun h ↦ h hv hq⟩

theorem forall_mem_ofDomain_or_compl_iff :
    (∀ r : Set W, i ∈ ofDomain D p r ∨ i ∈ ofDomain D p rᶜ) ↔ (D i p).Subsingleton :=
  have key := ModalLogic.box_or_box_not_at_iff (R := SetRel.cgraph (D · p)) (w := i)
  ⟨fun h ↦ key.1 fun q ↦ h {v | q v}, fun h r ↦ key.2 h (· ∈ r)⟩

theorem ofDomain_subset_materialImp {D : W → Set W → Set W} (hD : ∀ w ∈ p, w ∈ D w p) :
    ofDomain D p q ⊆ materialImp p q :=
  fun w h hp ↦ h (hD w hp)

theorem materialImp_eq_ofDomain : materialImp p q = ofDomain (fun w p ↦ {w} ∩ p) p q :=
  Set.ext fun _ ↦ ⟨fun h _ hv ↦
      (Set.mem_singleton_iff.1 hv.1) ▸ h ((Set.mem_singleton_iff.1 hv.1) ▸ hv.2),
    fun h hp ↦ h ⟨rfl, hp⟩⟩

end Domain

/-! ### Strict conditional -/

/-- The strict conditional over an accessibility map, true at `i` when the consequent holds at
every accessible antecedent-world. The evaluation points may differ from the worlds quantified
over, as for a historical modal base evaluated at world-time indices ([condoravdi-2002]). -/
def strictImp (access : I → Set W) (p q : Set W) : Set I :=
  ofDomain (fun i p ↦ access i ∩ p) p q

@[simp]
theorem mem_strictImp : i ∈ strictImp access p q ↔ access i ∩ p ⊆ q := Iff.rfl

theorem mem_strictImp_forall :
    i ∈ strictImp access p q ↔ ∀ w ∈ access i, w ∈ p → w ∈ q :=
  ⟨fun h _ hw hp ↦ h ⟨hw, hp⟩, fun h w hw ↦ h w hw.1 hw.2⟩

theorem strictImp_mono_right (hq : q ⊆ q') :
    strictImp access p q ⊆ strictImp access p q' :=
  ofDomain_mono_right hq

theorem strictImp_anti_left (hp : p' ⊆ p) :
    strictImp access p q ⊆ strictImp access p' q :=
  ofDomain_anti_left fun _ ↦ Set.inter_subset_inter_right _ hp

theorem strictImp_union_left :
    strictImp access (p ∪ p') q = strictImp access p q ∩ strictImp access p' q :=
  Set.ext fun _ ↦ by
    simp only [mem_strictImp, Set.inter_union_distrib_left, Set.union_subset_iff,
      Set.mem_inter_iff]

theorem mem_strictImp_of_subset (h : access i ⊆ q) :
    i ∈ strictImp access p q :=
  Set.inter_subset_left.trans h

theorem not_subset_of_mem_strictImp
    (hm : i ∈ strictImp access p q) (hq : ¬ access i ⊆ q) :
    ¬ access i ⊆ p :=
  fun hp ↦ hq (fun _ hw ↦ hm ⟨hw, hp hw⟩)

theorem strict_implies_material {R : W → Set W} (h_refl : w ∈ R w)
    (h : w ∈ strictImp R p q) : w ∈ materialImp p q :=
  fun hp ↦ h ⟨h_refl, hp⟩

/-! ### Closest worlds

Lewis requires comparative similarity to be a total preorder of the worlds for each center, each
world closer to itself than any other is. Under the Limit Assumption, that closest antecedent-worlds
exist whenever antecedent-worlds do, his clause simplifies to the consequent holding at every
closest antecedent-world (`closestImp`, [lewis-1973b] §1.4). The operators take any family `ord : W
→ Preorder W` of preorders indexed by the evaluation world, the closest antecedent-worlds being the
minimal ones; `closestImp` is also meaningful on preorders that are not total. `might` is §1.5's
*might* counterfactual, the dual of a *would* conditional. -/

/-- The *might* counterfactual of a *would* conditional `op`, *not (if p, would not q)*
([lewis-1973b] §1.5). -/
def might (op : Set W → Set W → Set W) (p q : Set W) : Set W := (op p qᶜ)ᶜ

@[simp]
theorem mem_might {op : Set W → Set W → Set W} : w ∈ might op p q ↔ w ∉ op p qᶜ := Iff.rfl

instance {op : Set W → Set W → Set W} [Decidable (w ∈ op p qᶜ)] : Decidable (w ∈ might op p q) :=
  inferInstanceAs (Decidable (w ∉ _))

section Closest

variable {ord : W → Preorder W} {r : Set W}

/-- A family of preorders is *weakly centered* when every world is at least as close to itself as
any world is, [lewis-1973b]'s condition that a world belong to each of its nonempty spheres. -/
class IsWeaklyCentered (ord : W → Preorder W) : Prop where
  le (ord) : ∀ w v : W, (ord w).le w v

/-- A family of preorders is *centered* when every world is strictly closer to itself than any
other world is, [lewis-1973b]'s condition that the singleton of a world be one of its spheres. -/
class IsCentered (ord : W → Preorder W) : Prop where
  lt (ord) : ∀ w v : W, w ≠ v → (ord w).lt w v

/-- A centered family is weakly centered. -/
instance (priority := 100) [IsCentered ord] : IsWeaklyCentered ord where
  le w v := by
    let := ord w
    rcases eq_or_ne w v with rfl | h
    exacts [le_rfl, (IsCentered.lt ord w v h).le]

theorem IsCentered.not_le (ord : W → Preorder W) [IsCentered ord] {w v : W} (h : w ≠ v) :
    ¬ (ord w).le v w :=
  let := ord w
  (IsCentered.lt ord w v h).not_ge

/-- On a centered family the closest worlds of a proposition true at the centre are the centre
alone. -/
theorem minimals_eq_singleton [IsCentered ord] (hw : w ∈ p) : (ord w).minimals p = {w} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨hw, fun u _ _ ↦ IsWeaklyCentered.le ord w u⟩, fun u hu ↦ ?_⟩
  by_contra hne
  exact IsCentered.not_le ord (Ne.symm hne) (hu.2 hw (IsWeaklyCentered.le ord w u))


/-- The conditional of the closest antecedent-worlds, true when the consequent holds at every
closest antecedent-world. It is [lewis-1973b]'s simplification of the variably strict
conditional under the Limit Assumption (§1.4). -/
def closestImp (ord : W → Preorder W) (p q : Set W) : Set W :=
  ofDomain (fun w ↦ (ord w).minimals) p q

@[simp]
theorem mem_closestImp : w ∈ closestImp ord p q ↔ (ord w).minimals p ⊆ q := Iff.rfl

theorem mem_closestImp_iff_forall_filter [Fintype W] [DecidablePred (· ∈ p)] :
    w ∈ closestImp ord p q ↔ ∀ v ∈ Finset.univ.filter (· ∈ p),
      (∀ u ∈ Finset.univ.filter (· ∈ p), (ord w).le u v → (ord w).le v u) → v ∈ q := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h v hv hmin ↦ h ⟨hv, fun u hu ↦ hmin u hu⟩, fun h v hv ↦ h v hv.1 fun u hu ↦ hv.2 hu⟩

instance [Fintype W] [DecidableRel (ord w).le] [DecidablePred (· ∈ p)] [DecidablePred (· ∈ q)] :
    Decidable (w ∈ closestImp ord p q) :=
  decidable_of_iff _ mem_closestImp_iff_forall_filter.symm

theorem mem_closestImp_of_closest_eq_empty (h : (ord w).minimals p = ∅) :
    w ∈ closestImp ord p q :=
  (mem_closestImp.2 (h ▸ Set.empty_subset q))

/-- Modus ponens holds for the conditional of the closest worlds on a weakly centered family. -/
theorem closestImp_subset_materialImp [IsWeaklyCentered ord] :
    closestImp ord p q ⊆ materialImp p q :=
  ofDomain_subset_materialImp fun w hw ↦ ⟨hw, fun u _ _ ↦ IsWeaklyCentered.le ord w u⟩

/-- Modus ponens for the conditional of the closest worlds defines the families in which no world
is strictly closer to a world than the world itself. On total preorders these are the weakly
centered families. -/
theorem closestImp_subset_materialImp_iff :
    (∀ p q, closestImp ord p q ⊆ materialImp p q) ↔
      ∀ w v, (ord w).le v w → (ord w).le w v := by
  refine ⟨fun h w v hvw ↦ by_contra fun hwv ↦ ?_,
    fun h p q w hw hp ↦ hw ⟨hp, fun u _ huw ↦ h w u huw⟩⟩
  have hmin : (ord w).minimals {w, v} ⊆ {v} := by
    rintro u ⟨rfl | rfl, hu⟩
    exacts [absurd (hu (.inr rfl) hvw) hwv, rfl]
  exact hwv (h {w, v} {v} hmin (Set.mem_insert w _) ▸ (ord w).le_refl w)

theorem closestImp_eq_univ_of_subset (h : p ⊆ q) : closestImp ord p q = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ (Preorder.minimals_subset _ p).trans h

theorem mem_closestImp_union (hp : w ∈ closestImp ord p r) (hq : w ∈ closestImp ord q r) :
    w ∈ closestImp ord (p ∪ q) r :=
  fun _ hu ↦ (Preorder.minimals_union_subset hu).elim (hp ·) (hq ·)

theorem mem_closestImp_or_of_mem_union [Std.Total (ord w).le]
    (h : w ∈ closestImp ord (p ∪ q) r) :
    w ∈ closestImp ord p r ∨ w ∈ closestImp ord q r := by
  by_contra hn
  simp only [not_or, mem_closestImp, Set.not_subset] at hn
  obtain ⟨⟨x, hx, hxr⟩, ⟨y, hy, hyr⟩⟩ := hn
  rw [Preorder.mem_minimals_iff_forall_le] at hx hy
  rcases total_of (ord w).le x y with hxy | hyx
  · refine hxr (h (Preorder.mem_minimals_iff_forall_le.2 ⟨.inl hx.1, ?_⟩))
    exact fun u hu ↦ hu.elim (hx.2 u) fun hu ↦ (ord w).le_trans x y u hxy (hy.2 u hu)
  · refine hyr (h (Preorder.mem_minimals_iff_forall_le.2 ⟨.inr hy.1, ?_⟩))
    exact fun u hu ↦ hu.elim (fun hu ↦ (ord w).le_trans y x u hyx (hx.2 u hu)) (hy.2 u)

theorem mem_might_closestImp_iff_of_closest_eq_singleton {v : W} (h : (ord w).minimals p = {v}) :
    w ∈ might (closestImp ord) p q ↔ w ∈ closestImp ord p q := by
  simp [h]

theorem mem_might_closestImp_iff_of_cem (h_nonempty : ((ord w).minimals p).Nonempty)
    (h_cem : w ∈ closestImp ord p q ∨ w ∈ closestImp ord p qᶜ) :
    w ∈ might (closestImp ord) p q ↔ w ∈ closestImp ord p q := by
  obtain ⟨v, hv⟩ := h_nonempty
  rcases h_cem with h | h
  · exact ⟨fun _ ↦ h, fun _ hn ↦ hn hv (h hv)⟩
  · exact ⟨fun hm ↦ absurd h hm, fun hq ↦ absurd (hq hv) (h hv)⟩

end Closest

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

/-- The conditional over the best accessible antecedent-worlds, the minimal worlds of
`access i ∩ p` under the preorder `ord i`. -/
def orderingImp (access : I → Set W) (ord : I → Preorder W) (p q : Set W) : Set I :=
  ofDomain (fun i p ↦ (ord i).minimals (access i ∩ p)) p q

@[simp]
theorem mem_orderingImp :
    i ∈ orderingImp access ord p q ↔ (ord i).minimals (access i ∩ p) ⊆ q := Iff.rfl

theorem strictImp_eq_orderingImp : strictImp access p q = orderingImp access (fun _ ↦ ⊤) p q := by
  ext; simp [strictImp]

theorem closestImp_eq_orderingImp {ord : W → Preorder W} :
    closestImp ord p q = orderingImp (fun _ ↦ Set.univ) ord p q := by
  ext; simp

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

/-! ### The logic of the conditional at a world

At `i` the variably strict conditional relates each antecedent to the necessities over its
accessible worlds, so it satisfies the rules of system P ([kraus-lehmann-magidor-1990]) on every
preorder, with no Limit Assumption ([burgess-1981]), and rational monotonicity
([lehmann-magidor-1992]) on every total one, as [lewis-1973b] requires. The conditional of the
closest worlds is the relation of the minimal worlds, which has these rules when the preorder is
well-founded but not in general. On a preorder that is not total, such as an ordering source can
induce, rational monotonicity can fail. -/

section Logic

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

end Logic


end Conditional
