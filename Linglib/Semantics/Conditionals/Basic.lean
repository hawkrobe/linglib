module

public import Mathlib.Data.Set.Basic
public import Linglib.Logic.Nonmonotonic.Selection.Basic
public import Linglib.Logic.Modal.Definability

/-!
# Conditional operators

This file defines the conditional operators on propositions, taken as sets of worlds, that
derive the conditional from a selection of antecedent-worlds: *if p, q* is true when `q` holds
at every world selected for `p` at the evaluation point. The theories differ in the worlds
selected, which are the accessible antecedent-worlds for the strict conditional, the closest
antecedent-worlds for the conditional of the closest worlds, and the best accessible
antecedent-worlds over a modal base and an ordering source.

## Main definitions

* `selectionImp`: the conditional of a family of selections of antecedent-worlds.
* `materialImp`, `strictImp`: the material and strict conditionals.
* `IsWeaklyCentered`, `IsCentered`: weak centering and centering of a family of preorders.
* `closestImp`: the conditional of the minimal antecedent-worlds.
* `orderingImp`: the conditional over the best accessible antecedent-worlds under a preorder.
* `might`: the *might* counterfactual of a *would* conditional.

## Main results

* `selectionImp_eq_core`: the conditional of a selection is necessity along the relation to the
  selected worlds.
* `selectionImp_eq_univ_of_subset`: a conditional whose antecedent entails its consequent holds
  everywhere.
* `closestImp_subset_materialImp_iff`: the families of preorders that modus ponens defines.

## References

* [D. Lewis, *Counterfactuals* (1973)][lewis-1973b]
* [D. Lewis, *Adverbs of Quantification* (1975)][lewis-1975]
* [R. C. Stalnaker, *A Theory of Conditionals* (1968)][stalnaker-1968]
* [R. C. Stalnaker, *Indicative conditionals* (1975)][stalnaker-1975]
* [R. C. Stalnaker, *A Defense of Conditional Excluded Middle* (1981)][stalnaker-1981]
* [A. Kratzer, *The Notional Category of Modality* (1981)][kratzer-1981]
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

open Nonmonotonic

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

/-! ### Conditionals of a selection

A theory of the conditional selects, for an evaluation point `i` and an antecedent `p`, some of the
`p`-worlds, and *if p, q* is true at `i` iff `q` holds at each of them: the accessible `p`-worlds
for the strict conditional, the closest ones for [lewis-1973b] under the Limit Assumption, the
selected one for [stalnaker-1968], the best worlds of the modal base restricted by the antecedent
for the restrictor analysis ([lewis-1975], [kratzer-1986]). Principles about a single antecedent are
properties of its domain: consequent monotonicity and agglomeration always hold, Conditional
Excluded Middle and distribution over a disjunctive consequent when the domain has at most one
world, and modus ponens when an antecedent-world lies in its own domain. Principles relating
antecedents, such as antecedent strengthening or reasoning by cases, depend on how the domain varies
with the antecedent. -/

section Selection

variable {D : I → Selection W} {r : Set W}

/-- The conditional of a family of selections, true at `i` when `q` holds at every world that
the selection at `i` selects from `p`. With one world selected it is the conditional of
[stalnaker-1968]. -/
def selectionImp (D : I → Selection W) (p q : Set W) : Set I := {i | (D i).select p ⊆ q}

@[simp]
theorem mem_selectionImp : i ∈ selectionImp D p q ↔ (D i).select p ⊆ q := Iff.rfl

/-- The conditional of a selection is necessity along the relation sending `i` to the worlds
selected for the antecedent, `SetRel.core` of `SetRel.cgraph`. -/
theorem selectionImp_eq_core :
    selectionImp D p q = (SetRel.cgraph fun i ↦ (D i).select p).core q := rfl

theorem selectionImp_mono_right (hq : q ⊆ q') : selectionImp D p q ⊆ selectionImp D p q' :=
  fun _ h ↦ h.trans hq

theorem selectionImp_inter : selectionImp D p (q ∩ r) = selectionImp D p q ∩ selectionImp D p r :=
  Set.ext fun _ ↦ Set.subset_inter_iff

/-- A conditional whose antecedent entails its consequent holds everywhere. -/
theorem selectionImp_eq_univ_of_subset (h : p ⊆ q) : selectionImp D p q = Set.univ :=
  Set.eq_univ_of_forall fun i ↦ ((D i).select_subset p).trans h

theorem selectionImp_eq_univ (h : ∀ i, (D i).select p ⊆ q) : selectionImp D p q = Set.univ :=
  Set.eq_univ_of_forall h

/-- Antecedent strengthening holds when the domain of the stronger antecedent lies within the
domain of the weaker. -/
theorem selectionImp_anti_left (hD : ∀ i, (D i).select p' ⊆ (D i).select p) :
    selectionImp D p q ⊆ selectionImp D p' q :=
  fun i h ↦ (hD i).trans h

theorem mem_selectionImp_union (hD : (D i).select (p ∪ p') ⊆ (D i).select p ∪ (D i).select p')
    (hp : i ∈ selectionImp D p q) (hp' : i ∈ selectionImp D p' q) : i ∈ selectionImp D (p ∪ p') q :=
  fun _ hv ↦ (hD hv).elim (hp ·) (hp' ·)

theorem mem_selectionImp_or (h : ((D i).select p).Subsingleton)
    (hq : i ∈ selectionImp D p (q ∪ r)) :
    i ∈ selectionImp D p q ∨ i ∈ selectionImp D p r := by
  rcases h.eq_empty_or_singleton with h0 | ⟨v, hv⟩
  · exact .inl (by simp [h0])
  · simpa only [mem_selectionImp, hv, Set.singleton_subset_iff, Set.mem_union] using hq

theorem mem_selectionImp_or_compl (h : ((D i).select p).Subsingleton) :
    i ∈ selectionImp D p q ∨ i ∈ selectionImp D p qᶜ :=
  mem_selectionImp_or h (by simp)

theorem not_mem_selectionImp_and_compl {v v' : W} (hv : v ∈ (D i).select p)
    (hv' : v' ∈ (D i).select p) (hq : v ∈ q) (hq' : v' ∉ q) :
    i ∉ selectionImp D p q ∧ i ∉ selectionImp D p qᶜ :=
  ⟨fun h ↦ hq' (h hv'), fun h ↦ h hv hq⟩

theorem forall_mem_selectionImp_or_compl_iff :
    (∀ r : Set W, i ∈ selectionImp D p r ∨ i ∈ selectionImp D p rᶜ) ↔
      ((D i).select p).Subsingleton :=
  have key := ModalLogic.box_or_box_not_at_iff (R := SetRel.cgraph fun i ↦ (D i).select p) (w := i)
  ⟨fun h ↦ key.1 fun q ↦ h {v | q v}, fun h r ↦ key.2 h (· ∈ r)⟩

theorem selectionImp_subset_materialImp {D : W → Selection W} (hD : ∀ w ∈ p, w ∈ (D w).select p) :
    selectionImp D p q ⊆ materialImp p q :=
  fun w h hp ↦ h (hD w hp)

theorem materialImp_eq_selectionImp :
    materialImp p q = selectionImp (fun w ↦ Selection.restrict {w}) p q :=
  Set.ext fun _ ↦ ⟨fun h _ hv ↦
      (Set.mem_singleton_iff.1 hv.1) ▸ h ((Set.mem_singleton_iff.1 hv.1) ▸ hv.2),
    fun h hp ↦ h ⟨rfl, hp⟩⟩

end Selection

/-! ### Strict conditional -/

/-- The strict conditional over an accessibility map, true at `i` when the consequent holds at
every accessible antecedent-world. The evaluation points may differ from the worlds quantified
over, as for a historical modal base evaluated at world-time indices ([condoravdi-2002]). -/
def strictImp (access : I → Set W) (p q : Set W) : Set I :=
  selectionImp (fun i ↦ .restrict (access i)) p q

@[simp]
theorem mem_strictImp : i ∈ strictImp access p q ↔ access i ∩ p ⊆ q := Iff.rfl

theorem mem_strictImp_forall :
    i ∈ strictImp access p q ↔ ∀ w ∈ access i, w ∈ p → w ∈ q :=
  ⟨fun h _ hw hp ↦ h ⟨hw, hp⟩, fun h w hw ↦ h w hw.1 hw.2⟩

theorem strictImp_mono_right (hq : q ⊆ q') :
    strictImp access p q ⊆ strictImp access p q' :=
  selectionImp_mono_right hq

theorem strictImp_anti_left (hp : p' ⊆ p) :
    strictImp access p q ⊆ strictImp access p' q :=
  selectionImp_anti_left fun _ ↦ Set.inter_subset_inter_right _ hp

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
  selectionImp (fun w ↦ .minimals (ord w)) p q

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
  selectionImp_subset_materialImp fun w hw ↦ ⟨hw, fun u _ _ ↦ IsWeaklyCentered.le ord w u⟩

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
  selectionImp_eq_univ_of_subset h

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

/-! ### Best accessible worlds

A modal base and an ordering source ([kratzer-1981]) give each evaluation point a set of
accessible worlds and a preorder on them. The strict conditional is the case of the preorder
relating every two worlds, and the conditional of the closest worlds the case in which every
world is accessible. -/

section Ordering

variable {ord : I → Preorder W}

/-- The conditional over the best accessible antecedent-worlds, the minimal worlds of
`access i ∩ p` under the preorder `ord i`. -/
def orderingImp (access : I → Set W) (ord : I → Preorder W) (p q : Set W) : Set I :=
  selectionImp (fun i ↦ (Selection.minimals (ord i)).comp (.restrict (access i))) p q

@[simp]
theorem mem_orderingImp :
    i ∈ orderingImp access ord p q ↔ (ord i).minimals (access i ∩ p) ⊆ q := Iff.rfl

theorem strictImp_eq_orderingImp : strictImp access p q = orderingImp access (fun _ ↦ ⊤) p q := by
  ext; simp [strictImp]

theorem closestImp_eq_orderingImp {ord : W → Preorder W} :
    closestImp ord p q = orderingImp (fun _ ↦ Set.univ) ord p q := by
  ext; simp

end Ordering

end Conditional
