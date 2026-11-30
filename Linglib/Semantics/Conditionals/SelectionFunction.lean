module

public import Linglib.Semantics.Conditionals.Basic
public import Linglib.Logic.Nonmonotonic.Ordering
public import Linglib.Semantics.Reference.ChoiceFunction
public import Mathlib.Order.Extension.Linear
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Selection functions

This file defines selection functions and the selection conditional. A selection function is a
choice function at each world that picks the world itself from every proposition true there, so
it takes a possible proposition to a world at which it holds, intuitively the closest such world.
The selection conditional *if p, q* is true when `q` holds at the world selected for `p`, and
vacuously true when `p` is impossible. Under Stalnaker's condition (4) the selection at a world is
a rational choice, so a selection function satisfying it is the conditional of the closest worlds
under the ordering its choices from pairs reveal, a well-ordering with each world first in its
own. A similarity ordering with ties corresponds to the class of selection functions its
completions determine, and for a single conditional the supervaluation over them is the
conditional of the closest worlds.

## Main definitions

* `SelectionFunction`: a selection function, a centered choice function at each world.
* `selectionConditional`: the selection conditional.
* `SelectionFunction.IsCSO`: Stalnaker's condition (4), that antecedents each true at the world
  selected for the other select the same world.
* `SelectionFunction.restrict`: a selection function restricted to a set of worlds.
* `SelectionFunction.along`, `SelectionFunction.modal`: selection along an accessibility relation
  and the selectional modal it defines.
* `Completion`: a linear extension of a family of preorders at each center.
* `SelectionFunction.Compatible`: selection by a completion of a family of preorders.

## Main results

* `SelectionFunction.exists_sel_eq`: outside a proposition any of its worlds can be selected.
* `SelectionFunction.modal_eq_core`, `SelectionFunction.modal_inter_refl`,
  `SelectionFunction.modal_eq_id`: the selectional modal along a relation is necessity along a
  function, idle where the relation is reflexive and the identity along a reflexive relation.
* `SelectionFunction.IsCSO.isRational`: under condition (4) the selection is a rational choice.
* `SelectionFunction.IsCSO.selectionConditional_eq_closestImp`: under condition (4), the selection
  conditional is the conditional of the closest worlds under the ordering the selection reveals on
  pairs, which is centered and well-founded (`SelectionFunction.IsCSO.isCentered`,
  `SelectionFunction.IsCSO.wellFounded`).
* `SelectionFunction.Compatible.isCSO`: selection by a completion satisfies condition (4).
* `mem_closestImp_iff_forall_compatible`: the conditional of the closest worlds is the
  supervaluation over completions.

## References

* [R. C. Stalnaker, *A Theory of Conditionals* (1968)][stalnaker-1968]
* [R. C. Stalnaker, *Indicative conditionals* (1975)][stalnaker-1975]
* [R. C. Stalnaker, *A Defense of Conditional Excluded Middle* (1981)][stalnaker-1981]
-/

@[expose] public section

namespace Conditional

/-- A selection function ([stalnaker-1968]) is a choice function at each world that picks the
world itself from every proposition true there. -/
structure SelectionFunction (W : Type*) where
  /-- The choice function at each world: `sel w A` is the world selected at `w` for `A`. -/
  sel : W → ChoiceFunction W
  /-- A world at which the proposition holds selects itself. -/
  centering' : ∀ (w : W) (A : Set W), w ∈ A → sel w A = w

namespace SelectionFunction

variable {W : Type*} {w v : W} {A : Set W}

/-- The world selected for a possible proposition is one at which it holds. -/
theorem inclusion (s : SelectionFunction W) (w : W) (A : Set W) (hA : A.Nonempty) :
    s.sel w A ∈ A :=
  (s.sel w).apply_mem hA

theorem centering (s : SelectionFunction W) (w : W) (A : Set W) (hw : w ∈ A) : s.sel w A = w :=
  s.centering' w A hw

/-- The selection function of a selection map satisfying inclusion and centering. -/
def ofSel (sel : W → Set W → W) (inclusion : ∀ w A, A.Nonempty → sel w A ∈ A)
    (centering : ∀ w A, w ∈ A → sel w A = w) : SelectionFunction W where
  sel w := ⟨sel w, fun A hA ↦ inclusion w A hA⟩
  centering' := centering

@[simp]
theorem sel_ofSel {sel : W → Set W → W} {h₁ h₂} : (ofSel sel h₁ h₂).sel w A = sel w A :=
  rfl

/-- Inclusion and centering are the only constraints on a selection function, so at a world
outside a proposition any world of the proposition is selected by some selection function. -/
theorem exists_sel_eq (hv : v ∈ A) (hw : w ∉ A) : ∃ s : SelectionFunction W, s.sel w A = v := by
  classical
  refine ⟨.ofSel (fun w' A' ↦ if w' ∈ A' then w' else if w' = w ∧ A' = A then v
      else if h : A'.Nonempty then h.some else w') (fun w' A' hA' ↦ ?_)
      (fun _ _ h ↦ ite_eq_left h), by simp [hw]⟩
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂.2 ▸ hv
  · exact Set.Nonempty.some_mem _

end SelectionFunction

section SelectionConditional

variable {W : Type*} (s : SelectionFunction W) {p q r : Set W} {w : W}

/-- The domain of the selection conditional, the world selected for `p` when `p` is possible and
nothing otherwise. For an impossible antecedent [stalnaker-1968] selects an absurd world, at which
every sentence is true, so that the conditional is vacuously true; the empty domain plays its
part. Condition (1) forces the absurd world when no world verifies the antecedent, and condition
(2) permits it only when no world possible relative to the base world does. With every world
possible relative to every other, as here, the two coincide. -/
def SelectionFunction.domain (w : W) (p : Set W) : Set W := {s.sel w p} ∩ p

theorem SelectionFunction.domain_eq_singleton (hp : p.Nonempty) :
    s.domain w p = {s.sel w p} :=
  Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (s.inclusion w p hp))

theorem SelectionFunction.subsingleton_domain : (s.domain w p).Subsingleton :=
  Set.subsingleton_singleton.anti Set.inter_subset_left

theorem SelectionFunction.domain_of_mem (hw : w ∈ p) : s.domain w p = {w} := by
  rw [SelectionFunction.domain, s.centering w p hw,
    Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hw)]

/-- The selection conditional of [stalnaker-1968], true at `w` when `q` holds at the world `s`
selects for `p` and vacuously true when `p` is impossible. The indicative reading of
[stalnaker-1975] and the counterfactual reading of [stalnaker-1981] share this clause and differ
in which selection functions are admissible. -/
def selectionConditional (p q : Set W) : Set W := ofDomain s.domain p q

theorem mem_selectionConditional :
    w ∈ selectionConditional s p q ↔ (p.Nonempty → s.sel w p ∈ q) := by
  rcases p.eq_empty_or_nonempty with rfl | hp
  · simp [selectionConditional, SelectionFunction.domain]
  · simp [selectionConditional, s.domain_eq_singleton hp, hp]

theorem mem_selectionConditional_of_nonempty (hp : p.Nonempty) :
    w ∈ selectionConditional s p q ↔ s.sel w p ∈ q := by
  simp [mem_selectionConditional, hp]

theorem mem_selectionConditional_of_mem (hw : w ∈ p) :
    w ∈ selectionConditional s p q ↔ w ∈ q := by
  rw [mem_selectionConditional_of_nonempty s ⟨w, hw⟩, s.centering w p hw]

theorem selectionConditional_inter_self : selectionConditional s p q ∩ p = q ∩ p :=
  Set.ext fun _ ↦ and_congr_left (mem_selectionConditional_of_mem s)

theorem selectionConditional_cem :
    w ∈ selectionConditional s p q ∨ w ∈ selectionConditional s p qᶜ :=
  mem_ofDomain_or_compl s.subsingleton_domain

theorem selectionConditional_or (h : w ∈ selectionConditional s p (q ∪ r)) :
    w ∈ selectionConditional s p q ∨ w ∈ selectionConditional s p r :=
  mem_ofDomain_or s.subsingleton_domain h

theorem selectionConditional_subset_materialImp : selectionConditional s p q ⊆ materialImp p q :=
  fun _ h hp ↦ (mem_selectionConditional_of_mem s hp).1 h

end SelectionConditional

/-! ### Selection along a relation

A selection function selects along an accessibility relation by selecting from the successors of
a world, and the selectional modal along the relation is necessity along the graph of this
selection: the preimage of a function, so a complete lattice homomorphism. Selection is idle at
the worlds that access themselves. -/

section Along

open scoped SetRel

variable {W : Type*} (s : SelectionFunction W) (R : SetRel W W) {A : Set W} {w : W}

namespace SelectionFunction

/-- The world selected along `R` at `w`, from the `R`-successors of `w`. -/
def along (w : W) : W := s.sel w {v | w ~[R] v}

/-- The selectional modal along `R`, sending `A` to the worlds whose selection along `R` is an
`A`-world. -/
def modal : CompleteLatticeHom (Set W) (Set W) := .setPreimage (s.along R)

variable {s R}

@[simp] theorem mem_modal : w ∈ s.modal R A ↔ s.along R w ∈ A := Iff.rfl

/-- The selectional modal is necessity along the graph of the selection. -/
theorem modal_eq_core (A : Set W) : s.modal R A = (Function.graph (s.along R)).core A :=
  Set.preimage_eq_core _ A

theorem along_eq_self (h : w ~[R] w) : s.along R w = w := s.centering w _ h

theorem rel_along (h : ∃ v, w ~[R] v) : w ~[R] s.along R w := s.inclusion w {v | w ~[R] v} h

/-- At the worlds that access themselves, the selectional modal of `A` holds where `A` does. -/
theorem modal_inter_refl (A : Set W) : s.modal R A ∩ {w | w ~[R] w} = A ∩ {w | w ~[R] w} :=
  Set.ext fun w ↦ and_congr_left fun h ↦ by
    change s.along R w ∈ A ↔ w ∈ A
    rw [along_eq_self (R := R) h]

/-- Along a reflexive relation selection is idle, so the selectional modal is the identity. -/
theorem modal_eq_id [R.IsRefl] : s.modal R = CompleteLatticeHom.id (Set W) := by
  ext A w
  change s.along R w ∈ A ↔ w ∈ A
  rw [along_eq_self R.rfl]

end SelectionFunction

variable {s}

theorem selectionConditional_eq_modal {p : Set W} (hp : p.Nonempty) (q : Set W) :
    selectionConditional s p q = s.modal (SetRel.cgraph fun _ ↦ p) q :=
  Set.ext fun _ ↦ mem_selectionConditional_of_nonempty s hp

end Along

/-! ### Condition (4) and restriction -/

section CSO

variable {W : Type*} {s : SelectionFunction W} {w : W} {p q : Set W}

/-- A selection function satisfies [stalnaker-1968]'s condition (4) when two possible antecedents
each true at the world selected for the other select the same world. -/
def SelectionFunction.IsCSO (s : SelectionFunction W) : Prop :=
  ∀ w (p p' : Set W), p.Nonempty → p'.Nonempty → s.sel w p' ∈ p → s.sel w p ∈ p' →
    s.sel w p = s.sel w p'

/-- Under condition (4), the world selected for `p` lies in `q` iff it is the world selected for
`p ∩ q`. -/
theorem SelectionFunction.IsCSO.sel_mem_iff (hs : s.IsCSO) (h : (p ∩ q).Nonempty) :
    s.sel w p ∈ q ↔ s.sel w p = s.sel w (p ∩ q) :=
  ⟨fun hq ↦ hs w p (p ∩ q) (h.mono Set.inter_subset_left) h (s.inclusion w _ h).1
      ⟨s.inclusion w p (h.mono Set.inter_subset_left), hq⟩,
    fun he ↦ he ▸ (s.inclusion w _ h).2⟩

open Classical in
/-- The restriction of a selection function to a set `C`, which at a world of `C` selects among
the antecedent-worlds in `C` when there are any and otherwise selects as before. -/
noncomputable def SelectionFunction.restrict (s : SelectionFunction W) (C : Set W) :
    SelectionFunction W :=
  .ofSel (fun w A ↦ if w ∈ C ∧ (A ∩ C).Nonempty then s.sel w (A ∩ C) else s.sel w A)
    (fun w A hA ↦ by
      split_ifs with h
      · exact (s.inclusion w (A ∩ C) h.2).1
      · exact s.inclusion w A hA)
    fun w A hw ↦ by
      split_ifs with h
      · exact s.centering w (A ∩ C) ⟨hw, h.1⟩
      · exact s.centering w A hw

theorem SelectionFunction.restrict_sel_of_mem (s : SelectionFunction W) (C : Set W) {A : Set W}
    (hw : w ∈ C) (hA : (A ∩ C).Nonempty) : (s.restrict C).sel w A = s.sel w (A ∩ C) := by
  simp [SelectionFunction.restrict, hw, hA]

theorem SelectionFunction.restrict_sel_of_not_nonempty (s : SelectionFunction W) (C : Set W)
    {A : Set W} (hA : ¬ (A ∩ C).Nonempty) : (s.restrict C).sel w A = s.sel w A := by
  simp [SelectionFunction.restrict, hA]

end CSO

/-! ### Condition (4) as rational choice

Under condition (4) the worlds a selection function picks at a world form a rational choice: the
relation under which `B` follows from `A` when the world selected for `A` lies in `B` is rational
and preserves consistency (`Nonmonotonic.IsRational`). Its choices are therefore those of the
closest worlds under the ordering they reveal on pairs, a well-ordering with each world first in
its own, and a selection function satisfying condition (4) is the conditional of the closest
worlds under that ordering, the converse of `SelectionFunction.Compatible.isCSO`. -/

section RationalChoice

namespace SelectionFunction

variable {W : Type*} {s : SelectionFunction W} {w : W} {A B : Set W}

theorem eq_empty_of_domain_subset_empty (h : s.domain w A ⊆ ∅) : A = ∅ :=
  Set.not_nonempty_iff_eq_empty.1 fun hA ↦ h ⟨rfl, s.inclusion w A hA⟩

theorem IsCSO.domain_eq (hs : s.IsCSO) (h₁ : s.domain w B ⊆ A) (h₂ : s.domain w A ⊆ B) :
    s.domain w A = s.domain w B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [Set.subset_empty_iff.1 h₁]; simp [domain]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rw [Set.subset_empty_iff.1 h₂]; simp [domain]
  rw [s.domain_eq_singleton hA, s.domain_eq_singleton hB] at *
  rw [hs w A B hA hB (h₁ rfl) (h₂ rfl)]

/-- Under condition (4) the selection at a world is a rational choice. -/
theorem IsCSO.isRational (hs : s.IsCSO) (w : W) :
    Nonmonotonic.IsRational fun A B ↦ s.domain w A ⊆ B where
  refl _ := Set.inter_subset_right
  rightWeakening h hBC := h.trans hBC
  and h h' := Set.subset_inter h h'
  or {φ ψ _} h h' x hx := by
    have hsub {θ : Set W} (hθ : x ∈ θ) : s.domain w (φ ∪ ψ) ⊆ θ :=
      fun y hy ↦ s.subsingleton_domain hx hy ▸ hθ
    rcases hx.2 with hxφ | hxψ
    · rw [hs.domain_eq (Set.inter_subset_right.trans Set.subset_union_left) (hsub hxφ)] at hx
      exact h hx
    · rw [hs.domain_eq (Set.inter_subset_right.trans Set.subset_union_right) (hsub hxψ)] at hx
      exact h' hx
  cautiousMonotonicity h h' := by
    rw [hs.domain_eq (Set.subset_inter Set.inter_subset_right h)
      (Set.inter_subset_right.trans Set.inter_subset_left)]
    exact h'
  rationalMonotonicity {_ ψ _} h h' := by
    obtain ⟨x, hx, hxψ⟩ := Set.not_subset.1 h'
    have hψ : s.domain w _ ⊆ ψ := fun y hy ↦ s.subsingleton_domain hx hy ▸ not_not.1 hxψ
    rw [hs.domain_eq (Set.subset_inter Set.inter_subset_right hψ)
      (Set.inter_subset_right.trans Set.inter_subset_left)]
    exact h

/-- Under condition (4), the ordering at `w` that the selection reveals on pairs: `v` comes at
least as close as `u` when it is the world selected from `{v, u}`. -/
noncomputable abbrev IsCSO.linearOrder (hs : s.IsCSO) (w : W) : LinearOrder W :=
  { (hs.isRational w).preorder fun _ ↦ eq_empty_of_domain_subset_empty with
    le_antisymm := fun v u hvu huv ↦ s.subsingleton_domain hvu (Set.pair_comm u v ▸ huv)
    le_total := ((hs.isRational w).total_preorder fun _ ↦ eq_empty_of_domain_subset_empty).total
    toDecidableLE := Classical.decRel _ }

theorem IsCSO.minimals_eq_domain (hs : s.IsCSO) (p : Set W) :
    (hs.linearOrder w).toPreorder.minimals p = s.domain w p :=
  (hs.isRational w).minimals_preorder (fun _ ↦ eq_empty_of_domain_subset_empty) p

theorem IsCSO.isCentered (hs : s.IsCSO) : IsCentered fun w ↦ (hs.linearOrder w).toPreorder :=
  ⟨fun w w' hne ↦ @lt_of_le_of_ne W (hs.linearOrder w).toPartialOrder _ _
    (show w ∈ s.domain w {w, w'} by rw [s.domain_of_mem (by simp)]; rfl) hne⟩

theorem IsCSO.wellFounded (hs : s.IsCSO) (w : W) :
    WellFounded (hs.linearOrder w).toPreorder.lt :=
  (hs.isRational w).wellFounded_preorder_lt fun _ ↦ eq_empty_of_domain_subset_empty

/-- Under condition (4), the selection conditional is the conditional of the closest worlds
under the ordering the selection reveals. -/
theorem IsCSO.selectionConditional_eq_closestImp (hs : s.IsCSO) (p q : Set W) :
    selectionConditional s p q = closestImp (fun w ↦ (hs.linearOrder w).toPreorder) p q :=
  Set.ext fun _ ↦ by rw [mem_closestImp, hs.minimals_eq_domain]; rfl

end SelectionFunction

end RationalChoice

/-! ### Selection functions compatible with a similarity ordering

[stalnaker-1981] reads a similarity ordering with ties and incomparabilities as the class of its
completions, the well orderings of the worlds that extend it, and a conditional as true when it
is true on every completion. -/

section Compatible

variable {W : Type*} {ord : W → Preorder W} {s : SelectionFunction W} {p q : Set W} {w v : W}

/-- A completion of a family of preorders assigns to each center a linear order of the worlds
extending its strict order. -/
structure Completion (ord : W → Preorder W) where
  /-- The completed order at each center. -/
  order : W → LinearOrder W
  le_of_lt : ∀ w x y, (ord w).lt x y → (order w).le x y

/-- A selection function is selected by a completion when it selects, for each center, the least
possible antecedent-world in the completion's order. -/
def SelectionFunction.SelectedBy (s : SelectionFunction W) (c : Completion ord) : Prop :=
  ∀ w p, p.Nonempty → ∀ u ∈ p, (c.order w).le (s.sel w p) u

/-- A selection function is compatible with a family of preorders when some completion of the
family selects it. -/
def SelectionFunction.Compatible (s : SelectionFunction W) (ord : W → Preorder W) : Prop :=
  ∃ c : Completion ord, s.SelectedBy c

/-- A selection function selected by a completion satisfies [stalnaker-1968]'s condition (4). -/
theorem SelectionFunction.Compatible.isCSO (hs : s.Compatible ord) : s.IsCSO := by
  intro w p p' hp hp' h₁ h₂
  obtain ⟨c, hc⟩ := hs
  exact (c.order w).le_antisymm _ _ (hc w p hp _ h₁) (hc w p' hp' _ h₂)

theorem SelectionFunction.Compatible.sel_mem_minimals (hs : s.Compatible ord) (hp : p.Nonempty) :
    s.sel w p ∈ (ord w).minimals p := by
  obtain ⟨c, hc⟩ := hs
  refine ⟨s.inclusion w p hp, fun u hu hus ↦ ?_⟩
  by_contra hn
  have hlt : (ord w).lt u (s.sel w p) := ((ord w).lt_iff_le_not_ge _ _).2 ⟨hus, hn⟩
  exact hn (((c.order w).le_antisymm _ _ (c.le_of_lt w u _ hlt) (hc w p hp u hu)) ▸
    (ord w).le_refl _)

theorem SelectionFunction.Compatible.domain_subset (hs : s.Compatible ord) :
    s.domain w p ⊆ (ord w).minimals p := by
  rintro v ⟨rfl, hv⟩
  exact hs.sel_mem_minimals ⟨_, hv⟩

theorem SelectionFunction.Compatible.closestImp_subset (hs : s.Compatible ord) :
    closestImp ord p q ⊆ selectionConditional s p q :=
  fun _ h ↦ hs.domain_subset.trans h

theorem exists_completion (hv : v ∈ (ord w).minimals p) :
    ∃ c : Completion ord, ∀ u ∈ p, (c.order w).le v u := by
  classical
  let key : W → W → ℕ := fun w' u ↦
    if w' = w then if (ord w).lt u v then 0 else if u = v then 1 else 2 else 0
  have hkey : ∀ w' x y, (ord w').lt x y → key w' x ≤ key w' y := by
    intro w' x y hxy
    by_cases hw : w' = w
    · subst hw
      let := ord w'
      have h₀ : y < v → x < v := hxy.trans
      have h₁ : y = v → x < v := fun h ↦ h ▸ hxy
      simp only [key, ite_true]
      split_ifs <;> first | omega | (exfalso; tauto)
    · simp [key, hw]
  let order : W → LinearOrder W := fun w' ↦
    letI := ord w'
    letI : PartialOrder W := partialOrderOfSO (· < ·)
    LinearOrder.lift' (toLinearExtension ∘ toLex ∘ fun x ↦ (key w' x, x))
      (Function.Injective.comp (fun _ _ h ↦ h)
        (Function.Injective.comp toLex.injective fun _ _ h ↦ (Prod.mk.inj h).2))
  refine ⟨⟨order, fun w' x y hxy ↦ ?_⟩, fun u hu ↦ ?_⟩
  · let P : PartialOrder W := (letI := ord w'; partialOrderOfSO (· < ·))
    refine toLinearExtension.monotone ?_
    rcases (hkey w' x y hxy).lt_or_eq with hk | hk
    · exact Prod.Lex.left _ _ hk
    · show toLex (key w' x, x) ≤ toLex (key w' y, y)
      rw [hk]
      exact Prod.Lex.right _ (Or.inr hxy)
  · let P : PartialOrder W := (letI := ord w; partialOrderOfSO (· < ·))
    refine toLinearExtension.monotone ?_
    rcases eq_or_ne u v with rfl | huv
    · exact Prod.Lex.right _ (Or.inl rfl)
    · have h0 : ¬ (ord w).lt u v := fun h ↦
        (((ord w).lt_iff_le_not_ge _ _).1 h).2 (hv.2 hu (((ord w).lt_iff_le_not_ge _ _).1 h).1)
      exact Prod.Lex.left _ _ (by simp [key, h0, huv])

theorem SelectionFunction.exists_compatible [Finite W] [IsCentered ord]
    (hv : v ∈ (ord w).minimals p) :
    ∃ s : SelectionFunction W, s.Compatible ord ∧ s.sel w p = v := by
  classical
  obtain ⟨c, hcv⟩ := exists_completion hv
  have hleast : ∀ w' (p' : Set W), p'.Nonempty → ∃ m ∈ p', ∀ u ∈ p', (c.order w').le m u := by
    intro w' p' hp'
    let := c.order w'
    obtain ⟨m, hm, hmin⟩ := (wellFounded_lt (α := W)).has_min p' hp'
    exact ⟨m, hm, fun u hu ↦ not_lt.1 (hmin u hu)⟩
  choose! m hm hmle using hleast
  refine ⟨.ofSel (fun w' p' ↦ if h : p'.Nonempty then m w' p' else w') (fun w' p' hp' ↦ ?_)
    (fun w' p' hw' ↦ ?_), ⟨c, fun w' p' hp' u hu ↦ ?_⟩, ?_⟩
  · simpa [hp'] using hm w' p' hp'
  · have hne : p'.Nonempty := ⟨w', hw'⟩
    show (if h : p'.Nonempty then m w' p' else w') = w'
    simp only [hne, ↓reduceDIte]
    rcases eq_or_ne (m w' p') w' with h | h
    · exact h
    · exact (c.order w').le_antisymm _ _ (hmle w' p' ⟨w', hw'⟩ w' hw')
        (c.le_of_lt w' w' _ (IsCentered.lt ord w' _ h.symm))
  · simpa [hp'] using hmle w' p' hp' u hu
  · have hp : p.Nonempty := ⟨v, hv.1⟩
    show (if h : p.Nonempty then m w p else w) = v
    simp only [hp, ↓reduceDIte]
    exact (c.order w).le_antisymm _ _ (hmle w p hp v hv.1) (hcv _ (hm w p hp))

/-- On a finite, strongly centered family of preorders, the conditional of the closest worlds
holds iff the selection conditional is true on every completion, [stalnaker-1981]'s
supervaluation for a single conditional. -/
theorem mem_closestImp_iff_forall_compatible [Finite W] [IsCentered ord] :
    w ∈ closestImp ord p q ↔
      ∀ s : SelectionFunction W, s.Compatible ord → w ∈ selectionConditional s p q := by
  refine ⟨fun h s hs ↦ hs.closestImp_subset h, fun h v hv ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := SelectionFunction.exists_compatible hv
  exact (mem_selectionConditional_of_nonempty s ⟨_, hv.1⟩).1 (h s hs)

end Compatible

end Conditional
