module

public import Linglib.Semantics.Conditionals.Basic
public import Linglib.Logic.Nonmonotonic.Selection.Rational
public import Linglib.Semantics.Reference.ChoiceFunction
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Selection functions

This file defines selection functions. A selection function is a choice function at each world
that picks the world itself from every proposition true there, so it takes a possible proposition
to a world at which it holds, intuitively the closest such world. The selection conditional
*if p, q* is true when `q` holds at the world selected for `p`, and vacuously true when `p` is
impossible. Under Stalnaker's condition (4) the selection at a world is a rational choice.

## Main definitions

* `SelectionFunction`: a selection function, a centered choice function at each world.
* `SelectionFunction.selection`: the selection at a world, the selected world of a possible
  proposition.
* `SelectionFunction.IsCSO`: Stalnaker's condition (4), that antecedents each true at the world
  selected for the other select the same world.
* `SelectionFunction.along`, `SelectionFunction.modal`: selection along an accessibility relation
  and the selectional modal it defines.

## Main results

* `SelectionFunction.exists_sel_eq`: outside a proposition any of its worlds can be selected.
* `SelectionFunction.modal_eq_core`, `SelectionFunction.modal_inter_refl`,
  `SelectionFunction.modal_eq_id`: the selectional modal along a relation is necessity along a
  function, idle where the relation is reflexive and the identity along a reflexive relation.
* `SelectionFunction.IsCSO.isRational`: under condition (4) the selection is a rational choice.

## Implementation notes

A selection function selects a world for every proposition, an impossible one included, so that
the selectional modal along a relation is the preimage of a function and commutes with negation.
The world selected for an impossible proposition is not in it and plays no part in the selection
conditional, whose domain is the `Nonmonotonic.Selection` of the worlds selected for possible
propositions.

## References

* [R. C. Stalnaker, *A Theory of Conditionals* (1968)][stalnaker-1968]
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

/-- The selection at a world: the world selected for a possible proposition, and nothing for an
impossible one. For an impossible antecedent [stalnaker-1968] selects an absurd world, at which
every sentence is true, so that the conditional is vacuously true; the empty selection plays its
part. Condition (1) forces the absurd world when no world verifies the antecedent, and condition
(2) permits it only when no world possible relative to the base world does. With every world
possible relative to every other, as here, the two coincide. -/
def SelectionFunction.selection (w : W) : Nonmonotonic.Selection W :=
  ⟨fun p ↦ {s.sel w p} ∩ p, fun _ ↦ Set.inter_subset_right⟩

theorem SelectionFunction.select_selection : (s.selection w).select p = {s.sel w p} ∩ p := rfl

theorem SelectionFunction.select_selection_of_nonempty (hp : p.Nonempty) :
    (s.selection w).select p = {s.sel w p} :=
  Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (s.inclusion w p hp))

theorem SelectionFunction.subsingleton_select_selection : ((s.selection w).select p).Subsingleton :=
  Set.subsingleton_singleton.anti Set.inter_subset_left

theorem SelectionFunction.select_selection_of_mem (hw : w ∈ p) :
    (s.selection w).select p = {w} := by
  rw [s.select_selection, s.centering w p hw,
    Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hw)]

theorem mem_selectionImp_selection :
    w ∈ selectionImp s.selection p q ↔ (p.Nonempty → s.sel w p ∈ q) := by
  rcases p.eq_empty_or_nonempty with rfl | hp
  · simp [SelectionFunction.select_selection]
  · simp [s.select_selection_of_nonempty hp, hp]

theorem mem_selectionImp_selection_of_nonempty (hp : p.Nonempty) :
    w ∈ selectionImp s.selection p q ↔ s.sel w p ∈ q :=
  (mem_selectionImp_selection s).trans ⟨fun h ↦ h hp, fun h _ ↦ h⟩

theorem mem_selectionImp_selection_of_mem (hw : w ∈ p) :
    w ∈ selectionImp s.selection p q ↔ w ∈ q := by
  rw [mem_selectionImp_selection_of_nonempty s ⟨w, hw⟩, s.centering w p hw]

theorem selectionImp_selection_inter_self : selectionImp s.selection p q ∩ p = q ∩ p :=
  Set.ext fun _ ↦ and_congr_left (mem_selectionImp_selection_of_mem s)

theorem selectionImp_selection_cem :
    w ∈ selectionImp s.selection p q ∨ w ∈ selectionImp s.selection p qᶜ :=
  mem_selectionImp_or_compl s.subsingleton_select_selection

theorem selectionImp_selection_or (h : w ∈ selectionImp s.selection p (q ∪ r)) :
    w ∈ selectionImp s.selection p q ∨ w ∈ selectionImp s.selection p r :=
  mem_selectionImp_or s.subsingleton_select_selection h

theorem selectionImp_selection_subset_materialImp :
    selectionImp s.selection p q ⊆ materialImp p q :=
  fun _ h hp ↦ (mem_selectionImp_selection_of_mem s hp).1 h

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

theorem selectionImp_selection_eq_modal {p : Set W} (hp : p.Nonempty) (q : Set W) :
    selectionImp s.selection p q = s.modal (SetRel.cgraph fun _ ↦ p) q :=
  Set.ext fun _ ↦ mem_selectionImp_selection_of_nonempty s hp

end Along

/-! ### Condition (4) -/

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

end CSO

/-! ### Condition (4) as rational choice

Under condition (4) the worlds a selection function picks at a world form a rational choice: the
relation under which `B` follows from `A` when the world selected for `A` lies in `B` is
rational. Its choices are therefore those of the closest worlds under the ordering they reveal on
pairs. -/

section RationalChoice

namespace SelectionFunction

variable {W : Type*} {s : SelectionFunction W} {w : W} {A B : Set W}

theorem eq_empty_of_select_selection_subset_empty (h : (s.selection w).select A ⊆ ∅) : A = ∅ :=
  Set.not_nonempty_iff_eq_empty.1 fun hA ↦ h ⟨rfl, s.inclusion w A hA⟩

theorem IsCSO.select_selection_eq (hs : s.IsCSO) (h₁ : (s.selection w).select B ⊆ A)
    (h₂ : (s.selection w).select A ⊆ B) :
    (s.selection w).select A = (s.selection w).select B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [Set.subset_empty_iff.1 h₁]; simp [select_selection]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rw [Set.subset_empty_iff.1 h₂]; simp [select_selection]
  rw [s.select_selection_of_nonempty hA, s.select_selection_of_nonempty hB] at *
  rw [hs w A B hA hB (h₁ rfl) (h₂ rfl)]

/-- Under condition (4) the selection at a world is a rational choice. -/
theorem IsCSO.isRational (hs : s.IsCSO) (w : W) :
    Nonmonotonic.IsRational fun A B ↦ (s.selection w).select A ⊆ B :=
  (s.selection w).isRational_of_subsingleton (fun _ ↦ s.subsingleton_select_selection)
    fun _ _ ↦ hs.select_selection_eq

end SelectionFunction

end RationalChoice

end Conditional
