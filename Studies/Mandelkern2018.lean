module

public import Studies.Stalnaker1968

/-!
# Mandelkern (2018): The Case of the Missing 'If'

In the theory of conditionals of Stalnaker (1968), relative possibility enters the conditions on
a selection function only through the second, that the absurd world is selected only if no world
possible relative to the base world verifies the antecedent. A selection function may then select
a world that is not possible relative to the base world, and necessity defined as `¬A > A`, which
is truth at every selected world, is stronger than truth at every world possible relative to the
base world. Accessibility requires the selected world to be possible relative to the base world
whenever some such world verifies the antecedent, and to be the absurd world otherwise. Given
Stalnaker's conditions it is equivalent to reading the second condition as a biconditional, to
the stipulation of Stalnaker and Thomason that a selected world is possible relative to the base
world, and to the agreement of the two necessities. Over a transitive relation `□A ⊃ □□A` is
then valid, and it can fail without Accessibility.

## Main definitions

* `Mandelkern2018.Accessibility`: the selected world is possible relative to the base world when
  some such world verifies the antecedent, and is the absurd world otherwise.
* `Mandelkern2018.AbsurdityBiconditional`: the absurd world is selected exactly when no world
  possible relative to the base world verifies the antecedent.

## References

* [mandelkern-2018]
* [stalnaker-1968]
* [stalnaker-thomason-1970]
-/

@[expose] public section

namespace Mandelkern2018

open Conditional Conditional.Formula Nonmonotonic Stalnaker1968

variable {W : Type*} {R R' : W → Set W} {D : W → Selection W} {w : W} {p : Set W}

/-- Accessibility: when a world possible relative to the base world verifies the antecedent, the
selected world is possible relative to the base world, and otherwise the absurd world is
selected. -/
def Accessibility (R : W → Set W) (D : W → Selection W) : Prop :=
  ∀ w A, ((R w ∩ A).Nonempty → (D w).select A ⊆ R w) ∧ (R w ∩ A = ∅ → (D w).select A = ∅)

/-- The second condition on a selection function as a biconditional: the absurd world is selected
exactly when no world possible relative to the base world verifies the antecedent. -/
def AbsurdityBiconditional (R : W → Set W) (D : W → Selection W) : Prop :=
  ∀ w A, (D w).select A = ∅ ↔ R w ∩ A = ∅

section

variable (hM : IsSelectionFunction R D)
include hM

/-- A selection function for one relation of relative possibility is a selection function for
exactly the reflexive relations within its selected worlds. -/
theorem isSelectionFunction_iff_subset_support :
    IsSelectionFunction R' D ↔ (∀ w, w ∈ R' w) ∧ ∀ w, R' w ⊆ (D w).support :=
  ⟨fun h ↦ ⟨h.refl, h.subset_support⟩, fun ⟨hR', h⟩ ↦
    { hM with
      refl := hR'
      absurdity := fun w _ hA ↦ Set.eq_empty_of_forall_notMem fun _ ⟨hv, hvA⟩ ↦
        let ⟨_, hB⟩ := Selection.mem_support.1 (h w hv)
        ((hM.isRational w).nonempty_of_mem hB hvA).ne_empty hA }⟩

omit hM in
-- Accessibility is the stipulation that a selected world is possible relative to the base world.
theorem accessibility_iff_subset : Accessibility R D ↔ ∀ w A, (D w).select A ⊆ R w := by
  refine ⟨fun h w A ↦ ?_, fun h w A ↦ ⟨fun _ ↦ h w A, fun hA ↦
    Set.eq_empty_of_subset (Set.subset_inter (h w A) ((D w).select_subset A)) hA⟩⟩
  rcases (R w ∩ A).eq_empty_or_nonempty with hA | hA
  · rw [(h w A).2 hA]
    exact Set.empty_subset _
  · exact (h w A).1 hA

theorem accessibility_iff_support_eq : Accessibility R D ↔ ∀ w, (D w).support = R w := by
  rw [accessibility_iff_subset]
  exact ⟨fun h w ↦ (Set.iUnion_subset (h w)).antisymm (hM.subset_support w),
    fun h w A ↦ (Set.subset_iUnion (D w).select A).trans (h w).subset⟩

/-- Given Stalnaker's conditions, the second condition holds as a biconditional exactly under
Accessibility. -/
theorem absurdityBiconditional_iff : AbsurdityBiconditional R D ↔ Accessibility R D := by
  rw [accessibility_iff_subset]
  refine ⟨fun h w A v hv ↦ by_contra fun hvR ↦ ?_, fun h w A ↦ ⟨hM.absurdity w A, fun hA ↦
    Set.eq_empty_of_subset (Set.subset_inter (h w A) ((D w).select_subset A)) hA⟩⟩
  exact ((hM.isRational w).nonempty_of_mem (φ := {v}) hv rfl).ne_empty
    ((h w {v}).2 (Set.inter_singleton_eq_empty.2 hvR))

/-! ### Defined necessity -/

-- Defined necessity implies truth at every world possible relative to the base world.
theorem subset_of_mem_selectionImp_compl (h : w ∈ selectionImp D pᶜ p) :
    R w ⊆ p :=
  (hM.subset_support w).trans (hM.mem_selectionImp_compl_iff.1 h)

/-- Accessibility holds exactly when defined necessity is truth at every world possible relative
to the base world. -/
theorem accessibility_iff_forall_mem_selectionImp_compl_iff :
    Accessibility R D ↔ ∀ w p, w ∈ selectionImp D pᶜ p ↔ R w ⊆ p := by
  rw [accessibility_iff_support_eq hM]
  exact ⟨fun h w p ↦ by rw [hM.mem_selectionImp_compl_iff, h w], fun h w ↦
    (hM.mem_selectionImp_compl_iff.1 ((h w (R w)).2 subset_rfl)).antisymm (hM.subset_support w)⟩

variable {α : Type*}

-- Under Accessibility, `□A ⊃ □□A` is valid when relative possibility is transitive.
theorem box_imp_box_box (hacc : Accessibility R D) (htrans : ∀ w v, v ∈ R w → R v ⊆ R w)
    (A : Formula α) (V : α → Set W) : (A.box.imp A.box.box).eval (selectionImp D) V = Set.univ :=
  have key := (accessibility_iff_forall_mem_selectionImp_compl_iff hM).1 hacc
  Set.eq_univ_of_forall fun w h ↦ by
    rw [eval_box, key] at h ⊢
    exact fun v hv ↦ (key v _).2 ((htrans w v hv).trans h)

end

open Classical in
/-- A selection function on two worlds, each possible only relative to itself, that selects the
other world for an antecedent false at the base world and true there. -/
@[simps]
noncomputable def otherSelection (w : Bool) : Selection Bool :=
  ⟨fun A ↦ if w ∈ A then {w} else A, fun A ↦ by
    split_ifs with h
    exacts [Set.singleton_subset_iff.2 h, subset_rfl]⟩

theorem isSelectionFunction_otherSelection :
    IsSelectionFunction (fun w ↦ {w}) otherSelection where
  refl _ := rfl
  subsingleton w A := by
    rw [otherSelection_select]; split_ifs with h
    · exact Set.subsingleton_singleton
    · intro x hx y hy
      cases x <;> cases y <;> cases w <;> first | rfl | exact absurd hx h | exact absurd hy h
  absurdity w A h := by
    by_cases hw : w ∈ A
    · simp [hw] at h
    · simpa using hw
  centering w A h := by simp [h]
  cso w A B h₁ h₂ := by
    simp only [otherSelection_select] at *
    by_cases hA : w ∈ A <;> by_cases hB : w ∈ B <;> simp only [hA, hB, ite_true, ite_false]
      at h₁ h₂ ⊢
    · exact absurd (h₂ rfl) hB
    · exact absurd (h₁ rfl) hA
    · exact subset_antisymm h₂ h₁

/-- Stalnaker's conditions admit a model in which a proposition holds at every world possible
relative to a world and is not necessary there in the defined sense. -/
theorem exists_subset_and_notMem_selectionImp_compl :
    ∃ (R : Bool → Set Bool) (D : Bool → Selection Bool) (w : Bool) (p : Set Bool),
      IsSelectionFunction R D ∧ R w ⊆ p ∧ w ∉ selectionImp D pᶜ p :=
  ⟨_, _, true, {true}, isSelectionFunction_otherSelection, subset_rfl, fun h ↦
    absurd (h (show false ∈ (otherSelection true).select {true}ᶜ by simp)) (by simp)⟩

open Classical in
/-- A selection function on three worlds, each possible only relative to itself, that selects an
inaccessible world: `1` at `0` and `2` at `1`, for antecedents false at the base world. -/
@[simps]
noncomputable def inaccessibleSelection (w : Fin 3) : Selection (Fin 3) :=
  ⟨fun A ↦ if w ∈ A then {w} else A ∩ {v | v = w + 1 ∧ w ≠ 2}, fun A ↦ by
    split_ifs with h
    exacts [Set.singleton_subset_iff.2 h, Set.inter_subset_left]⟩

theorem inaccessibleSelection_subset_iff {w : Fin 3} {A B : Set (Fin 3)} :
    (inaccessibleSelection w).select A ⊆ B ↔
      (w ∈ A → w ∈ B) ∧ (w ∉ A → w ≠ 2 → w + 1 ∈ A → w + 1 ∈ B) := by
  rw [inaccessibleSelection_select]
  split_ifs with h
  · simp [h]
  · simp only [h, Set.subset_def, Set.mem_inter_iff, Set.mem_ofPred_eq, false_imp_iff,
      not_false_eq_true, forall_const, true_and]
    exact ⟨fun h' hw hA ↦ h' _ ⟨hA, rfl, hw⟩, fun h' x ⟨hx, hxw, hw⟩ ↦ hxw ▸ h' hw (hxw ▸ hx)⟩

theorem isSelectionFunction_inaccessibleSelection :
    IsSelectionFunction (fun w ↦ {w}) inaccessibleSelection where
  refl _ := rfl
  subsingleton w A := by
    rw [inaccessibleSelection_select]; split_ifs
    · exact Set.subsingleton_singleton
    · exact Set.subsingleton_singleton.anti fun v hv ↦ hv.2.1
  absurdity w A h := by
    by_cases hw : w ∈ A
    · simp [hw] at h
    · simpa using hw
  centering w A h := by simp [h]
  cso w A B h₁ h₂ := by
    simp only [inaccessibleSelection_select] at *
    by_cases hA : w ∈ A <;> by_cases hB : w ∈ B <;> simp only [hA, hB, ite_true, ite_false]
      at h₁ h₂ ⊢
    · exact absurd (h₂ rfl) hB
    · exact absurd (h₁ rfl) hA
    · exact subset_antisymm (Set.subset_inter h₂ Set.inter_subset_right)
        (Set.subset_inter h₁ Set.inter_subset_right)

/-- Without Accessibility, `□A ⊃ □□A` can fail over a transitive relation of relative
possibility. -/
theorem exists_not_box_imp_box_box :
    ∃ (R : Fin 3 → Set (Fin 3)) (D : Fin 3 → Selection (Fin 3)),
      IsSelectionFunction R D ∧ (∀ w, R w = {w}) ∧
        ((atom () : Formula Unit).box.imp (atom ()).box.box).eval (selectionImp D)
            (fun _ ↦ {v | v ≠ 2}) ≠
          Set.univ := by
  refine ⟨_, _, isSelectionFunction_inaccessibleSelection, fun _ ↦ rfl, fun h ↦ ?_⟩
  have := Set.eq_univ_iff_forall.1 h 0
  revert this
  simp only [mem_eval_imp, box, eval_corner, mem_selectionImp, eval_atom, eval_neg,
    inaccessibleSelection_subset_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
  simp

end Mandelkern2018
