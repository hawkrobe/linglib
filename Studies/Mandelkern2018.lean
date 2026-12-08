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

open Conditional Stalnaker1968 Stalnaker1968.Formula

variable {W : Type*} {R R' : W → Set W} {D : W → Set W → Set W} {w : W} {p : Set W}

/-- Accessibility: when a world possible relative to the base world verifies the antecedent, the
selected world is possible relative to the base world, and otherwise the absurd world is
selected. -/
def Accessibility (R : W → Set W) (D : W → Set W → Set W) : Prop :=
  ∀ w A, ((R w ∩ A).Nonempty → D w A ⊆ R w) ∧ (R w ∩ A = ∅ → D w A = ∅)

/-- The second condition on a selection function as a biconditional: the absurd world is selected
exactly when no world possible relative to the base world verifies the antecedent. -/
def AbsurdityBiconditional (R : W → Set W) (D : W → Set W → Set W) : Prop :=
  ∀ w A, D w A = ∅ ↔ R w ∩ A = ∅

section

variable (hM : IsSelectionFunction R D)
include hM

/-- A selection function for one relation of relative possibility is a selection function for
exactly the reflexive relations within its selected worlds. -/
theorem isSelectionFunction_iff_subset_selected :
    IsSelectionFunction R' D ↔ (∀ w, w ∈ R' w) ∧ ∀ w, R' w ⊆ selected D w :=
  ⟨fun h ↦ ⟨h.refl, h.subset_selected⟩, fun ⟨hR', h⟩ ↦
    { hM with
      refl := hR'
      absurdity := fun w _ hA ↦ Set.eq_empty_of_forall_notMem fun _ ⟨hv, hvA⟩ ↦
        (Prior.nonempty (hM.cso w) (hM.prior_self_iff.2 (h w hv)) hvA).ne_empty hA }⟩

-- Given the first condition, Accessibility is the stipulation that a selected world is possible
-- relative to the base world.
theorem accessibility_iff_subset : Accessibility R D ↔ ∀ w A, D w A ⊆ R w := by
  refine ⟨fun h w A ↦ ?_, fun h w A ↦ ⟨fun _ ↦ h w A, fun hA ↦
    Set.eq_empty_of_subset (Set.subset_inter (h w A) (hM.subset w A)) hA⟩⟩
  rcases (R w ∩ A).eq_empty_or_nonempty with hA | hA
  · rw [(h w A).2 hA]
    exact Set.empty_subset _
  · exact (h w A).1 hA

theorem accessibility_iff_selected_eq : Accessibility R D ↔ ∀ w, selected D w = R w := by
  rw [accessibility_iff_subset hM]
  exact ⟨fun h w ↦ (Set.iUnion_subset (h w)).antisymm (hM.subset_selected w),
    fun h w A ↦ (Set.subset_iUnion (D w) A).trans (h w).subset⟩

/-- Given Stalnaker's conditions, the second condition holds as a biconditional exactly under
Accessibility. -/
theorem absurdityBiconditional_iff : AbsurdityBiconditional R D ↔ Accessibility R D := by
  rw [accessibility_iff_subset hM]
  refine ⟨fun h w A v hv ↦ by_contra fun hvR ↦ ?_, fun h w A ↦ ⟨hM.absurdity w A, fun hA ↦
    Set.eq_empty_of_subset (Set.subset_inter (h w A) (hM.subset w A)) hA⟩⟩
  exact (Prior.nonempty (hM.cso w) (A := {v}) (hM.prior_self_iff.2 (mem_selected.2 ⟨A, hv⟩))
    rfl).ne_empty ((h w {v}).2 (Set.inter_singleton_eq_empty.2 hvR))

/-! ### Defined necessity -/

-- Defined necessity implies truth at every world possible relative to the base world.
theorem subset_of_mem_ofDomain_compl (h : w ∈ ofDomain D pᶜ p) : R w ⊆ p :=
  (hM.subset_selected w).trans (hM.mem_ofDomain_compl_iff.1 h)

/-- Accessibility holds exactly when defined necessity is truth at every world possible relative
to the base world. -/
theorem accessibility_iff_forall_mem_ofDomain_compl_iff :
    Accessibility R D ↔ ∀ w p, w ∈ ofDomain D pᶜ p ↔ R w ⊆ p := by
  rw [accessibility_iff_selected_eq hM]
  exact ⟨fun h w p ↦ by rw [hM.mem_ofDomain_compl_iff, h w], fun h w ↦
    (hM.mem_ofDomain_compl_iff.1 ((h w (R w)).2 subset_rfl)).antisymm (hM.subset_selected w)⟩

variable {α : Type*}

-- Under Accessibility, `□A ⊃ □□A` is valid when relative possibility is transitive.
theorem box_imp_box_box (hacc : Accessibility R D) (htrans : ∀ w v, v ∈ R w → R v ⊆ R w)
    (A : Formula α) (V : α → Set W) : (A.box.imp A.box.box).eval D V = Set.univ :=
  have key := (accessibility_iff_forall_mem_ofDomain_compl_iff hM).1 hacc
  Set.eq_univ_of_forall fun w h ↦ by
    rw [eval_box, key] at h ⊢
    exact fun v hv ↦ (key v _).2 ((htrans w v hv).trans h)

end

open Classical in
/-- A selection function on two worlds, each possible only relative to itself, that selects the
other world for an antecedent false at the base world and true there. -/
noncomputable def otherSelection (w : Bool) (A : Set Bool) : Set Bool := if w ∈ A then {w} else A

theorem isSelectionFunction_otherSelection :
    IsSelectionFunction (fun w ↦ {w}) otherSelection where
  refl _ := rfl
  subsingleton w A := by
    unfold otherSelection; split_ifs with h
    · exact Set.subsingleton_singleton
    · intro x hx y hy
      cases x <;> cases y <;> cases w <;> first | rfl | exact absurd hx h | exact absurd hy h
  subset w A := by
    unfold otherSelection; split_ifs with h
    exacts [Set.singleton_subset_iff.2 h, subset_rfl]
  absurdity w A h := by
    by_cases hw : w ∈ A
    · simp [otherSelection, hw] at h
    · simpa using hw
  centering w A h := by simp [otherSelection, h]
  cso w A B h₁ h₂ := by
    unfold otherSelection at *
    by_cases hA : w ∈ A <;> by_cases hB : w ∈ B <;> simp only [hA, hB, ite_true, ite_false]
      at h₁ h₂ ⊢
    · exact absurd (h₂ rfl) hB
    · exact absurd (h₁ rfl) hA
    · exact subset_antisymm h₂ h₁

/-- Stalnaker's conditions admit a model in which a proposition holds at every world possible
relative to a world and is not necessary there in the defined sense. -/
theorem exists_subset_and_notMem_ofDomain_compl :
    ∃ (R : Bool → Set Bool) (D : Bool → Set Bool → Set Bool) (w : Bool) (p : Set Bool),
      IsSelectionFunction R D ∧ R w ⊆ p ∧ w ∉ ofDomain D pᶜ p :=
  ⟨_, _, true, {true}, isSelectionFunction_otherSelection, subset_rfl, fun h ↦
    absurd (h (show false ∈ otherSelection true {true}ᶜ by simp [otherSelection])) (by simp)⟩

open Classical in
/-- A selection function on three worlds, each possible only relative to itself, that selects an
inaccessible world: `1` at `0` and `2` at `1`, for antecedents false at the base world. -/
noncomputable def inaccessibleSelection (w : Fin 3) (A : Set (Fin 3)) : Set (Fin 3) :=
  if w ∈ A then {w} else A ∩ {v | v = w + 1 ∧ w ≠ 2}

theorem inaccessibleSelection_subset_iff {w : Fin 3} {A B : Set (Fin 3)} :
    inaccessibleSelection w A ⊆ B ↔
      (w ∈ A → w ∈ B) ∧ (w ∉ A → w ≠ 2 → w + 1 ∈ A → w + 1 ∈ B) := by
  unfold inaccessibleSelection
  split_ifs with h
  · simp [h]
  · simp only [h, Set.subset_def, Set.mem_inter_iff, Set.mem_ofPred_eq, false_imp_iff,
      not_false_eq_true, forall_const, true_and]
    exact ⟨fun h' hw hA ↦ h' _ ⟨hA, rfl, hw⟩, fun h' x ⟨hx, hxw, hw⟩ ↦ hxw ▸ h' hw (hxw ▸ hx)⟩

theorem isSelectionFunction_inaccessibleSelection :
    IsSelectionFunction (fun w ↦ {w}) inaccessibleSelection where
  refl _ := rfl
  subsingleton w A := by
    unfold inaccessibleSelection; split_ifs
    · exact Set.subsingleton_singleton
    · exact Set.subsingleton_singleton.anti fun v hv ↦ hv.2.1
  subset w A := by
    unfold inaccessibleSelection; split_ifs with h
    exacts [Set.singleton_subset_iff.2 h, Set.inter_subset_left]
  absurdity w A h := by
    by_cases hw : w ∈ A
    · simp [inaccessibleSelection, hw] at h
    · simpa using hw
  centering w A h := by simp [inaccessibleSelection, h]
  cso w A B h₁ h₂ := by
    unfold inaccessibleSelection at *
    by_cases hA : w ∈ A <;> by_cases hB : w ∈ B <;> simp only [hA, hB, ite_true, ite_false]
      at h₁ h₂ ⊢
    · exact absurd (h₂ rfl) hB
    · exact absurd (h₁ rfl) hA
    · exact subset_antisymm (Set.subset_inter h₂ Set.inter_subset_right)
        (Set.subset_inter h₁ Set.inter_subset_right)

/-- Without Accessibility, `□A ⊃ □□A` can fail over a transitive relation of relative
possibility. -/
theorem exists_not_box_imp_box_box :
    ∃ (R : Fin 3 → Set (Fin 3)) (D : Fin 3 → Set (Fin 3) → Set (Fin 3)),
      IsSelectionFunction R D ∧ (∀ w, R w = {w}) ∧
        ((atom () : Formula Unit).box.imp (atom ()).box.box).eval D (fun _ ↦ {v | v ≠ 2}) ≠
          Set.univ := by
  refine ⟨_, _, isSelectionFunction_inaccessibleSelection, fun _ ↦ rfl, fun h ↦ ?_⟩
  have := Set.eq_univ_iff_forall.1 h 0
  revert this
  simp only [mem_eval_imp, box, mem_eval_corner, eval_atom, eval_neg,
    inaccessibleSelection_subset_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
  simp

end Mandelkern2018
