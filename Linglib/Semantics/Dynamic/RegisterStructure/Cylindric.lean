module

public import Linglib.Semantics.Dynamic.RegisterStructure.Basic
public import Linglib.Logic.CylindricAlgebra
public import Mathlib.Algebra.Group.End

/-!
# The cylindric algebra of a register structure

The conditions over a register structure form a cylindric algebra in the sense of Henkin, Monk and
Tarski. Cylindrification along `r` holds at the states some update of `r` takes into the
condition, `cyl r C = {i | ∃ e, extend i r e ∈ C}`, and the diagonal of `r` and `r'` holds where
the two registers have the same value. At `V → E` this is the cylindric set algebra.

An update acts on conditions by its weakest precondition: `wp D t` is the set of states from which
`D` can reach a state of `t`. The weakest precondition is an injective monoid homomorphism from
updates under sequencing to the endomorphisms of the condition algebra. It sends the test of `C`
to intersection with `C` and random assignment along `r` to cylindrification along `r`, which is
Muskens's weakest precondition calculus for boxes. Through it, facts about updates are facts of the
cylindric algebra. A test commutes with `[r]` exactly when `r` lies outside the dimension set of its
condition, which follows from the cylindric axiom `cyl r (cyl r x ⊓ y) = cyl r x ⊓ cyl r y`. Two
boxes in sequence are one box over the union of their registers when the registers of the second
lie outside the dimension set of the first's condition (Muskens's merging lemma).

## Main definitions

* `RegisterStructure.cylindricAlgebra`: the cylindric algebra of conditions.
* `Update.wp`: the weakest precondition, `Update S →* Function.End (Set S)`.

## Main results

* `Update.wp_injective`: an update is determined by its weakest preconditions.
* `Update.wp_randomAssign`: the weakest precondition of `[r]` is cylindrification along `r`.
* `Update.commute_test_randomAssign_iff`: a test commutes with `[r]` exactly when `r` is outside
  the dimension set of its condition.
* `Update.box_comp_box`: the merging lemma.

## Implementation notes

The weakest precondition concerns updates alone, but it is defined here rather than beside the
update monoid: its codomain `Function.End` comes with mathlib's group endomorphisms and their
product instances, which the many files built on the update monoid have no use for.

## References

* [henkin-monk-tarski-1971]
* [muskens-1996]
* [groenendijk-stokhof-1991]
-/

@[expose] public section

namespace DynamicSemantics

namespace RegisterStructure

variable {R S E : Type*} [RegisterStructure R S E] {r r' : R} {i : S} {C : Set S}

/-- The conditions over a register structure form a cylindric algebra. Cylindrification along
`r` holds where some update of `r` satisfies the condition, and the diagonal of `r` and `r'`
holds where the two registers have the same value. -/
instance cylindricAlgebra : CylindricAlgebra R (Set S) where
  cyl r C := {i | ∃ e, extend i r e ∈ C}
  diag r r' := {i | val r i = val r' i}
  cyl_bot r := by ext; simp
  le_cyl r C i hi := ⟨val r i, by rwa [extend_eq_self]⟩
  cyl_inf_cyl r C D := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, extend_idem]
    exact ⟨fun ⟨e, h, e', h'⟩ ↦ ⟨⟨e, h⟩, e', h'⟩, fun ⟨⟨e, h⟩, e', h'⟩ ↦ ⟨e, h, e', h'⟩⟩
  cyl_comm r r' C := by
    ext i
    obtain rfl | h := eq_or_ne r r'
    · rfl
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨e, e', h'⟩ ↦ ⟨e', e, by rwa [← extend_comm i h]⟩,
      fun ⟨e', e, h'⟩ ↦ ⟨e, e', by rwa [extend_comm i h]⟩⟩
  diag_self r := by ext; simp
  cyl_diag_inf_diag {r r' r''} h h' := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
      val_extend_of_ne _ _ _ _ (Ne.symm h), val_extend_of_ne _ _ _ _ (Ne.symm h'), val_extend_self]
    exact ⟨fun ⟨_, h₁, h₂⟩ ↦ h₁.trans h₂, fun h ↦ ⟨_, rfl, h⟩⟩
  disjoint_cyl_diag_inf {r r'} h C := by
    rw [Set.disjoint_iff]
    rintro i ⟨⟨e, h₁, hC⟩, e', h₁', hC'⟩
    simp only [Set.mem_ofPred_eq, val_extend_self, val_extend_of_ne _ _ _ _ (Ne.symm h)] at h₁ h₁'
    subst h₁ h₁'
    exact hC' hC

/-- At the canonical register structure the condition algebra is the cylindric set algebra,
reducibly. -/
example {V E : Type*} [DecidableEq V] :
    (cylindricAlgebra : CylindricAlgebra V (Set (V → E))) = CylindricAlgebra.instSetPi := by
  with_reducible_and_instances rfl

open CylindricAlgebra

@[simp] theorem mem_cyl : i ∈ cyl r C ↔ ∃ e, extend i r e ∈ C := Iff.rfl

@[simp] theorem mem_diag : i ∈ (diag r r' : Set S) ↔ val r i = val r' i := Iff.rfl

theorem notMem_dimSet_iff : r ∉ dimSet C ↔ ∀ i e, extend i r e ∈ C ↔ i ∈ C := by
  rw [notMem_dimSet]
  refine ⟨fun h i e ↦ ⟨fun hC ↦ h ▸ ⟨e, hC⟩, fun hi ↦ h ▸ ⟨val r i, ?_⟩⟩, fun h ↦ ?_⟩
  · rwa [extend_idem, extend_eq_self]
  · ext i
    exact ⟨fun ⟨e, he⟩ ↦ (h i e).1 he, fun hi ↦ ⟨val r i, by rwa [extend_eq_self]⟩⟩

/-- A condition read off a function of the state that no update outside `s` changes has its
dimension set inside `s`, as `CylindricAlgebra.dimSet_subset_of_dependsOn` says of predicates on
assignments. -/
theorem dimSet_preimage_subset {α : Type*} {s : Set R} (f : S → α)
    (hf : ∀ r ∉ s, ∀ i e, f (extend i r e) = f i) (P : Set α) : dimSet (f ⁻¹' P) ⊆ s :=
  fun r hr ↦ by_contra fun hrs ↦ (notMem_dimSet_iff.2 fun i e ↦ by
    simp only [Set.mem_preimage, hf r hrs]) hr

theorem dimSet_preimage_val_subset (u : R) (P : Set E) : dimSet (val u ⁻¹' P : Set S) ⊆ {u} :=
  dimSet_preimage_subset _ (fun _ hr _ _ ↦ val_extend_of_ne _ _ _ _ fun h ↦ hr (h ▸ rfl)) P

end RegisterStructure

namespace Update

open SetRel RegisterStructure CylindricAlgebra

/-! ### The weakest precondition -/

section WeakestPrecondition

variable {S : Type*}

/-- The weakest precondition of an update with respect to a condition `t` is the set of states
from which the update can reach a state of `t` ([muskens-1996]'s `wp`). It turns sequencing into
composition. -/
def wp : Update S →* Function.End (Set S) where
  toFun D := D.preimage
  map_one' := funext preimage_id
  map_mul' D₁ D₂ := funext (preimage_comp D₁ D₂)

@[simp] theorem wp_apply (D : Update S) (t : Set S) : wp D t = D.preimage t := rfl

/-- An update is determined by its weakest preconditions. -/
theorem wp_injective : Function.Injective (wp : Update S → Function.End (Set S)) := by
  intro D₁ D₂ h
  ext ⟨i, j⟩
  simpa using Set.ext_iff.1 (congrFun h {j}) i

theorem wp_test (C : Condition S) : wp (test C) = (C ∩ ·) :=
  funext (preimage_test C)

end WeakestPrecondition

variable {R S E : Type*} [RegisterStructure R S E] {r : R} {C : Condition S}

/-- The weakest precondition of a random assignment is cylindrification. -/
theorem preimage_randomAssign (r : R) (t : Condition S) :
    (randomAssign r).preimage t = cyl r t := by
  ext i
  exact ⟨fun ⟨_, hj, e, he⟩ ↦ ⟨e, he ▸ hj⟩, fun ⟨e, he⟩ ↦ ⟨_, he, e, rfl⟩⟩

theorem wp_randomAssign (r : R) : wp (randomAssign r : Update S) = (cyl r : Set S → Set S) :=
  funext (preimage_randomAssign r)

/-- A reset followed by an update is true where the cylindrification of the update's truth set
is: the existential quantifier of [groenendijk-stokhof-1991]. -/
theorem dom_randomAssign_comp (D : Update S) : (randomAssign r ○ D).dom = cyl r D.dom := by
  rw [dom_comp, preimage_randomAssign]

/-- A test commutes with a random assignment exactly when the register is outside the dimension
set of its condition. -/
theorem commute_test_randomAssign_iff : Commute (test C) (randomAssign r) ↔ r ∉ dimSet C := by
  rw [notMem_dimSet, Commute, SemiconjBy, ← wp_injective.eq_iff, map_mul, map_mul, wp_test,
    wp_randomAssign]
  refine ⟨fun h ↦ ?_, fun h ↦ funext fun t ↦ ?_⟩
  · have : C ∩ cyl r Set.univ = cyl r (C ∩ Set.univ) := congrFun h Set.univ
    rw [show cyl r (Set.univ : Set S) = Set.univ from cyl_top, Set.inter_univ] at this
    exact this.symm
  · change C ∩ cyl r t = cyl r (C ∩ t)
    rw [← h]
    exact (cyl_cyl_inf r C t).symm

theorem commute_box_randomAssign (s : Finset R) (h : r ∉ dimSet C) :
    Commute (box s C) (randomAssign r) :=
  .mul_left (Finset.noncommProd_commute _ _ _ _ fun r' _ ↦ commute_randomAssign r r').symm
    (commute_test_randomAssign_iff.2 h)

/-- Two boxes in sequence are one box, provided no register of the second is in the dimension
set of the first's condition (the Merging Lemma of [muskens-1996]). -/
theorem box_comp_box [DecidableEq R] {s t : Finset R} {C' : Condition S}
    (h : Disjoint (t : Set R) (dimSet C)) : box s C ○ box t C' = box (s ∪ t) (C ∩ C') := by
  induction t using Finset.induction_on generalizing s with
  | empty => simp [box, ← test_comp_test, ← mul_def, mul_assoc]
  | insert r t hr ih =>
    rw [Finset.coe_insert, Set.disjoint_insert_left] at h
    rw [box_insert, Finset.union_insert, box_insert, ← ih h.2, ← mul_def, ← mul_def, ← mul_def,
      ← mul_assoc, (commute_box_randomAssign s h.1).eq, mul_assoc]
    rfl

end Update

end DynamicSemantics
