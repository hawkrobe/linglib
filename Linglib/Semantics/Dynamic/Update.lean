module

public import Linglib.Core.Relation.SetRel
public import Linglib.Core.Data.Set.Functor
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Order.Minimal
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Use

/-!
# Updates

A dynamic meaning says how a sentence changes the state it is interpreted in. As a **relation** it
pairs each input with its possible outputs, as a program relates machine states; dynamic predicate
logic gives a formula such a relation between assignments.

## Main definitions

* `Update S`, `Condition S`: relations on states, sets of states.
* `Update.test`: the test of a condition.
* `Update.IsTest`: updates that never change the state.
* `Update.Fixes f D`: no transition of `D` changes the value of `f`.
* `Update.maxBy`: the outputs of an update at which a valuation is locally maximal.
* `Update.cumul`: the cumulative lift of an update to plural states, `Set.LiftRel` of its
  relation.

## Main results

* `Update S` is a `MonoidWithZero` under sequencing (scoped); tests are its subidentities, by
  definition.
* `Update.dom_test`, `Update.preimage_test`, `Update.core_test`, `Update.test_comp_test`: the
  calculus of tests.
* `Update.IsTest.eq_test_dom`: a test is the test of its truth condition.

## Implementation notes

An update is a mathlib relation on states. Sequencing is composition of relations, truth at a state
is membership in the domain, and the strongest postcondition, the weakest precondition and its dual
are the image, the preimage and the core (`SetRel.image`, `SetRel.preimage`, `SetRel.core`). What is
added here is the tests.

The monoid instance is scoped, since an update abbreviates a set of pairs. Sequencing distributes
over arbitrary unions by mathlib's `SetRel.comp_sUnion` and `SetRel.sUnion_comp`, and the image is
left adjoint to the core by `SetRel.image_core_gc`.

The antidomain and the static connectives built from it are in `Antidomain.lean`, and meanings as
functions on whole information states in `ContextChange.lean`.

## References

* [J. Groenendijk and M. Stokhof, *Dynamic Predicate Logic*][groenendijk-stokhof-1991]
* [H. Kamp and U. Reyle, *From Discourse to Logic*][kamp-reyle-1993]
* [R. Muskens, *Combining Montague Semantics and Discourse Representation*][muskens-1996]
* [A. Brasoveanu, *Decomposing Modal Quantification*][brasoveanu-2010]
* [S. Beck and U. Sauerland, *Cumulation Is Needed: A Reply to Winter (2000)*][beck-sauerland-2000]
-/

@[expose] public section

namespace DynamicSemantics

open SetRel

/-!
## Updates as relations

A relation between states says, of each input, which outputs the sentence can lead to. It may offer
several, as an existential quantifier does when it resets a variable, or none, where the sentence
fails. The sentence is true at a state when it has an output there.
-/

/-- An **update** is a relation between states, which relates each input state to its possible
outputs. It is one of the two forms a dynamic meaning takes. -/
abbrev Update (S : Type*) := SetRel S S

/-- A **condition** is a property of single states. Its test makes it an update. -/
abbrev Condition (S : Type*) := Set S

namespace Update

variable {S : Type*} {C C₁ C₂ t : Condition S} {D D₁ D₂ : Update S} {i j : S}

/-!
### The connectives

A condition is a property of states. Its test is the update that lets a state through unchanged when
the condition holds and has no output otherwise. Static meanings enter the dynamic system as tests.
-/

/-- The **test** of a condition lets a state through unchanged if the state satisfies the condition,
and has no output otherwise. -/
def test (C : Condition S) : Update S := {(a, b) | a = b ∧ b ∈ C}

@[simp] theorem mem_test : i ~[test C] j ↔ i = j ∧ j ∈ C := Iff.rfl

theorem mem_comp_test : i ~[D ○ test C] j ↔ i ~[D] j ∧ j ∈ C :=
  ⟨fun ⟨_, h, rfl, hC⟩ ↦ ⟨h, hC⟩, fun ⟨h, hC⟩ ↦ ⟨j, h, rfl, hC⟩⟩

theorem mem_test_comp : i ~[test C ○ D] j ↔ i ∈ C ∧ i ~[D] j :=
  ⟨fun ⟨_, ⟨rfl, hC⟩, h⟩ ↦ ⟨hC, h⟩, fun ⟨hC, h⟩ ↦ ⟨i, ⟨rfl, hC⟩, h⟩⟩

theorem mem_test_iff_left : i ~[test C] j ↔ i = j ∧ i ∈ C :=
  ⟨by rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩, by rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩⟩

/-!
### The update monoid

Updates are sequenced by composition: the second starts from an output of the first. The update that
changes nothing is the unit, and the update with no outputs absorbs whatever it is sequenced with.
-/

/-- Updates form a monoid under sequencing, with the update that changes nothing as unit and the
update with no outputs as zero. -/
scoped instance : MonoidWithZero (Update S) where
  mul := comp
  one := .id
  zero := ∅
  mul_assoc := comp_assoc
  one_mul := id_comp
  mul_one := comp_id
  zero_mul := empty_comp
  mul_zero := comp_empty

theorem mul_def (D₁ D₂ : Update S) : D₁ * D₂ = D₁ ○ D₂ := rfl

theorem one_def : (1 : Update S) = .id := rfl

theorem zero_def : (0 : Update S) = ∅ := rfl

/-!
### Tests

An update that never changes the state is a test, in Groenendijk and Stokhof's sense. A test carries
no more than a condition, the set of states it lets through, and testing two conditions in turn
tests both at once.
-/

/-- A test has an output at exactly the states that satisfy its condition. -/
@[simp] theorem dom_test (C : Condition S) : (test C).dom = C := by ext; simp

@[simp] theorem cod_test (C : Condition S) : (test C).cod = C := by ext; simp

theorem test_injective : Function.Injective (test : Condition S → Update S) :=
  Function.LeftInverse.injective dom_test

@[simp] theorem test_inj : test C₁ = test C₂ ↔ C₁ = C₂ := test_injective.eq_iff

@[simp] theorem test_univ : test (Set.univ : Condition S) = .id := by ext ⟨i, j⟩; simp

/-- Testing two conditions in turn tests their conjunction. -/
@[simp] theorem test_comp_test (C₁ C₂ : Condition S) : test C₁ ○ test C₂ = test (C₁ ∩ C₂) := by
  ext ⟨i, j⟩; simp only [mem_comp, mem_test]; grind

/-- A sequence of tests tests the conjunction of their conditions. -/
theorem prod_map_test {α : Type*} (C : α → Condition S) (l : List α) :
    (l.map fun a ↦ test (C a)).prod = test (⋂ a ∈ l, C a) := by
  induction l with
  | nil => simp [one_def]
  | cons a l ih => simp [ih, mul_def, Set.iInter_or, Set.iInter_inter_distrib]

@[simp] theorem test_empty : test (∅ : Condition S) = ∅ := by ext ⟨i, j⟩; simp

theorem test_union (C₁ C₂ : Condition S) : test (C₁ ∪ C₂) = test C₁ ∪ test C₂ := by
  ext ⟨i, j⟩; simp only [mem_test, Set.mem_union]; grind

/-- Testing that an update has an output before running it changes nothing. -/
@[simp] theorem test_dom_comp (D : Update S) : test D.dom ○ D = D := by
  ext ⟨i, j⟩
  exact ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ ↦ h, fun h ↦ ⟨i, ⟨rfl, j, h⟩, h⟩⟩

@[simp] theorem image_test (C σ : Set S) : (test C).image σ = σ ∩ C := by
  ext; simp only [mem_image, mem_test]; grind

/-- The states from which a test can reach a given set of states are the members of the set that
satisfy its condition. -/
@[simp] theorem preimage_test (C t : Condition S) : (test C).preimage t = C ∩ t := by
  ext; simp only [mem_preimage, mem_test]; grind

@[simp] theorem core_test (C t : Condition S) : (test C).core t = Cᶜ ∪ t := by
  ext; simp only [mem_core, mem_test]; grind

/-- An update is a **test** if it never changes the state, that is, if each of its outputs is the
input itself ([groenendijk-stokhof-1991], Definition 11). -/
def IsTest (D : Update S) : Prop := D ⊆ .id

theorem IsTest.eq (h : IsTest D) (hij : i ~[D] j) : i = j := h hij

theorem isTest_test (C : Condition S) : IsTest (test C) := fun _ h ↦ h.1

theorem IsTest.comp (h₁ : IsTest D₁) (h₂ : IsTest D₂) : IsTest (D₁ ○ D₂) := by
  rintro ⟨_, _⟩ ⟨_, a, b⟩
  exact (h₁ a).trans (h₂ b)

/-- An update that never changes the state is the test of the condition that it has an output. This
is the remark after [groenendijk-stokhof-1991]'s Definition 11 that a test is true at an assignment
exactly when it relates the assignment to itself. -/
theorem IsTest.eq_test_dom (h : IsTest D) : D = test D.dom := by
  ext ⟨i, j⟩
  constructor
  · intro hij
    obtain rfl := h.eq hij
    exact ⟨rfl, i, hij⟩
  · rintro ⟨rfl, k, hk⟩
    obtain rfl := h.eq hk
    exact hk

theorem IsTest.cod_eq_dom (h : IsTest D) : D.cod = D.dom := by
  rw [h.eq_test_dom, cod_test, dom_test]

theorem dom_comp (D₁ D₂ : Update S) : (D₁ ○ D₂).dom = D₁.preimage D₂.dom := by
  rw [← preimage_univ_right, preimage_comp, preimage_univ_right]

theorem dom_comp_test (D : Update S) (C : Condition S) : (D ○ test C).dom = D.preimage C := by
  rw [dom_comp, dom_test]

/-!
### Frame conditions

An update fixes a function of the state when no transition changes its value, so that the update
is contained in the kernel of the function.
-/

/-- An update `D` **fixes** `f` if `f i = f j` whenever `i ~[D] j`. -/
def Fixes {α : Type*} (f : S → α) (D : Update S) : Prop :=
  ∀ ⦃i j⦄, i ~[D] j → f i = f j

theorem Fixes.comp {α : Type*} {f : S → α} (h₁ : Fixes f D₁) (h₂ : Fixes f D₂) :
    Fixes f (D₁ ○ D₂) :=
  fun _ _ ⟨_, hk, hj⟩ ↦ (h₁ hk).trans (h₂ hj)

theorem fixes_id {α : Type*} (f : S → α) : Fixes f (SetRel.id : Update S) :=
  fun _ _ h ↦ SetRel.mem_id.mp h ▸ rfl

theorem fixes_test {α : Type*} (f : S → α) (C : Condition S) : Fixes f (test C) :=
  fun _ _ h ↦ h.1 ▸ rfl

/-- An update fixes a family of functions exactly when it fixes each of them. -/
theorem fixes_pi_iff {ι α : Type*} {f : ι → S → α} :
    Fixes (fun i k ↦ f k i) D ↔ ∀ k, Fixes (f k) D :=
  ⟨fun h k _ _ hij ↦ congrFun (h hij) k, fun h _ _ hij ↦ funext fun k ↦ h k hij⟩

/-!
### Maximization

Maximization keeps, among the outputs of an update from a given input, those at which a valuation is
maximal. There may be several.
-/

/-- **Maximization** under a valuation keeps the outputs of an update at which the valuation is
maximal among the outputs from the same input. A nondeterministic update may have several such
outputs. -/
def maxBy {α : Type*} [LE α] (f : S → α) (D : Update S) : Update S :=
  {(i, j) | MaximalFor (i ~[D] ·) f j}

theorem mem_maxBy {α : Type*} [LE α] {f : S → α} :
    i ~[maxBy f D] j ↔ MaximalFor (i ~[D] ·) f j :=
  Iff.rfl

theorem mem_maxBy_iff_forall_gt {α : Type*} [Preorder α] {f : S → α} :
    i ~[maxBy f D] j ↔ i ~[D] j ∧ ∀ ⦃k⦄, f j < f k → ¬i ~[D] k :=
  and_congr_right fun _ ↦ ⟨fun h _ hlt hk ↦ hlt.not_ge (h hk hlt.le),
    fun h _ hk hle ↦ not_lt_iff_le_imp_ge.1 (fun hlt ↦ h hlt hk) hle⟩

theorem maxBy_subset {α : Type*} [LE α] (f : S → α) (D : Update S) : maxBy f D ⊆ D :=
  fun _ h ↦ h.1

theorem Fixes.maxBy {α β : Type*} [LE β] {f : S → α} {g : S → β} (h : Fixes f D) :
    Fixes f (maxBy g D) :=
  fun _ _ hD ↦ h hD.1

/-- Maximization under a valuation that the update fixes keeps every output. -/
theorem maxBy_eq_self {α : Type*} [Preorder α] {f : S → α} (h : Fixes f D) : maxBy f D = D := by
  ext ⟨i, j⟩
  refine ⟨And.left, fun hD ↦ ⟨hD, fun k hk _ ↦ ?_⟩⟩
  rw [← h hD, ← h hk]

/-!
### The plural lift

A plural state is a set of states, its rows. An update of single states lifts to plural states
cumulatively.
-/

variable {I J : Set S}

/-- The **cumulative lift** of an update relates two plural states when every row of the input has a
successor under the update among the rows of the output, and every row of the output a predecessor
among the rows of the input. It is Brasoveanu's lift ([brasoveanu-2010] (18)), and cumulation in the
sense of [beck-sauerland-2000]. -/
def cumul (D : Update S) : Update (Set S) := {(I, J) | Set.LiftRel (· ~[D] ·) I J}

theorem mem_cumul : I ~[cumul D] J ↔ Set.LiftRel (· ~[D] ·) I J := Iff.rfl

theorem cumul_id : cumul (SetRel.id : Update S) = SetRel.id := by
  ext ⟨I, J⟩
  exact Set.liftRel_eq

theorem cumul_comp (D₁ D₂ : Update S) : cumul (D₁ ○ D₂) = cumul D₁ ○ cumul D₂ := by
  ext ⟨I, J⟩
  exact Set.liftRel_comp

theorem cumul_mono (h : D₁ ⊆ D₂) : cumul D₁ ⊆ cumul D₂ :=
  fun _ hp ↦ Set.LiftRel.imp (fun hD ↦ h hD) hp

/-- The cumulative lift of a test is the test that every row of the plural state satisfies the
condition ([brasoveanu-2010] (22)). -/
theorem cumul_test (C : Condition S) : cumul (test C) = test {I | I ⊆ C} := by
  ext ⟨I, J⟩
  simp only [cumul, Set.LiftRel, test, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hIJ : I ⊆ J := fun i hi ↦ by obtain ⟨j, hj, rfl, -⟩ := h₁ i hi; exact hj
    have hJI : J ⊆ I := fun j hj ↦ by obtain ⟨i, hi, rfl, -⟩ := h₂ j hj; exact hi
    refine ⟨Set.Subset.antisymm hIJ hJI, fun i hi ↦ ?_⟩
    obtain ⟨j, -, rfl, hC⟩ := h₁ i (hJI hi)
    exact hC
  · rintro ⟨rfl, hC⟩
    exact ⟨fun i hi ↦ ⟨i, hi, rfl, hC hi⟩, fun j hj ↦ ⟨j, hj, rfl, hC hj⟩⟩

/-- The cumulative lift of an update that fixes `f` fixes the image of a plural state under `f`. -/
theorem Fixes.cumul {α : Type*} {f : S → α} (h : Fixes f D) : Fixes (f '' ·) (cumul D) :=
  fun _ _ hIJ ↦ Set.liftRel_iff_image_eq.1 (hIJ.imp fun hij ↦ h hij)

end Update

end DynamicSemantics
