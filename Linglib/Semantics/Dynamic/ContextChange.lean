module

public import Linglib.Semantics.Dynamic.Update
import Linglib.Core.Data.Set.Lattice.Order
import Linglib.Core.Order.BooleanAlgebra

/-!
# Context change potentials

A **context change potential** is a function on whole information states, as in Veltman's update
semantics. A relation acts on a state point by point, so every relation gives a context change
potential, and the ones that arise this way are those that treat each point separately. One that
inspects the state as a whole, as *might* does, need not be among them.

## Main definitions

* `CCP.guard`, `CCP.might`, `CCP.must`, `CCP.negTest`: whole-state tests.
* `CCP.IsEliminative`, `CCP.IsTest`, `CCP.IsDistributive`, `CCP.IsClassical`: the classification of
  transformers.
* `CCP.up`, `CCP.down`: the content–update coercions.
* `CCP.lower`: the inverse of `SetRel.image` on distributive transformers.

## Main results

* `CCP.IsTest.eq_guard`: a test is a guard of its acceptance condition.
* `Update.lower_image`, `CCP.image_lower`: the image and `lower` are mutually inverse on
  distributive transformers.
* `CCP.isClassical_iff_up_down_eq`, `CCP.exists_eq_image_test_iff`: the classical transformers are
  exactly the static ones, `up` of their own content and the
  images of tests; `CCP.might_not_isDistributive` separates.
* `CCP.isClassical_iff_isEliminative_and_map_union`: an eliminative transformer is classical once
  it preserves binary unions.
* `Update.isEliminative_image_iff`: the image of an update is eliminative exactly when the update
  is a test.

## Implementation notes

The whole-state test of failure (`CCP.negTest`) is not negation by set difference (`CCP.neg`); the
repairs and comparisons particular to a framework are in the studies. Groenendijk and Stokhof's
entailment notions are in `Studies/GroenendijkStokhof1991.lean`. Acceptance and the consequence
relations of dynamic meanings are in `Consequence.lean`, and the monadic reading of the pair is in
`Collapse.lean`.

## References

* [I. Heim, *The Semantics of Definite and Indefinite Noun Phrases*][heim-1982]
* [I. Heim, *On the Projection Problem for Presuppositions*][heim-1983]
* [J. Groenendijk and M. Stokhof, *Two Theories of Dynamic Semantics*][groenendijk-stokhof-1990]
* [F. Veltman, *Defaults in Update Semantics*][veltman-1996]
* [R. Muskens, J. van Benthem, and A. Visser, *Dynamics*][muskens-van-benthem-visser-2011]
* [J. van Benthem, *Essays in Logical Semantics*][van-benthem-1986]
* [D. Rothschild and S. Yalcin, *Three Notions of Dynamicness in Language*][rothschild-yalcin-2016]
* [A. Gillies, *On Groenendijk and Stokhof's "Dynamic Predicate Logic"*][gillies-2022]
-/

@[expose] public section

namespace DynamicSemantics

open SetRel

/-!
## Updates as functions on states

A context change potential takes a whole information state and returns one. It can look at the state
as a whole, which a relation on points cannot: whether a possibility survives may depend on which
others are present.
-/

/-- A **context change potential** is a function from information states to information states. -/
abbrev CCP (S : Type*) := Set S → Set S

namespace CCP

variable {S : Type*} {u v : CCP S}

/-- The **sequence** of two context change potentials applies the second to the result of the
first. -/
def seq (u v : CCP S) : CCP S := fun s ↦ v (u s)

/-- Context change potentials form a monoid under sequencing. -/
scoped instance : Monoid (CCP S) where
  mul := seq
  one := id
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- Dynamic **negation** returns the possibilities of a state that the negated update removes, that
is, the state minus its update ([heim-1982]; [veltman-1996]). -/
def neg (φ : CCP S) : CCP S := fun s ↦ s \ φ s

/-!
### Whole-state tests

A guard checks a property of the whole state, and returns either the state unchanged or the empty
state. Veltman's *might* and *must* are guards: *might* asks that an update leave something of the
state, *must* that it change nothing.
-/

/-- The **guard** of a property of whole states returns a state unchanged if it has the property,
and the empty state otherwise. -/
def guard (C : Set S → Prop) : CCP S := fun s ↦ { p ∈ s | C s }

@[simp] theorem guard_pos {C : Set S → Prop} {s} (h : C s) : guard C s = s :=
  Set.ext fun _ ↦ and_iff_left h

@[simp] theorem guard_neg {C : Set S → Prop} {s} (h : ¬C s) : guard C s = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hp ↦ h hp.2

@[simp] theorem mem_guard {C : Set S → Prop} {s : Set S} {p : S} :
    p ∈ guard C s ↔ p ∈ s ∧ C s := Iff.rfl

/-- The **negative test** of an update returns a state unchanged if the update leaves nothing of it,
and the empty state otherwise. It tests the state as a whole, and so differs from negation by set
difference. -/
def negTest (φ : CCP S) : CCP S := guard (fun s ↦ ¬ (φ s).Nonempty)

/-- **Might**, applied to an update, returns a state unchanged if the update leaves something of it,
and the empty state otherwise ([veltman-1996]). -/
def might (φ : CCP S) : CCP S := guard (fun s ↦ (φ s).Nonempty)

/-- **Must**, applied to an update, returns a state unchanged if the update does not change it, and
the empty state otherwise ([veltman-1996]). -/
def must (φ : CCP S) : CCP S := guard (fun s ↦ φ s = s)

/-!
### Classification

Three properties sort context change potentials. An eliminative one never adds possibilities, and a
test returns its input or the empty state. A distributive one treats each possibility separately.
-/

/-- A context change potential is **eliminative** if it never adds possibilities. -/
def IsEliminative (u : CCP S) : Prop := u ≤ id

theorem isEliminative_id : IsEliminative (id : CCP S) := le_rfl

theorem IsEliminative.seq (hu : IsEliminative u) (hv : IsEliminative v) :
    IsEliminative (u.seq v) :=
  fun s ↦ (hv (u s)).trans (hu s)

/-- A context change potential is a **test** if it returns either its input or the empty state, as
Veltman's tests do ([veltman-1996]). -/
def IsTest (u : CCP S) : Prop := ∀ s, u s = s ∨ u s = ∅

theorem IsTest.isEliminative (h : IsTest u) : IsEliminative u :=
  fun s p hp ↦ (h s).elim (· ▸ hp) (fun hemp ↦ (Set.notMem_empty p (hemp ▸ hp)).elim)

theorem guard_isTest (C : Set S → Prop) : IsTest (guard C) :=
  fun s ↦ (Classical.em (C s)).elim (fun h ↦ .inl (guard_pos h)) (fun h ↦ .inr (guard_neg h))

/-- A test is the guard of the property that a state has when the test returns it unchanged. -/
theorem IsTest.eq_guard (h : IsTest u) : u = guard fun s ↦ u s = s :=
  funext fun s ↦ Set.ext fun p ↦
    ⟨fun hp ↦ (h s).elim (fun hs ↦ ⟨hs ▸ hp, hs⟩)
      (fun h₀ ↦ absurd (h₀ ▸ hp) (Set.notMem_empty p)),
     fun ⟨hp, hs⟩ ↦ hs.symm ▸ hp⟩

theorem isTest_iff_exists_guard : IsTest u ↔ ∃ C, u = guard C :=
  ⟨fun h ↦ ⟨_, h.eq_guard⟩, fun ⟨C, hC⟩ ↦ hC ▸ guard_isTest C⟩

/-- A context change potential is **distributive** if its result on a state is the union of its
results on the points of the state, each taken alone. -/
def IsDistributive (φ : CCP S) : Prop :=
  ∀ s, φ s = {p | ∃ i ∈ s, p ∈ φ {i}}

/-- A context change potential is distributive exactly when it preserves arbitrary unions of
states. -/
theorem isDistributive_iff_map_sSup (φ : CCP S) :
    CCP.IsDistributive φ ↔ ∀ T : Set (Set S), φ (sSup T) = sSup (φ '' T) := by
  have h : ∀ s : Set S, {p | ∃ i ∈ s, p ∈ φ {i}} = ⨆ i ∈ s, φ {i} := fun s ↦ by ext; simp
  simp only [CCP.IsDistributive, h, sSup_image]
  exact Set.forall_map_sSup_iff.symm

/-!
### The classical fragment

A content, a set of points, updates a state by intersection. In the other direction an update has a
content, the points it does not reject when each is taken as a state on its own. An update is
classical when it is eliminative and distributive.
-/

/-- The **update of a content**, a set of points, intersects a state with the content. -/
def up (c : Set S) : CCP S := fun s ↦ s ∩ c

/-- The **content** of a context change potential is the set of points it does not reject when each
is taken as a state on its own. -/
def down (u : CCP S) : Set S := {i | (u {i}).Nonempty}

@[simp] theorem down_up (c : Set S) : down (up c) = c :=
  Set.ext fun _ ↦ Set.singleton_inter_nonempty

theorem IsEliminative.down_eq (he : IsEliminative u) : down u = {i | u {i} = {i}} :=
  Set.ext fun i ↦ show (u {i}).Nonempty ↔ u {i} = {i} from
    ⟨fun h ↦ h.subset_singleton_iff.mp (he {i}), fun h ↦ (Set.singleton_nonempty i).mono h.ge⟩

/-- A context change potential is **classical** if it is eliminative and distributive. -/
def IsClassical (u : CCP S) : Prop := IsEliminative u ∧ IsDistributive u

theorem monotone_up (c : Set S) : Monotone (up c) :=
  fun _ _ h ↦ Set.inter_subset_inter_left _ h

theorem isClassical_up (c : Set S) : IsClassical (up c) :=
  ⟨fun _ ↦ Set.inter_subset_left,
   fun _ ↦ Set.ext fun p ↦
     ⟨fun ⟨hp, hc⟩ ↦ ⟨p, hp, rfl, hc⟩, fun ⟨_, hi, hpi, hc⟩ ↦ ⟨hpi ▸ hi, hc⟩⟩⟩

/-- *Might* is not distributive in general. A point can pass as part of a larger state and yet be
rejected when it is taken alone. -/
theorem might_not_isDistributive :
    ∃ (S : Type) (φ : CCP S), ¬IsDistributive (might φ) := by
  refine ⟨Bool, (fun s ↦ {p ∈ s | p = true}), fun hD ↦ ?_⟩
  have hfalse :
      false ∈ might (fun s : Set Bool ↦ {p ∈ s | p = true}) {true, false} :=
    ⟨Or.inr rfl, true, Or.inl rfl, rfl⟩
  rw [hD] at hfalse
  obtain ⟨i, hi, hmem⟩ := hfalse
  rcases hi with rfl | rfl
  · exact Bool.false_ne_true hmem.1
  · obtain ⟨x, hx, hx'⟩ := hmem.2
    exact Bool.false_ne_true (hx ▸ hx')

end CCP

/-!
## From one to the other

A relation acts on a state through its image, the outputs of the points of the state, and a context
change potential gives a relation from each point to its outputs on that point alone. Going from a
relation to its image and back loses nothing. Starting from a context change potential, the round
trip returns it exactly when it is distributive.
-/

section RelationalBridge

variable {S : Type*} {R R' : Update S} {C : Condition S} {σ : Set S} {i j : S}

open Update SetRel

/-- The **lowering** of a context change potential is the relation that holds between a point and
each output of the potential on that point taken alone. In the other direction a relation gives a
context change potential by taking images, the strongest postcondition of
[muskens-van-benthem-visser-2011]. -/
def CCP.lower (φ : CCP S) : Update S := {p | p.2 ∈ φ {p.1}}

@[simp] theorem CCP.mem_lower {φ : CCP S} : i ~[CCP.lower φ] j ↔ j ∈ φ {i} := Iff.rfl

theorem Update.image_isDistributive (R : Update S) : CCP.IsDistributive R.image :=
  fun _ ↦ by ext; simp only [mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]; grind

/-- A relation is recovered by lowering its image, so nothing is lost in passing from relations to
functions on states. -/
theorem Update.lower_image (R : Update S) : CCP.lower R.image = R := by
  ext ⟨i, j⟩; simp

/-- Lowering a distributive context change potential and then taking the image gives it back. -/
theorem CCP.image_lower (φ : CCP S) (hd : CCP.IsDistributive φ) : (lower φ).image = φ :=
  funext fun σ ↦ (hd σ).symm

/-!
### The static fragment

The classical context change potentials are exactly the images of tests, which is van Benthem's
additivity ([van-benthem-1986]; [rothschild-yalcin-2016]; [gillies-2022]). Update semantics keeps
eliminativity, but its whole-state tests break distributivity; the random reassignment of dynamic
predicate logic does the reverse ([groenendijk-stokhof-1990], §4).
-/

theorem CCP.up_eq_image_test (C : Condition S) : CCP.up C = (test C).image :=
  funext fun σ ↦ (image_test C σ).symm

/-- The image of an update is eliminative exactly when the update is a test. -/
theorem Update.isEliminative_image_iff : CCP.IsEliminative R.image ↔ IsTest R :=
  image_le_id_iff

theorem Update.image_test_isEliminative (C : Condition S) :
    CCP.IsEliminative (test C).image :=
  isEliminative_image_iff.2 (isTest_test C)

/-- A context change potential is the image of a test exactly when it is classical. -/
theorem CCP.exists_eq_image_test_iff {φ : CCP S} :
    (∃ C : Condition S, φ = (test C).image) ↔ CCP.IsClassical φ := by
  refine ⟨fun ⟨C, hC⟩ ↦ hC ▸ ⟨image_test_isEliminative C, image_isDistributive _⟩,
    fun ⟨he, hd⟩ ↦ ⟨{i | i ∈ φ {i}}, funext fun s ↦ ?_⟩⟩
  rw [hd s, image_test]
  ext p
  exact ⟨fun ⟨i, hi, hpi⟩ ↦ have h : p = i := he {i} hpi; ⟨h ▸ hi, h ▸ hpi⟩,
    fun ⟨hp, hC⟩ ↦ ⟨p, hp, hC⟩⟩

/-- A context change potential is classical exactly when it is intersection with its own content. -/
theorem CCP.isClassical_iff_up_down_eq {φ : CCP S} :
    CCP.IsClassical φ ↔ CCP.up (CCP.down φ) = φ :=
  ⟨fun h ↦ by
      obtain ⟨C, rfl⟩ := exists_eq_image_test_iff.mpr h
      rw [← up_eq_image_test, down_up],
    fun h ↦ h ▸ CCP.isClassical_up _⟩

/-- A context change potential is classical exactly when it is eliminative and preserves binary
unions, so that among eliminative potentials finite additivity already gives distributivity. -/
theorem CCP.isClassical_iff_isEliminative_and_map_union {φ : CCP S} :
    CCP.IsClassical φ ↔ CCP.IsEliminative φ ∧ ∀ s t, φ (s ∪ t) = φ s ∪ φ t := by
  refine ⟨fun h ↦ ⟨h.1, fun s t ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [← isClassical_iff_up_down_eq.1 h]
    exact Set.union_inter_distrib_right s t _
  · have key : φ = CCP.up (φ Set.univ) :=
      funext fun s ↦ (forall_eq_map_top_inf_iff.2 h s).trans (Set.inter_comm _ _)
    exact key ▸ CCP.isClassical_up _

end RelationalBridge

end DynamicSemantics
