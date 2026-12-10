module

public import Linglib.Semantics.Dynamic.Update
public import Linglib.Core.Algebra.AntidomainMonoid.Test

/-!
# The antidomain of an update

The antidomain `∼D = test D.domᶜ` of an update is the test of the states where it has no output.
With it the updates are an `AntidomainMonoid`, whose dynamic implication and disjunction are the
tests of `D₁.core D₂.dom` and `D₁.dom ∪ D₂.dom`.

## Main definitions

* `Update.testOrderIso`: conditions correspond to the tests among the updates, in order.

## Main results

* `Update.isTest_iff_antidomain_antidomain`: an update is a test exactly when it is its own double
  antidomain.

## Implementation notes

The instance is scoped, since an update abbreviates a set of pairs. The antidomain does not
validate double-negation elimination.

## References

* [J. Groenendijk and M. Stokhof, *Dynamic Predicate Logic*][groenendijk-stokhof-1991]
* [M. Hollenberg, *An Equational Axiomatization of Dynamic Negation and Relational
  Composition*][hollenberg-1997]
-/

@[expose] public section

namespace DynamicSemantics

open SetRel

namespace Update

variable {S : Type*} {C C₁ C₂ t : Condition S} {D D₁ D₂ : Update S} {i j : S}

/-!
### The antidomain

The **antidomain** of an update is the test of the states where it has no output, which interprets
negation in dynamic predicate logic. With it the updates form an antidomain monoid, as in
Hollenberg's dynamic relation algebras. Dynamic implication and disjunction are tests defined from
it.
-/

open AntidomainMonoid in
scoped instance : AntidomainMonoid (Update S) where
  antidomain D := test D.domᶜ
  isAntidomain :=
    { mul_self := fun D ↦ by
        ext ⟨i, j⟩; simp only [mul_def, zero_def, mem_test_comp]; simp; grind
      comm := fun D₁ D₂ ↦ by simp only [mul_def, test_comp_test, Set.inter_comm]
      map_map_mul_self := fun D ↦ by simp only [mul_def, dom_test, compl_compl, test_dom_comp]
      map_eq_mul := fun D₁ D₂ ↦ by
        simp only [mul_def, test_comp_test, dom_comp, dom_test]
        rw [← Set.compl_union, ← preimage_union, Set.union_compl_self, preimage_univ_right]
      map_mul_mul_self := fun D₁ D₂ ↦ by
        ext ⟨i, j⟩
        simp only [mul_def]
        rw [mem_comp_test]
        exact ⟨fun h ↦
          ⟨h, fun ⟨k, hk⟩ ↦ (mem_test_comp.1 h).1 ⟨k, j, (mem_test_comp.1 h).2, hk⟩⟩, And.left⟩ }

open AntidomainMonoid

theorem antidomain_def (D : Update S) : ∼D = test D.domᶜ := rfl

@[simp] theorem mem_antidomain : i ~[∼D] j ↔ i = j ∧ ¬∃ k, j ~[D] k := Iff.rfl

@[simp] theorem dom_antidomain (D : Update S) : (∼D).dom = D.domᶜ := dom_test _

@[simp] theorem antidomain_test (C : Condition S) : ∼(test C) = test Cᶜ := by
  rw [antidomain_def, dom_test]

/-- Taking the antidomain of an update twice gives the test that the update has an output. -/
theorem antidomain_antidomain (D : Update S) : ∼∼D = test D.dom := by
  rw [antidomain_def, dom_antidomain, compl_compl]

/-- Dynamic implication is a test. It lets a state through when every output of the first update
from that state is a state at which the second update has an output. -/
theorem dimp_eq (D₁ D₂ : Update S) : dimp D₁ D₂ = test (D₁.core D₂.dom) := by
  rw [dimp, antidomain_def, antidomain_def, mul_def, dom_comp_test, ← core_compl, compl_compl]

/-- Dynamic disjunction is a test. It lets a state through when one of the two updates has an output
there. -/
theorem dor_eq (D₁ D₂ : Update S) : dor D₁ D₂ = test (D₁.dom ∪ D₂.dom) := by
  rw [dor, antidomain_def D₁, antidomain_def D₂, mul_def, test_comp_test, antidomain_test,
    Set.compl_inter, compl_compl, compl_compl]

/-- An update is a test exactly when taking its antidomain twice returns it. -/
theorem isTest_iff_antidomain_antidomain : IsTest D ↔ ∼∼D = D :=
  ⟨fun h ↦ (antidomain_antidomain D).trans h.eq_test_dom.symm,
    fun h ↦ h ▸ antidomain_antidomain D ▸ isTest_test _⟩

/-- The conditions on states correspond one to one to the tests among the updates, and the
correspondence preserves order. A condition goes to its test, and a test goes back to the set of
states at which it has an output. -/
def testOrderIso : Condition S ≃o Test (Update S) where
  toFun C := ⟨test C, by rw [antidomain_antidomain, dom_test]⟩
  invFun D := (D : Update S).dom
  left_inv C := dom_test C
  right_inv D := Test.coe_injective ((antidomain_antidomain _).symm.trans
    D.antidomain_antidomain_coe)
  map_rel_iff' {C₁ C₂} := Test.le_iff_mul_eq.trans <| by
    change test C₁ ○ test C₂ = test C₁ ↔ C₁ ⊆ C₂
    rw [test_comp_test, test_inj, Set.inter_eq_left]

@[simp] theorem coe_testOrderIso (C : Condition S) : (testOrderIso C : Update S) = test C := rfl

@[simp] theorem testOrderIso_symm_apply (D : Test (Update S)) :
    testOrderIso.symm D = (D : Update S).dom := rfl

end Update

end DynamicSemantics
