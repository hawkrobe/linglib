module

public import Linglib.Semantics.Questions.Partition.Basic
public import Linglib.Core.Order.GenerateCompleteBoolean
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.SupClosed

/-!
# The question raised by a family of propositions

Given a family `A` of propositions, we define the question `Setoid.ofProps A` that asks, of each
member of `A`, whether it holds. Two worlds are equivalent for it when they make the same members of
`A` true. It is the meet of the polar questions of the members, `⨅ p ∈ A, polar p`.

In the other direction, the propositions that a question `Q` determines form a Boolean subalgebra,
`Q.determined`.

These two constructions are adjoint: a question `Q` determines every member of `A` if and only if
`Q` refines `ofProps A`. Every question is raised by the propositions it determines, so the
adjunction is a Galois insertion, and a finer question determines more. On the side of the
families, the propositions that `ofProps A` determines are those generated from `A` by complements
and arbitrary unions; when `A` is finite they are the Boolean subalgebra that `A` generates.
A family between `A` and the propositions its question determines raises the same question, so
closing a family under conjunction, under disjunction, or under all the Boolean operations does
not change the question it raises.

## Main definitions

* `Setoid.ofProps`: the question raised by a family of propositions.
* `Setoid.determined`: the Boolean subalgebra of the propositions a question determines.
* `Setoid.determinedOrderEmbedding`: `determined` as an order embedding of the questions, ordered
  by coarseness, into the Boolean subalgebras.
* `Setoid.determinedOrderIso`: the propositions a question determines are the sets of its cells.

## Main results

* `Setoid.gc_ofProps_determined`: the two constructions are adjoint.
* `Setoid.ofProps_determined`: every question is raised by the propositions it determines.
* `Setoid.mem_determined_ofProps_iff`: the question a family raises determines the propositions
  generated from the family by complements and arbitrary unions.
* `Setoid.determined_ofProps`: for a finite family these are the Boolean subalgebra it generates.
* `Setoid.ofProps_closure`: a family and the Boolean subalgebra it generates raise the same
  question.

## References

* [groenendijk-stokhof-1984]
* [lewis-1988]
* [ciardelli-2022]
-/

@[expose] public section

namespace Setoid

variable {W : Type*} {Q : Setoid W} {p q : Set W} {w v : W}

variable (A B : Set (Set W))

/-- The question raised by a family of propositions is the meet of their polar questions, the
coarsest question deciding each of them. -/
def ofProps : Setoid W := ⨅ p ∈ A, polar p

variable {A B}

theorem ofProps_iff : ofProps A w v ↔ ∀ p ∈ A, (w ∈ p ↔ v ∈ p) := by
  simp only [Setoid.iInf_iff, polar_iff]

theorem ofProps_determines (hp : p ∈ A) : (ofProps A).Determines p := iInf₂_le p hp

theorem le_ofProps_iff : Q ≤ ofProps A ↔ ∀ p ∈ A, Q.Determines p := le_iInf₂_iff

variable (Q) in
/-- The propositions a question determines form a Boolean subalgebra of the propositions. -/
def determined : BooleanSubalgebra (Set W) where
  carrier := {p | Q.Determines p}
  supClosed' _ hp _ hq := hp.union hq
  infClosed' _ hp _ hq := hp.inter hq
  compl_mem' hp := hp.compl
  bot_mem' := determines_iff.2 fun _ _ _ ↦ Iff.rfl

@[simp] theorem mem_determined : p ∈ Q.determined ↔ Q.Determines p := Iff.rfl

theorem le_ofProps_iff_subset : Q ≤ ofProps A ↔ A ⊆ Q.determined := le_ofProps_iff

/-- The question a family of propositions raises and the propositions a question determines are
adjoint: a question determines every member of `A` exactly when it refines the question `A`
raises. -/
theorem gc_ofProps_determined :
    GaloisConnection (OrderDual.toDual ∘ ofProps : Set (Set W) → (Setoid W)ᵒᵈ)
      (fun Q ↦ (determined (OrderDual.ofDual Q) : Set (Set W))) :=
  fun _ _ ↦ le_ofProps_iff_subset

/-- Every question is raised by the propositions it determines. -/
@[simp] theorem ofProps_determined (Q : Setoid W) : ofProps (Q.determined : Set (Set W)) = Q :=
  le_antisymm
    ((le_iInf fun w ↦ ofProps_determines (determines_cell w)).trans_eq (iInf_polar_cell Q))
    (le_ofProps_iff_subset.2 subset_rfl)

/-- The adjunction is a Galois insertion, since every question is raised by the propositions it
determines. -/
def gi_ofProps_determined :
    GaloisInsertion (OrderDual.toDual ∘ ofProps : Set (Set W) → (Setoid W)ᵒᵈ)
      (fun Q ↦ (determined (OrderDual.ofDual Q) : Set (Set W))) :=
  gc_ofProps_determined.toGaloisInsertion fun Q ↦ (ofProps_determined (OrderDual.ofDual Q)).le

theorem ofProps_surjective : Function.Surjective (ofProps : Set (Set W) → Setoid W) :=
  fun Q ↦ ⟨_, ofProps_determined Q⟩

/-- A larger family of propositions raises a finer question. -/
theorem ofProps_anti : Antitone (ofProps : Set (Set W) → Setoid W) :=
  fun _ _ h ↦ gc_ofProps_determined.monotone_l h

@[simp] theorem ofProps_empty : ofProps (∅ : Set (Set W)) = ⊤ :=
  congrArg OrderDual.ofDual gc_ofProps_determined.l_bot

theorem ofProps_union : ofProps (A ∪ B) = ofProps A ⊓ ofProps B :=
  congrArg OrderDual.ofDual gc_ofProps_determined.l_sup

theorem ofProps_sUnion (S : Set (Set (Set W))) : ofProps (⋃₀ S) = ⨅ A ∈ S, ofProps A :=
  congrArg OrderDual.ofDual gc_ofProps_determined.l_sSup

@[simp] theorem ofProps_singleton : ofProps {p} = polar p :=
  Setoid.ext fun _ _ ↦ by simp only [ofProps_iff, Set.mem_singleton_iff, forall_eq, polar_iff]

theorem ofProps_insert : ofProps (insert p A) = polar p ⊓ ofProps A := by
  rw [Set.insert_eq, ofProps_union, ofProps_singleton]

theorem ofProps_range {ι : Type*} (a : ι → Set W) :
    ofProps (Set.range a) = ker fun w ↦ {i | w ∈ a i} :=
  Setoid.ext fun _ _ ↦ by
    simp only [ofProps_iff, Set.forall_mem_range, ker_def, Set.ext_iff, Set.mem_ofPred_eq]

theorem determined_le_determined_iff {Q' : Setoid W} : Q.determined ≤ Q'.determined ↔ Q' ≤ Q :=
  gi_ofProps_determined.u_le_u_iff

/-- The propositions a question determines, as an order embedding of the questions ordered by
coarseness into the Boolean subalgebras: a finer question determines more. -/
def determinedOrderEmbedding : (Setoid W)ᵒᵈ ↪o BooleanSubalgebra (Set W) :=
  .ofMapLEIff (fun Q ↦ (OrderDual.ofDual Q).determined) fun _ _ ↦ determined_le_determined_iff

@[simp] theorem determinedOrderEmbedding_apply (Q : (Setoid W)ᵒᵈ) :
    determinedOrderEmbedding Q = (OrderDual.ofDual Q).determined := rfl

theorem determines_preimage_mk (Q : Setoid W) (s : Set (Quotient Q)) :
    Q.Determines (Quotient.mk Q ⁻¹' s) :=
  determines_iff.2 fun _ _ h ↦ by rw [Set.mem_preimage, Set.mem_preimage, Quotient.sound h]

theorem Determines.preimage_image_mk (hp : Q.Determines p) :
    Quotient.mk Q ⁻¹' (Quotient.mk Q '' p) = p :=
  (Set.subset_preimage_image _ _).antisymm' fun _ ⟨_, hw, h⟩ ↦ (hp.iff (Quotient.exact h)).1 hw

/-- The propositions a question determines are the sets of its cells. -/
def determinedOrderIso (Q : Setoid W) : Set (Quotient Q) ≃o Q.determined where
  toFun s := ⟨Quotient.mk Q ⁻¹' s, Q.determines_preimage_mk s⟩
  invFun p := Quotient.mk Q '' p
  left_inv s := Set.image_preimage_eq s Quotient.mk_surjective
  right_inv p := Subtype.ext p.2.preimage_image_mk
  map_rel_iff' := Set.preimage_subset_preimage_iff (by simp [Quotient.mk_surjective.range_eq])

@[simp] theorem coe_determinedOrderIso (Q : Setoid W) (s : Set (Quotient Q)) :
    (Q.determinedOrderIso s : Set W) = Quotient.mk Q ⁻¹' s := rfl

/-! ### The propositions determined by the question a family raises -/

theorem subset_determined_ofProps : A ⊆ (ofProps A).determined := fun _ ↦ ofProps_determines

/-- The question a family raises determines exactly the propositions generated from the family by
complements and arbitrary unions. -/
theorem mem_determined_ofProps_iff :
    p ∈ (ofProps A).determined ↔ GenerateCompleteBoolean A p := by
  rw [generateCompleteBoolean_iff_forall_mem_iff (OrderIso.refl (Set W)), mem_determined,
    determines_iff]
  simp only [ofProps_iff, OrderIso.refl_apply]

/-- The question a finite family raises determines exactly the Boolean subalgebra the family
generates. -/
theorem determined_ofProps (hA : A.Finite) :
    (ofProps A).determined = BooleanSubalgebra.closure A :=
  SetLike.ext fun _ ↦ mem_determined_ofProps_iff.trans (generateCompleteBoolean_iff_mem_closure hA)

/-- A family lying between `A` and the propositions that the question of `A` determines raises
the same question as `A`. -/
theorem ofProps_eq_of_subset_of_subset_determined (h₁ : A ⊆ B) (h₂ : B ⊆ (ofProps A).determined) :
    ofProps B = ofProps A :=
  le_antisymm (ofProps_anti h₁) (le_ofProps_iff_subset.2 h₂)

/-- A family and the Boolean subalgebra it generates raise the same question. -/
@[simp] theorem ofProps_closure :
    ofProps (BooleanSubalgebra.closure A : Set (Set W)) = ofProps A :=
  ofProps_eq_of_subset_of_subset_determined BooleanSubalgebra.subset_closure
    (BooleanSubalgebra.closure_le.2 subset_determined_ofProps)

@[simp] theorem ofProps_infClosure : ofProps (infClosure A) = ofProps A :=
  ofProps_eq_of_subset_of_subset_determined subset_infClosure fun _ h ↦
    infClosure_min subset_determined_ofProps (ofProps A).determined.infClosed h

@[simp] theorem ofProps_supClosure : ofProps (supClosure A) = ofProps A :=
  ofProps_eq_of_subset_of_subset_determined subset_supClosure fun _ h ↦
    supClosure_min subset_determined_ofProps (ofProps A).determined.supClosed h

/-- The question raised by a family of propositions as a map into the dual of the lattice of
questions, sending unions to meets. -/
def ofPropsHom : sSupHom (Set (Set W)) (Setoid W)ᵒᵈ where
  toFun A := OrderDual.toDual (ofProps A)
  map_sSup' _ := gc_ofProps_determined.l_sSup.trans sSup_image.symm

@[simp] theorem ofPropsHom_apply (A : Set (Set W)) :
    ofPropsHom A = OrderDual.toDual (ofProps A) := rfl

instance [DecidablePred (· ∈ p)] : DecidableRel (ofProps {p}) :=
  fun w v ↦ decidable_of_iff (polar p w v) (by rw [ofProps_singleton])

instance [DecidablePred (· ∈ p)] [DecidableRel (ofProps A)] :
    DecidableRel (ofProps (insert p A)) :=
  fun w v ↦ decidable_of_iff (polar p w v ∧ ofProps A w v) (by
    rw [ofProps_insert]; exact Setoid.inf_iff_and.symm)

end Setoid
