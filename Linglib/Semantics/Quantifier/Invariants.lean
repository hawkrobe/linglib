module

public import Linglib.Core.Order.GenerateCompleteBoolean
public import Linglib.Semantics.Quantifier.QuantityInvariant
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Invariance classes of determiner denotations

Many classes of determiner denotations are defined by an invariance condition: the value of `d` at a
restrictor `A` and a scope `B` depends only on a function `f` of the pair. For the intersective
denotations the function is `A ∩ B`, for the co-intersective ones `A \ B`, and for the conservative
ones the pair of `A` and `A ∩ B`. This file defines the class of a function `f` as a Boolean
subalgebra of `Det α`, and shows that it is the power set of the codomain of `f` when `f` has a
section.

Quantity invariance is such a class too: its function sends a restrictor and a scope to their
orbit under the permutations of the universe.

## Main results

* `Quantifier.Det.card_invariants`: the class of a surjective function onto a finite type `β` has
  `2 ^ Nat.card β` members.
* `Quantifier.Det.isAtom_invariants_iff`: the atoms of a class are the fibres of its function.
* `Quantifier.Det.generateCompleteBoolean_union_iff`: the closure of the classes of `f` and `g`
  under complements and arbitrary joins is the class of the pair of `f` and `g`.
* `Quantifier.Det.mem_invariants_inter_sdiff_iff`: a determiner denotation depends only on `A ∩ B`
  and `A \ B` if and only if it is conservative.
* `Quantifier.Det.quantityInvariant_iff_mem_invariants`: a determiner denotation is quantity
  invariant if and only if it depends only on the orbit of its arguments under the permutations of
  the universe.

## References

* [keenan-stavi-1986]
-/

@[expose] public section

open Function

namespace Quantifier.Det

variable {α : Type*} {β γ : Type*} {f : Set α × Set α → β} {g : Set α × Set α → γ} {d : Det α}

/-! ### The class of a function -/

/-- The class `invariants f` consists of the determiner denotations whose value at a restrictor
and a scope depends only on `f` of them. It is a Boolean subalgebra of `Det α`. -/
def invariants (f : Set α × Set α → β) : BooleanSubalgebra (Det α) where
  carrier := {d | ∀ A B A' B', f (A, B) = f (A', B') → (d A B ↔ d A' B')}
  supClosed' _ hd _ hd' A B A' B' h := or_congr (hd A B A' B' h) (hd' A B A' B' h)
  infClosed' _ hd _ hd' A B A' B' h := and_congr (hd A B A' B' h) (hd' A B A' B' h)
  compl_mem' hd A B A' B' h := not_congr (hd A B A' B' h)
  bot_mem' _ _ _ _ _ := .rfl

theorem mem_invariants :
    d ∈ invariants f ↔ ∀ A B A' B', f (A, B) = f (A', B') → (d A B ↔ d A' B') := .rfl

/-- A determiner denotation depends only on `f` of its arguments if and only if it is a predicate
on the values of `f`, read back along `f`. -/
theorem mem_invariants_iff_exists :
    d ∈ invariants f ↔ ∃ p : β → Prop, ∀ A B, d A B ↔ p (f (A, B)) :=
  ⟨fun h ↦ ⟨fun b ↦ ∃ A B, f (A, B) = b ∧ d A B, fun A B ↦
      ⟨fun hd ↦ ⟨A, B, rfl, hd⟩, fun ⟨A', B', he, hd⟩ ↦ (h A' B' A B he).1 hd⟩⟩,
    fun ⟨p, hp⟩ A B A' B' h ↦ by rw [hp, hp, h]⟩

/-- When `f` has a section `s`, its class is the power set of its codomain, by evaluation along
`s`. -/
def invariantsOrderIso {s : β → Set α × Set α} (hs : RightInverse s f) : invariants f ≃o Set β :=
  Equiv.toOrderIso
    { toFun d := {b | d.1 (s b).1 (s b).2}
      invFun S := ⟨fun A B ↦ f (A, B) ∈ S, fun _ _ _ _ e ↦ iff_of_eq (congrArg (· ∈ S) e)⟩
      left_inv d := Subtype.ext <| funext₂ fun A B ↦ propext <| d.2 _ _ A B (hs (f (A, B)))
      right_inv S := Set.ext fun b ↦ iff_of_eq (congrArg (· ∈ S) (hs b)) }
    (fun _ _ h _ hb ↦ h _ _ hb) fun _ _ h _ _ hd ↦ h hd

/-- A class has two to the size of the codomain of its function as size. -/
theorem card_invariants [Finite β] (hf : Surjective f) :
    Nat.card (invariants f) = 2 ^ Nat.card β := by
  rw [Nat.card_congr (invariantsOrderIso (rightInverse_surjInv hf)).toEquiv]
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

/-- The atoms of a class are the fibres of its function. -/
theorem isAtom_invariants_iff (hf : Surjective f) {d : invariants f} :
    IsAtom d ↔ ∃ b, d.1 = fun A B ↦ f (A, B) = b := by
  have hs := rightInverse_surjInv hf
  rw [← OrderIso.isAtom_iff (invariantsOrderIso hs) d, Set.isAtom_iff]
  refine exists_congr fun b ↦ ⟨fun h ↦ ?_, fun h ↦ Set.ext fun c ↦ ?_⟩
  · rw [← (invariantsOrderIso hs).symm_apply_eq.2 h.symm]
    rfl
  · change d.1 _ _ ↔ c = b
    rw [h]
    exact iff_of_eq (congrArg (· = b) (hs c))

/-! ### The closure of two classes -/

/-- A determiner denotation as the set of restrictors and scopes it relates. -/
private def pairsOrderIso : Det α ≃o Set (Set α × Set α) where
  toFun d := {(A, B) | d A B}
  invFun S A B := (A, B) ∈ S
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Prod.forall.trans <| forall_congr' fun _ ↦ .rfl

/-- The closure of a family of denotations consists of those whose value is a function of the
pattern of values of the family. -/
theorem generateCompleteBoolean_iff_forall {X : Set (Det α)} :
    GenerateCompleteBoolean X d ↔
      ∀ A B A' B', (∀ x ∈ X, x A B ↔ x A' B') → (d A B ↔ d A' B') := by
  rw [generateCompleteBoolean_iff_forall_mem_iff (B := Det α) pairsOrderIso]
  exact ⟨fun h A B A' B' e ↦ h (w := (A, B)) (v := (A', B')) e,
    fun h ⟨A, B⟩ ⟨A', B'⟩ e ↦ h A B A' B' e⟩

/-- The closure of the classes of `f` and `g` under complements and arbitrary joins is the class of
the pair of `f` and `g`. -/
theorem generateCompleteBoolean_union_iff :
    GenerateCompleteBoolean (↑(invariants f) ∪ ↑(invariants g)) d ↔
      d ∈ invariants fun p ↦ (f p, g p) := by
  rw [generateCompleteBoolean_iff_forall, mem_invariants]
  refine forall₄_congr fun A B A' B' ↦ imp_congr_left ?_
  constructor
  · intro h
    have hf := (h (fun X Y ↦ f (X, Y) = f (A, B)) (.inl fun _ _ _ _ e ↦ by simp [e])).1 rfl
    have hg := (h (fun X Y ↦ g (X, Y) = g (A, B)) (.inr fun _ _ _ _ e ↦ by simp [e])).1 rfl
    exact Prod.ext hf.symm hg.symm
  · intro e x hx
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact hx.elim (· A B A' B' e₁) (· A B A' B' e₂)

/-! ### The conservative determiners -/

/-- A nested pair is a restrictor together with a scope inside it. -/
abbrev Nested (α : Type*) := {p : Set α × Set α // p.2 ⊆ p.1}

/-- `nestedOf (A, B)` is the nested pair of `A` and `A ∩ B`. -/
def nestedOf : Set α × Set α → Nested α
  | (A, B) => ⟨(A, A ∩ B), Set.inter_subset_left⟩

/-- The conservative determiner denotations are those whose value depends only on the restrictor
and the part of the scope inside it. -/
abbrev conservativeSubalgebra : BooleanSubalgebra (Det α) := invariants nestedOf

/-- `ConsDet α` is the Boolean algebra of the conservative determiner denotations on `α`. -/
abbrev ConsDet (α : Type*) := conservativeSubalgebra (α := α)

@[simp] theorem mem_conservativeSubalgebra : d ∈ conservativeSubalgebra ↔ d.Conservative :=
  ⟨fun h A B ↦ h A B A (A ∩ B) (Subtype.ext (by simp [nestedOf])), fun h A B A' B' e ↦ by
    obtain ⟨rfl, hB⟩ := Prod.mk.inj (congrArg Subtype.val e)
    exact h.iff_of_inter_eq hB⟩

theorem rightInverse_nestedOf : RightInverse (Subtype.val : Nested α → _) nestedOf :=
  fun p ↦ Subtype.ext (Prod.ext rfl (Set.inter_eq_right.2 p.2))

/-- The conservative determiner denotations are the sets of nested pairs, [keenan-stavi-1986]'s
atoms being their singletons. -/
def conservativeOrderIso : ConsDet α ≃o Set (Nested α) :=
  invariantsOrderIso rightInverse_nestedOf

/-- A determiner denotation depends only on `A ∩ B` and `A \ B` if and only if it is conservative.
-/
theorem mem_invariants_inter_sdiff_iff :
    d ∈ invariants (fun (A, B) ↦ (A ∩ B, A \ B)) ↔ d.Conservative := by
  rw [← mem_conservativeSubalgebra]
  refine forall₄_congr fun A B A' B' ↦ imp_congr_left ?_
  simp only [nestedOf, Subtype.mk.injEq, Prod.mk.injEq]
  refine ⟨fun ⟨h, h'⟩ ↦ ?_, ?_⟩
  · refine ⟨?_, h⟩
    rw [← Set.inter_union_sdiff A B, ← Set.inter_union_sdiff A' B', h, h']
  · rintro ⟨rfl, h⟩
    exact ⟨h, by rw [← Set.sdiff_self_inter, h, Set.sdiff_self_inter]⟩

/-! ### Quantity invariance -/

open Pointwise in
/-- A determiner denotation is quantity invariant if and only if its value at a restrictor and a
scope depends only on their orbit under the permutations of the universe. -/
theorem quantityInvariant_iff_mem_invariants : d.QuantityInvariant ↔
    d ∈ invariants (Quotient.mk (MulAction.orbitRel (Equiv.Perm α) (Set α × Set α))) := by
  have e (σ : Equiv.Perm α) (X : Set α) : σ • X = ⇑σ.symm ⁻¹' X := σ.image_eq_preimage_symm X
  rw [mem_invariants]
  refine ⟨fun h A B A' B' hq ↦ ?_, fun h σ A B ↦ h _ _ A B (Quotient.sound ⟨σ.symm, ?_⟩)⟩
  · obtain ⟨σ, hσ⟩ := Quotient.exact hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hσ
    simpa only [e] using h σ.symm A' B'
  · simp only [Prod.smul_mk, e, Equiv.symm_symm]

end Quantifier.Det
