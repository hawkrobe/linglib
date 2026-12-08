module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Relational nouns and the relationalizer

A relational noun such as *sister* denotes a family `R : ι → α` of properties indexed by
possessors, and a sortal noun such as *cloud* denotes a single property `P : α`. A sortal noun
gives the constant family, and a relational noun gives the property `⨆ x, R x` of standing in the
relation to some possessor. The second map is left adjoint to the first. This file defines the
relationalizer `π`, the meet of the constant family at a sortal noun with a possession relation,
and the possessors `dom` of a noun under a relation.

## Main definitions

* `Possession.π`: the relationalizer, `π P R x = P ⊓ R x`.
* `Possession.dom`: the possessors of `P` under `R`.

## Main statements

* `Possession.gc_iSup_const`: `⨆ x, R x ≤ P ↔ R ≤ Function.const ι P`.
* `Possession.π_mono`: the relationalizer is monotone in the noun and in the relation.
* `Possession.π_iSup`: relationalizing by a join of relations is the join of the
  relationalizations.
* `Possession.exists_eq_π_iff`: a map from sortal to relational nouns is the relationalizer at
  some relation iff it commutes with restricting the noun.
* `Possession.π_iSup_self`: relationalizing `⨆ x, R x` by `R` gives back `R`.
* `Possession.iSup_π`: `⨆ x, π P R x = P ⊓ ⨆ x, R x`.

## Implementation notes

Properties are taken in a lattice, so the definitions apply both to predicates `κ → Prop` and to
situation-relative predicates `κ → σ → Prop`. The converse shift, from a relational noun to a
sortal one, is the supremum `⨆ x, R x`: Barker's detransitivizer, Adamson's alienator, Partee and
Borschev's first projection and Hanink and Koontz-Garboden's range operator.

## References

* [barker-2011]
* [adamson-2024]
* [partee-borschev-2003]
* [hanink-koontz-garboden-2025]
* [peters-westerstahl-2006]
-/

@[expose] public section

namespace Possession

variable {ι κ α : Type*}

/-! ### The relationalizer -/

/-- The relationalizer `π P R x` holds of the `P`s to which `x` stands in `R`, as *cloud* in *John's
cloud*. -/
def π [Min α] (P : α) (R : ι → α) : ι → α := fun x ↦ P ⊓ R x

theorem π_apply [Min α] (P : α) (R : ι → α) (x : ι) : π P R x = P ⊓ R x := rfl

theorem π_apply₂ {σ : Type*} (P : σ → κ → Prop) (R : ι → σ → κ → Prop) (x : ι) (s : σ) (y : κ) :
    π P R x s y ↔ P s y ∧ R x s y :=
  Iff.rfl

@[simp] theorem π_top [SemilatticeInf α] [OrderTop α] (R : ι → α) : π ⊤ R = R :=
  funext fun _ ↦ top_inf_eq _

theorem π_eq_const_inf [Min α] (P : α) (R : ι → α) : π P R = Function.const ι P ⊓ R := rfl

/-- The property of standing in a relation to some possessor is below `P` iff the relation is
below the constant family at `P`. -/
theorem gc_iSup_const [CompleteLattice α] :
    GaloisConnection (fun R : ι → α ↦ ⨆ x, R x) (Function.const ι) :=
  fun _ _ ↦ iSup_le_iff

@[gcongr]
theorem π_mono [SemilatticeInf α] {P P' : α} {R R' : ι → α} (hP : P ≤ P') (hR : R ≤ R') :
    π P R ≤ π P' R' :=
  fun x ↦ inf_le_inf hP (hR x)

theorem π_le [SemilatticeInf α] (P : α) (R : ι → α) : π P R ≤ R := fun _ ↦ inf_le_right

/-- A map from sortal to relational nouns is the relationalizer at some relation iff it commutes
with restricting the noun. -/
theorem exists_eq_π_iff [SemilatticeInf α] [OrderTop α] {F : α → ι → α} :
    (∃ R, ∀ P, F P = π P R) ↔ ∀ P Q x, F (P ⊓ Q) x = P ⊓ F Q x :=
  ⟨fun ⟨R, h⟩ P Q x ↦ by simp only [h, π, inf_assoc],
    fun h ↦ ⟨F ⊤, fun P ↦ funext fun x ↦ by simpa only [inf_top_eq, π] using h P ⊤ x⟩⟩

theorem π_sup [DistribLattice α] (P : α) (R R' : ι → α) : π P (R ⊔ R') = π P R ⊔ π P R' :=
  funext fun _ ↦ inf_sup_left ..

theorem π_iSup [Order.Frame α] {κ : Sort*} (P : α) (R : κ → ι → α) :
    π P (⨆ k, R k) = ⨆ k, π P (R k) :=
  funext fun x ↦ by simp only [π, iSup_apply, inf_iSup_eq]

theorem iSup_π [Order.Frame α] (P : α) (R : ι → α) : ⨆ x, π P R x = P ⊓ ⨆ x, R x :=
  (inf_iSup_eq P R).symm

@[simp] theorem π_iSup_self [CompleteLattice α] (R : ι → α) : π (⨆ x, R x) R = R :=
  funext fun x ↦ inf_eq_right.2 (le_iSup R x)

instance {P : κ → Prop} {R : ι → κ → Prop} [DecidablePred P] [∀ x, DecidablePred (R x)]
    (x : ι) : DecidablePred (π P R x) :=
  fun y ↦ inferInstanceAs (Decidable (P y ∧ R x y))

instance {P : Set κ} {R : ι → Set κ} [DecidablePred (· ∈ P)] [∀ x, DecidablePred (· ∈ R x)]
    (x : ι) : DecidablePred (· ∈ π P R x) :=
  fun y ↦ inferInstanceAs (Decidable (y ∈ P ∧ y ∈ R x))

/-! ### Possessors -/

/-- The possessors of `P` under `R` are the `x` that stand in `R` to some `P`. -/
def dom (P : κ → Prop) (R : ι → κ → Prop) (x : ι) : Prop := ∃ y, P y ∧ R x y

instance [Fintype κ] {P : κ → Prop} {R : ι → κ → Prop} [DecidablePred P]
    [∀ x, DecidablePred (R x)] : DecidablePred (dom P R) :=
  fun x ↦ inferInstanceAs (Decidable (∃ y, P y ∧ R x y))

theorem dom_iff_exists_π (P : κ → Prop) (R : ι → κ → Prop) (x : ι) :
    dom P R x ↔ ∃ y, π P R x y :=
  Iff.rfl

theorem dom_iSup_self (R : ι → κ → Prop) (x : ι) : dom (⨆ x, R x) R x ↔ ∃ y, R x y :=
  iff_of_eq (congrArg (fun S : ι → κ → Prop ↦ ∃ y, S x y) (π_iSup_self R))

end Possession
