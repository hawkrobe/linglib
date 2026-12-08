module

public import Linglib.Core.Order.Minimals
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Selections

A *selection* on a type `X` of cases is a function `select : Set X → Set X` with `select R ⊆ R`.
Its consequence relation holds between `R` and `S` if `select R ⊆ S`. The selection functions of
conditional logic, the choice functions of social choice and the normality operators of the
semantics of generic sentences are selections.

Selections are ordered pointwise and form a monoid under composition.

## Main definitions

* `Nonmonotonic.Selection`: a function selecting, from each set of cases, some of its cases.
* `Nonmonotonic.Selection.support`: the cases selected from some set.
* `Nonmonotonic.Selection.restrict B`: the selection of a fixed set `B`, with `select R = B ∩ R`.
* `Nonmonotonic.Selection.minimals p`: the selection of a preorder `p`, which selects the minimal
  cases of each set.
* `Nonmonotonic.Selection.Unions`: the unions condition,
  `select (R ∪ R') ⊆ select R ∪ select R'`.
* `Nonmonotonic.Selection.DisjunctivelyRational`: `select R ⊆ select (R ∪ R')` or
  `select R' ⊆ select (R ∪ R')`.

## Main results

* `Nonmonotonic.Selection.exists_eq_restrict_iff`: a selection is the selection of a fixed set if
  and only if it is monotone and a selected case of a set is a selected case of every subset it
  belongs to.
* `Nonmonotonic.Selection.unions_iff`: a selection satisfies the unions condition if and only if a
  common consequence of two sets is a consequence of their union.
* `Nonmonotonic.Selection.disjunctivelyRational_iff`: a selection is disjunctively rational if and
  only if a consequence of a union is a consequence of one of its two parts.
* `Nonmonotonic.Selection.unions_minimals`: the selection of a preorder satisfies the unions
  condition.

## Implementation notes

* A selection carries no index. A family `N : I → Selection X` over worlds, times or contexts
  expresses the proposition `{i | (N i).select R ⊆ S}`.
* A selection is the selection function of Asher and Morreau and of Pelletier and Asher at a
  world under Facticity, the one constraint Asher and Morreau place on every frame. Pelletier
  and Asher also require the unions condition, which Asher and Morreau treat as an optional
  addition. It is also the typicality operator of the prototype analysis in Krifka et al.,
  applied to the restrictor. No further law is assumed, and a selection is in general not
  monotone.
* The contraction condition, that a selected case of a set is a selected case of every subset
  it belongs to, is Arrow's (C3), and the intersection condition is his (C4). Eckardt takes a
  normality on properties with the same two conditions as axioms.
* A consequence relation that depends on the consequent as well as the premise is a family of
  selections: Nickel quantifies existentially over the ways of being normal in the respect the
  matrix fixes.

## References

* [arrow-1959]
* [asher-morreau-1995]
* [pelletier-asher-1997]
* [eckardt-2000]
* [krifka-etal-1995]
* [nickel-2009]
-/

@[expose] public section

namespace Nonmonotonic

open Set

/-- A selection on cases `X` selects, from each set of cases, some of its cases. -/
@[ext]
structure Selection (X : Type*) where
  /-- The selected cases of a set of cases. -/
  select : Set X → Set X
  /-- The selected cases of a set are among its cases. -/
  select_subset (R : Set X) : select R ⊆ R

namespace Selection

variable {X : Type*} (N : Selection X) {N₁ N₂ : Selection X} {B R R' S S' : Set X}

theorem select_singleton {a : X} (h : (N.select {a}).Nonempty) : N.select {a} = {a} :=
  (subset_singleton_iff_eq.1 (N.select_subset {a})).resolve_left h.ne_empty

/-- The cases a selection selects from some set. -/
def support : Set X := ⋃ R, N.select R

variable {N} in
theorem mem_support {a : X} : a ∈ N.support ↔ ∃ R, a ∈ N.select R := mem_iUnion

/-! ### The order on selections -/

/-- Selections are ordered pointwise by inclusion of the selected cases. -/
instance : PartialOrder (Selection X) := .lift select fun _ _ ↦ Selection.ext

theorem le_def : N₁ ≤ N₂ ↔ ∀ R, N₁.select R ⊆ N₂.select R := Iff.rfl

/-- The greatest selection selects every case. -/
instance : OrderTop (Selection X) where
  top := ⟨id, fun _ ↦ subset_rfl⟩
  le_top N := N.select_subset

@[simp]
theorem select_top : (⊤ : Selection X).select R = R := rfl


/-! ### Composition -/

/-- The composite of two selections selects the selected cases of the first among the selected
cases of the second. -/
@[simps]
def comp (N M : Selection X) : Selection X :=
  ⟨fun R ↦ N.select (M.select R), fun R ↦ (N.select_subset _).trans (M.select_subset R)⟩

@[simp]
theorem top_comp : (⊤ : Selection X).comp N = N := rfl

@[simp]
theorem comp_top : N.comp ⊤ = N := rfl

theorem comp_assoc (N M L : Selection X) : (N.comp M).comp L = N.comp (M.comp L) := rfl

theorem comp_le_right (N M : Selection X) : N.comp M ≤ M :=
  fun R ↦ N.select_subset (M.select R)

/-- Selections form a monoid under composition, with the greatest selection as the unit. -/
instance : Monoid (Selection X) where
  mul := comp
  one := ⊤
  mul_assoc := comp_assoc
  one_mul := top_comp
  mul_one := comp_top

theorem mul_def (N M : Selection X) : N * M = N.comp M := rfl


/-! ### Normal cases in a fixed set -/

/-- The selection of a fixed set of cases `B`: the selected cases of `R` are its cases in `B`. -/
@[simps]
def restrict (B : Set X) : Selection X :=
  ⟨fun R ↦ B ∩ R, fun _ ↦ inter_subset_right⟩

@[simp]
theorem restrict_univ : restrict (univ : Set X) = ⊤ :=
  Selection.ext <| funext fun _ ↦ univ_inter _

theorem monotone_select_restrict (B : Set X) : Monotone (restrict B).select :=
  fun _ _ h ↦ inter_subset_inter_right _ h

@[simp]
theorem restrict_comp_restrict (B : Set X) : (restrict B).comp (restrict B) = restrict B :=
  Selection.ext <| funext fun _ ↦ by simp

theorem isIdempotentElem_restrict (B : Set X) : IsIdempotentElem (restrict B) :=
  restrict_comp_restrict B

/-- A selection selects the cases in a fixed set exactly when it is monotone and a selected case of
a set is a selected case of every subset it belongs to. -/
theorem exists_eq_restrict_iff :
    (∃ B, N = restrict B) ↔
      Monotone N.select ∧ ∀ ⦃R R'⦄, R' ⊆ R → N.select R ∩ R' ⊆ N.select R' := by
  refine ⟨?_, fun ⟨hm, hc⟩ ↦ ⟨N.select univ, Selection.ext <| funext fun R ↦ ?_⟩⟩
  · rintro ⟨B, rfl⟩
    exact ⟨monotone_select_restrict B, fun _ _ _ _ hx ↦ ⟨hx.1.1, hx.2⟩⟩
  · exact (subset_inter (hm (subset_univ R)) (N.select_subset R)).antisymm (hc (subset_univ R))

/-! ### Normal cases under a preorder -/

/-- The selection of a preorder on the cases: the selected cases of a set are its minimal ones. -/
@[simps]
def minimals (p : Preorder X) : Selection X :=
  ⟨p.minimals, p.minimals_subset⟩

/-- The minimal cases of a set are all minimal among themselves. -/
@[simp]
theorem minimals_comp_minimals (p : Preorder X) : (minimals p).comp (minimals p) = minimals p :=
  Selection.ext <| funext fun _ ↦ (p.minimals_subset _).antisymm fun _ ha ↦
    ⟨ha, fun _ hb hba ↦ ha.2 hb.1 hba⟩

theorem isIdempotentElem_minimals (p : Preorder X) : IsIdempotentElem (minimals p) :=
  minimals_comp_minimals p

/-! ### Unions -/

/-- A selection satisfies the unions condition when the selected cases of a union lie among the
selected cases of its two parts. -/
def Unions : Prop := ∀ R R', N.select (R ∪ R') ⊆ N.select R ∪ N.select R'

/-- A selection is disjunctively rational when the selected cases of one of any two sets lie
among the selected cases of their union. -/
def DisjunctivelyRational : Prop :=
  ∀ R R', N.select R ⊆ N.select (R ∪ R') ∨ N.select R' ⊆ N.select (R ∪ R')

section Unions

variable {N}

theorem unions_iff :
    N.Unions ↔ ∀ R R' S, N.select R ⊆ S → N.select R' ⊆ S → N.select (R ∪ R') ⊆ S :=
  ⟨fun h _ _ _ hS hS' ↦ (h _ _).trans (union_subset hS hS'),
    fun h R R' ↦ h R R' _ subset_union_left subset_union_right⟩

theorem disjunctivelyRational_iff :
    N.DisjunctivelyRational ↔
      ∀ R R' S, N.select (R ∪ R') ⊆ S → N.select R ⊆ S ∨ N.select R' ⊆ S :=
  ⟨fun h R R' _ hS ↦ (h R R').imp (·.trans hS) (·.trans hS), fun h R R' ↦ h R R' _ subset_rfl⟩

theorem unions_minimals (p : Preorder X) : (minimals p).Unions :=
  fun _ _ ↦ p.minimals_union_subset

end Unions

end Selection

end Nonmonotonic
