module

public import Linglib.Logic.Nonmonotonic.Preferential
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Selections

A *selection* on a type `X` of cases is a function `select : Set X → Set X` with
`select R ⊆ R`: from each set `R` of cases it selects some of them. Its consequence relation
`N.gen R S ↔ N.select R ⊆ S` says that `S` holds of every selected case of `R`. This is the one
law shared by the selection functions of conditional logic, the choice functions of social
choice and the normality operators of the semantics of generic sentences, and nothing more is
assumed here.

Selections are ordered pointwise and compose, forming a monoid whose unit is the identity. Two
families generate the ones in use. The selection of a fixed set keeps the cases in it, and such
selections are the monotone ones that satisfy the contraction condition. The selection of a
preorder keeps the minimal cases, and for a well-founded total preorder these are the selections
whose consequence relation is rational and preserves consistency. Both families are idempotent.

Between the bare law and a ranking lie two conditions on unions. Under the unions condition the
selected cases of a union lie among those of its two parts, so a common consequence of the parts
follows from the union. Under disjunctive rationality the selected cases of one part lie among
those of the union, so a consequence of the union follows from one of the parts. A preferential
consequence relation has the first and a rational one both.

## Main definitions

* `Nonmonotonic.Selection`: a function selecting, from each set of cases, some of its cases.
* `Nonmonotonic.Selection.gen`: the consequence relation of a selection.
* `Nonmonotonic.Selection.restrict`, `Nonmonotonic.Selection.minimals`: the selection of a fixed
  set and of a preorder.
* `Nonmonotonic.Selection.Unions`, `Nonmonotonic.Selection.DisjunctivelyRational`: the selected
  cases of a union lie among those of its parts, and include those of one of them.

## Main results

* `Nonmonotonic.Selection.exists_eq_restrict_iff`: the selections of fixed sets.
* `Nonmonotonic.Selection.exists_eq_minimals_iff`,
  `Nonmonotonic.Selection.exists_eq_minimals_iff_forall_inter`: the selections of well-founded
  total preorders.
* `Nonmonotonic.Selection.unions_iff`, `Nonmonotonic.Selection.disjunctivelyRational_iff`: the
  two conditions on unions as rules of the consequence relation.

## Implementation notes

* A selection carries no index. A family `N : I → Selection X` over worlds, times or contexts
  expresses the proposition `{i | (N i).gen R S}`.
* A selection is the selection function of [asher-morreau-1995] and [pelletier-asher-1997] at a
  world under Facticity, the one constraint [asher-morreau-1995] place on every frame.
  [pelletier-asher-1997] also require the selected cases of a union to lie among those of its
  parts, which [asher-morreau-1995] treat as an optional addition. It is also the typicality
  operator of the prototype analysis in [krifka-etal-1995], applied to the restrictor. No
  further law is assumed, and a selection is in general not monotone: the selected cases of a
  set need not be selected cases of a larger one. [pelletier-asher-1997] state cut, cautious
  monotonicity and rational monotonicity as the principles of a rational conditional and do not
  impose them; with consistency preservation these are what selecting the minimal cases of a
  well-founded total preorder adds.
* The conditions on choice functions are those of [arrow-1959]: the contraction condition is his
  (C3), and the intersection condition his (C4), from which he derives the ordering on finite
  sets. [eckardt-2000] takes a normality on properties, sets of pairs of a world and an
  individual, with the same two conditions as axioms.
* A consequence relation that depends on the consequent as well as the premise is a family of
  selections: [nickel-2009] quantifies existentially over the ways of being normal in the
  respect the matrix fixes.

## References

* [kraus-lehmann-magidor-1990]
* [lehmann-magidor-1992]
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

/-- `S` is a consequence of `R` under a selection when every selected case of `R` is a case of
`S`. -/
def gen (R S : Set X) : Prop := N.select R ⊆ S

@[simp]
theorem gen_iff : N.gen R S ↔ N.select R ⊆ S := Iff.rfl

/-- What holds of every case of a set is a consequence of it. -/
theorem gen_of_subset (h : R ⊆ S) : N.gen R S :=
  (N.select_subset R).trans h

theorem disjoint_select_of_disjoint (hS : N.gen R S) (hS' : N.gen R' S') (h : Disjoint S S') :
    Disjoint (N.select R) (N.select R') :=
  h.mono hS hS'

/-- Two consequences of one set that are disjoint on it leave it no selected case. -/
theorem select_eq_empty_of_disjoint (hS : N.gen R S) (hS' : N.gen R S')
    (h : Disjoint (R ∩ S) S') : N.select R = ∅ :=
  disjoint_self.1 (h.mono (subset_inter (N.select_subset R) hS) hS')

/-- A single case that has a selected case is its own selected case. -/
theorem select_singleton {a : X} (h : (N.select {a}).Nonempty) : N.select {a} = {a} :=
  (subset_singleton_iff_eq.1 (N.select_subset {a})).resolve_left h.ne_empty

/-- GEN restricted to a single case with a selected case says that the matrix holds of it. -/
theorem gen_singleton_iff {a : X} (h : (N.select {a}).Nonempty) : N.gen {a} S ↔ a ∈ S := by
  rw [gen_iff, N.select_singleton h, singleton_subset_iff]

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


/-- A selection with fewer selected cases has more consequences. -/
theorem gen_anti (h : N₁ ≤ N₂) (hS : N₂.gen R S) : N₁.gen R S :=
  (h R).trans hS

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

/-- GEN over the selected cases of the restrictor is GEN of the selection composed with itself. -/
theorem gen_select : N.gen (N.select R) S ↔ (N.comp N).gen R S := Iff.rfl

/-- Selections form a monoid under composition, with the greatest selection as the unit. -/
instance : Monoid (Selection X) where
  mul := comp
  one := ⊤
  mul_assoc := comp_assoc
  one_mul := top_comp
  mul_one := comp_top

theorem mul_def (N M : Selection X) : N * M = N.comp M := rfl

theorem one_def : (1 : Selection X) = ⊤ := rfl

/-- Under an idempotent selection, GEN restricted to the selected cases of a restrictor is GEN
restricted to it. -/
theorem gen_select_iff (h : IsIdempotentElem N) : N.gen (N.select R) S ↔ N.gen R S := by
  rw [gen_select, ← mul_def, h.eq]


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

/-- A selection selects the minimal cases of a well-founded total preorder exactly when its GEN is
rational and no nonempty restrictor has the empty matrix. -/
theorem exists_eq_minimals_iff :
    (∃ p : Preorder X, Std.Total p.le ∧ WellFounded p.lt ∧ N = minimals p) ↔
      Nonmonotonic.IsRational N.gen ∧ ∀ R, N.gen R ∅ → R = ∅ := by
  refine Iff.trans ?_ (Nonmonotonic.exists_minimals_eq_iff (C := N.select))
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h ▸ rfl, fun h ↦ Selection.ext h.symm⟩

/-- A selection selects the minimal cases of a well-founded total preorder exactly when every
nonempty set has a selected case and the selected cases of `R` in `B`, where there are any, are the
selected cases of `R ∩ B`. -/
theorem exists_eq_minimals_iff_forall_inter :
    (∃ p : Preorder X, Std.Total p.le ∧ WellFounded p.lt ∧ N = minimals p) ↔
      (∀ R : Set X, R.Nonempty → (N.select R).Nonempty) ∧
        ∀ R B : Set X, (N.select R ∩ B).Nonempty → N.select (R ∩ B) = N.select R ∩ B := by
  rw [exists_eq_minimals_iff]
  refine ⟨fun ⟨h, hc⟩ ↦ ⟨fun R hR ↦ nonempty_iff_ne_empty.2 fun he ↦ hR.ne_empty (hc R he.subset),
    fun _ _ ↦ h.inter_eq⟩, fun ⟨hne, hi⟩ ↦ ⟨?_, fun R hR ↦ not_nonempty_iff_eq_empty.1 fun hR' ↦
      (hne R hR').ne_empty (subset_empty_iff.1 hR)⟩⟩
  refine ⟨⟨N.select_subset, fun h h' ↦ h.trans h', fun h h' ↦ subset_inter h h', ?_, ?_⟩, ?_⟩
  · intro φ ψ χ h h' x hx
    rcases N.select_subset _ hx with hφ | hψ
    · exact h (union_inter_cancel_left (s := φ) (t := ψ) ▸ (hi _ φ ⟨x, hx, hφ⟩).symm ▸ ⟨hx, hφ⟩)
    · exact h' (union_inter_cancel_right (s := φ) (t := ψ) ▸ (hi _ ψ ⟨x, hx, hψ⟩).symm ▸ ⟨hx, hψ⟩)
  · intro φ ψ χ h h'
    rcases (N.select φ ∩ ψ).eq_empty_or_nonempty with he | hn
    · have hφ : φ = ∅ := not_nonempty_iff_eq_empty.1 fun hφ ↦
        (hne φ hφ).ne_empty ((inter_eq_left.2 h).symm.trans he)
      exact fun x hx ↦ absurd (N.select_subset _ hx).1 (hφ ▸ notMem_empty x)
    · exact (hi φ ψ hn).subset.trans (inter_subset_left.trans h')
  · intro φ ψ χ h h'
    obtain ⟨x, hx, hxψ⟩ := not_subset.1 h'
    exact (hi φ ψ ⟨x, hx, not_not.1 hxψ⟩).subset.trans (inter_subset_left.trans h)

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

theorem unions_iff : N.Unions ↔ ∀ R R' S, N.gen R S → N.gen R' S → N.gen (R ∪ R') S :=
  ⟨fun h _ _ _ hS hS' ↦ (h _ _).trans (union_subset hS hS'),
    fun h R R' ↦ h R R' _ subset_union_left subset_union_right⟩

theorem Unions.gen_union (h : N.Unions) (hS : N.gen R S) (hS' : N.gen R' S) :
    N.gen (R ∪ R') S :=
  unions_iff.1 h R R' S hS hS'

theorem disjunctivelyRational_iff :
    N.DisjunctivelyRational ↔ ∀ R R' S, N.gen (R ∪ R') S → N.gen R S ∨ N.gen R' S :=
  ⟨fun h R R' _ hS ↦ (h R R').imp (·.trans hS) (·.trans hS), fun h R R' ↦ h R R' _ subset_rfl⟩

theorem DisjunctivelyRational.gen_or (h : N.DisjunctivelyRational) (hS : N.gen (R ∪ R') S) :
    N.gen R S ∨ N.gen R' S :=
  disjunctivelyRational_iff.1 h R R' S hS

theorem unions_of_isPreferential (h : IsPreferential N.gen) : N.Unions :=
  unions_iff.2 fun _ _ _ ↦ h.or

theorem disjunctivelyRational_of_isRational (h : IsRational N.gen) : N.DisjunctivelyRational :=
  disjunctivelyRational_iff.2 fun _ _ _ ↦ h.disjunctiveRationality

theorem unions_minimals (p : Preorder X) : (minimals p).Unions :=
  fun _ _ ↦ p.minimals_union_subset

end Unions

end Selection

end Nonmonotonic
