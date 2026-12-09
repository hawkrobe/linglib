/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Constraint.Defs
public import Linglib.Core.Data.List.Edge

/-!
# Non-intervention alignment

A categorical alignment constraint in the non-intervention format of [mccarthy-2003] names three
categories. For the daughters of a constituent of the third category, the domain, it assigns one
violation for each daughter of the first category, a locus, that some daughter of the second, a
separator, lies between it and a given edge of the domain. A locus is violated once however many
separators intervene.

We define the constraint on the list `l` of daughters, for a predicate `locus` and a predicate
`sep`. Reading `l` from the edge `e`, the violated loci are those strictly beyond the first
separator, so the constraint is `((e.orient l).dropWhile (¬sep ·)).tail.countP locus`.

## Main definitions

* `OptimalityTheory.Constraint.intervened locus sep e`: the number of loci that a separator
  lies between them and the edge `e`.

## Main results

* `intervened_le_countP`: the violations do not exceed the number of loci.
* `intervened_add_intervened`: the constraint is additive on disjoint kinds of loci.
* `intervened_self`: when the loci are the separators, every one but the nearest to the edge is
  violated, so the constraint is one less than their number at either edge.
* `intervened_reverse`: reversing the daughters exchanges the two edges.

## References

* [J. J. McCarthy, *OT Constraints Are Categorical* (2003)][mccarthy-2003]
-/

@[expose] public section

namespace OptimalityTheory.Constraint

variable {α : Type*} (locus sep : α → Prop) [DecidablePred locus] [DecidablePred sep]
  (e : Edge) (l : List α)

/-- The non-intervention constraint with loci `locus` and separators `sep` at the edge `e`: one
violation for each locus of a list that some separator lies between it and that edge. -/
def intervened : Constraint (List α) :=
  fun l ↦ (((e.orient l).dropWhile fun x ↦ ¬sep x).tail).countP fun x ↦ locus x

theorem intervened_left_cons (x : α) :
    intervened locus sep .left (x :: l) =
      if sep x then l.countP fun x ↦ locus x else intervened locus sep .left l := by
  by_cases h : sep x <;> simp [intervened, h]

theorem intervened_reverse :
    intervened locus sep e l.reverse = intervened locus sep e.swap l := by
  cases e <;> simp [intervened]

/-- A non-intervention constraint assigns no more violations than there are loci, whatever the
number of separators. -/
theorem intervened_le_countP : intervened locus sep e l ≤ l.countP fun x ↦ locus x := by
  have h := ((List.tail_sublist _).trans (List.dropWhile_sublist fun x ↦ ¬sep x)).countP_le
    (p := fun x ↦ locus x) (l₂ := e.orient l)
  cases e
  · exact h
  · simpa [intervened] using h

variable {locus sep e l} in
/-- A non-intervention constraint sees a list only through which of its members are loci and
which are separators. -/
theorem intervened_congr {β : Type*} {locus' sep' : β → Prop} [DecidablePred locus']
    [DecidablePred sep'] {l' : List β}
    (h : List.Forall₂ (fun x y ↦ (locus x ↔ locus' y) ∧ (sep x ↔ sep' y)) l l') :
    intervened locus sep e l = intervened locus' sep' e l' := by
  have count {m : List α} {m' : List β}
      (h : List.Forall₂ (fun x y ↦ (locus x ↔ locus' y) ∧ (sep x ↔ sep' y)) m m') :
      (m.countP fun x ↦ locus x) = m'.countP fun y ↦ locus' y := by
    induction h with
    | nil => rfl
    | cons hxy _ ih => simp [List.countP_cons, hxy.1, ih]
  have key {m : List α} {m' : List β}
      (h : List.Forall₂ (fun x y ↦ (locus x ↔ locus' y) ∧ (sep x ↔ sep' y)) m m') :
      intervened locus sep .left m = intervened locus' sep' .left m' := by
    induction h with
    | nil => rfl
    | cons hxy h ih => simp [intervened_left_cons, hxy.2, count h, ih]
  cases e
  · exact key h
  · simpa [intervened] using key (List.rel_reverse h)

variable {sep l} in
theorem intervened_eq_zero (h : ∀ x ∈ l, ¬sep x) : intervened locus sep e l = 0 := by
  have : (e.orient l).dropWhile (fun x ↦ !decide (sep x)) = [] :=
    List.dropWhile_eq_nil_iff.2 fun x hx ↦ by
      have : x ∈ l := by cases e <;> simpa using hx
      simpa using h x this
  simp [intervened, this]

/-- A non-intervention constraint is additive on loci: the violations of two disjoint kinds of
loci sum to those of their union. -/
theorem intervened_add_intervened {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ x, locus x ↔ p x ∨ q x) (hd : ∀ x, p x → ¬q x) :
    intervened p sep e l + intervened q sep e l = intervened locus sep e l := by
  have key (m : List α) :
      (m.countP fun x ↦ p x) + (m.countP fun x ↦ q x) = m.countP fun x ↦ locus x := by
    induction m with
    | nil => rfl
    | cons x m ih =>
      have := hpq x
      have := hd x
      by_cases hp : p x <;> by_cases hq : q x <;> simp_all <;> omega
  exact key _

/-- When the loci are the separators, each but the one nearest the edge is violated. The
constraint then counts them and does not depend on the edge. -/
theorem intervened_self : intervened sep sep e l = (l.countP fun x ↦ sep x) - 1 := by
  have key (m : List α) : intervened sep sep .left m = (m.countP fun x ↦ sep x) - 1 := by
    induction m with
    | nil => rfl
    | cons x m ih => by_cases h : sep x <;> simp [intervened_left_cons, h, ih]
  cases e
  · exact key l
  · simpa [intervened] using key l.reverse

end OptimalityTheory.Constraint
