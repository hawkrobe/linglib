/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.Edge
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Cover
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Word order

This file defines the order of a head relative to one of its dependents (`HeadDirection`) and
the linear arrangement of a finite set of constituents (`WordOrder.Arrangement`), in particular of
the subject, object and verb of a clause. An arrangement of `α` over `n` ranks is a bijection
`α ≃ Fin n`; precedence, adjacency, the head direction of a pair, the ends and the mirror image are
all defined from the ranks. The six arrangements `Arrangement Constituent 3` are the basic word
orders of the typological literature, each labelled by its list of constituents ("SOV", …).

## Main declarations

* `HeadDirection`: head-initial or head-final.
* `HeadDirection.ofLT`: the direction at given positions.
* `HeadDirection.headEdge`, `equivEdge`: the edge of its dependents at which the head stands, such
  as the edge of a coordination whose conjunct an adjacent selector or probe sees.
* `WordOrder.Arrangement`: a linear arrangement of a finite type over ranks.
* `Arrangement.Precedes`, `Adjacent`, `headDirection`, `mirror`: precedence, adjacency, the head
  direction of a pair, and the reversed arrangement.
* `Arrangement.IsInitial`, `Arrangement.IsFinal`, `Arrangement.IsMedial`: first, last, or neither.
* `Arrangement.ofList`: the arrangement of the elements of a duplicate-free list.
* `Arrangement.sov` and its siblings, `Arrangement.label`: the six basic orders and their labels.

## Implementation notes

The WALS classification of a language's dominant orders, with its "no dominant order" value, is
data (WALS Feature 81A and its siblings). A language file records the arrangements a language
admits as
a `Finset (Arrangement Constituent 3)`; the pairwise orders the language fixes are those every
member agrees on, so no separate consistency invariant is needed. The rank count is a parameter
rather than `Fintype.card α`, so that numerals and `decide` reduce; the ends are defined by rank
for the same reason.

## References

* [dryer-1992]
* [dryer-2013-wals]
* [greenberg-1963]
-/

@[expose] public section

/-- The order of a head and one of its dependents is head-initial if the head precedes, as a verb
precedes its object in VO order and a preposition its noun phrase, and head-final otherwise. -/
inductive HeadDirection where
  | headInitial
  | headFinal
  deriving DecidableEq, Repr, Fintype

namespace HeadDirection

/-- The opposite direction. -/
def swap : HeadDirection → HeadDirection
  | headInitial => headFinal
  | headFinal => headInitial

@[simp] theorem swap_headInitial : headInitial.swap = headFinal := rfl

@[simp] theorem swap_headFinal : headFinal.swap = headInitial := rfl

@[simp] theorem swap_swap : ∀ d : HeadDirection, d.swap.swap = d := by decide

theorem swap_involutive : Function.Involutive swap := swap_swap

theorem swap_injective : Function.Injective swap := swap_involutive.injective

theorem swap_ne_self : ∀ d : HeadDirection, d.swap ≠ d := by decide

theorem swap_eq_iff_eq_swap {d e : HeadDirection} : d.swap = e ↔ d = e.swap :=
  swap_involutive.eq_iff

theorem eq_or_eq_swap : ∀ d e : HeadDirection, e = d ∨ e = d.swap := by decide

section ofLT

variable {α : Type*} [LT α] [DecidableLT α] {head dep : α}

/-- The direction of a head at position `head` with a dependent at position `dep`. -/
def ofLT (head dep : α) : HeadDirection := if head < dep then headInitial else headFinal

@[simp] theorem ofLT_eq_headInitial : ofLT head dep = headInitial ↔ head < dep := by
  unfold ofLT; split <;> simp [*]

@[simp] theorem ofLT_eq_headFinal : ofLT head dep = headFinal ↔ ¬ head < dep := by
  unfold ofLT; split <;> simp [*]

end ofLT

theorem ofLT_swap {α : Type*} [LinearOrder α] {head dep : α} (h : head ≠ dep) :
    ofLT dep head = (ofLT head dep).swap := by
  rcases lt_or_gt_of_ne h with hlt | hlt <;> simp [ofLT, hlt, lt_asymm hlt]

/-- The edge of its dependents at which a head stands, the left one for a head-initial head, so
that `d.headEdge.takeAt 1 l` holds the dependent of `l` next to the head. -/
def headEdge : HeadDirection → Edge
  | headInitial => .left
  | headFinal => .right

@[simp] theorem headEdge_headInitial : headInitial.headEdge = .left := rfl

@[simp] theorem headEdge_headFinal : headFinal.headEdge = .right := rfl

@[simp] theorem headEdge_swap : ∀ d : HeadDirection, d.swap.headEdge = d.headEdge.swap := by
  decide

/-- Head directions correspond to edges, a head-initial head standing at the left edge of its
dependents. -/
def equivEdge : HeadDirection ≃ Edge where
  toFun := headEdge
  invFun
    | .left => headInitial
    | .right => headFinal
  left_inv := by decide
  right_inv := by decide

@[simp] theorem coe_equivEdge : ⇑equivEdge = headEdge := rfl

theorem headEdge_injective : Function.Injective headEdge := equivEdge.injective

end HeadDirection

namespace WordOrder

/-- A linear arrangement of the elements of `α` over `n` ranks, each element sent to its
rank. -/
abbrev Arrangement (α : Type*) (n : ℕ) := α ≃ Fin n

namespace Arrangement

variable {α : Type*} {n : ℕ} (a : Arrangement α n) (x y : α)

/-- `x` precedes `y`. -/
def Precedes : Prop := a x < a y

instance : Decidable (a.Precedes x y) := inferInstanceAs (Decidable (_ < _))

/-- `x` and `y` stand next to each other, one rank covering the other. -/
def Adjacent : Prop := a x ⋖ a y ∨ a y ⋖ a x

/-- The direction of the head `x` with respect to its dependent `y`. -/
def headDirection : HeadDirection := .ofLT (a x) (a y)

/-- The mirror image, every rank reversed. -/
def mirror : Arrangement α n := a.trans Fin.revPerm

/-- `a.IsEnd x d` holds when `x` is a head in direction `d` of every other element, that is, when
`x` stands first if `d` is head-initial and last if it is head-final. -/
def IsEnd : HeadDirection → Prop
  | .headInitial => (a x : ℕ) = 0
  | .headFinal => (a x : ℕ) + 1 = n

/-- `x` stands first. -/
abbrev IsInitial : Prop := a.IsEnd x .headInitial

/-- `x` stands last. -/
abbrev IsFinal : Prop := a.IsEnd x .headFinal

/-- `x` stands neither first nor last. -/
def IsMedial : Prop := ¬ a.IsInitial x ∧ ¬ a.IsFinal x

instance : ∀ d, Decidable (a.IsEnd x d)
  | .headInitial => inferInstanceAs (Decidable ((a x : ℕ) = 0))
  | .headFinal => inferInstanceAs (Decidable ((a x : ℕ) + 1 = n))

instance : Decidable (a.IsMedial x) := inferInstanceAs (Decidable (_ ∧ _))

variable {a x y}

@[simp] theorem headDirection_eq_headInitial :
    a.headDirection x y = .headInitial ↔ a.Precedes x y :=
  HeadDirection.ofLT_eq_headInitial

@[simp] theorem headDirection_eq_headFinal :
    a.headDirection x y = .headFinal ↔ ¬ a.Precedes x y :=
  HeadDirection.ofLT_eq_headFinal

theorem Precedes.trans {z : α} (h₁ : a.Precedes x y) (h₂ : a.Precedes y z) : a.Precedes x z :=
  lt_trans h₁ h₂

theorem Precedes.asymm (h : a.Precedes x y) : ¬ a.Precedes y x := lt_asymm h

/-! ### The mirror image -/

@[simp] theorem mirror_apply : a.mirror x = (a x).rev := rfl

@[simp] theorem mirror_mirror (a : Arrangement α n) : a.mirror.mirror = a := by
  ext c; simp [mirror]

theorem mirror_involutive : Function.Involutive (mirror (α := α) (n := n)) := mirror_mirror

theorem precedes_mirror : a.mirror.Precedes x y ↔ a.Precedes y x := by
  simp [mirror, Precedes]

theorem headDirection_mirror (h : x ≠ y) :
    a.mirror.headDirection x y = (a.headDirection x y).swap := by
  unfold headDirection
  rw [← HeadDirection.ofLT_swap (a.injective.ne h)]
  simp [mirror, HeadDirection.ofLT]

/-! ### Adjacency -/

private theorem fin_covBy_iff {i j : Fin n} : i ⋖ j ↔ (i : ℕ) + 1 = j := by
  refine ⟨fun ⟨hlt, h⟩ ↦ ?_, fun h ↦ ⟨Fin.lt_def.2 (by omega), fun c hc hcj ↦ ?_⟩⟩
  · by_contra hne
    have : (i : ℕ) < j := hlt
    exact h (c := ⟨i + 1, by omega⟩) (Fin.lt_def.2 (by simp)) (Fin.lt_def.2 (by simp; omega))
  · simp only [Fin.lt_def] at hc hcj
    omega

theorem adjacent_iff_val : a.Adjacent x y ↔ (a x : ℕ) + 1 = a y ∨ (a y : ℕ) + 1 = a x := by
  simp only [Adjacent, fin_covBy_iff]

instance : Decidable (a.Adjacent x y) := decidable_of_iff _ adjacent_iff_val.symm

theorem adjacent_comm : a.Adjacent x y ↔ a.Adjacent y x := or_comm

theorem Adjacent.ne (h : a.Adjacent x y) : x ≠ y := by
  rintro rfl
  simp [adjacent_iff_val] at h

@[simp] theorem adjacent_mirror : a.mirror.Adjacent x y ↔ a.Adjacent x y := by
  have := (a x).isLt
  have := (a y).isLt
  simp only [adjacent_iff_val, mirror_apply, Fin.val_rev]
  omega

/-! ### Ends -/

theorem isInitial_iff_val : a.IsInitial x ↔ (a x : ℕ) = 0 := Iff.rfl

theorem isFinal_iff_val : a.IsFinal x ↔ (a x : ℕ) + 1 = n := Iff.rfl

theorem isInitial_iff : a.IsInitial x ↔ ∀ y, y ≠ x → a.Precedes x y := by
  rw [isInitial_iff_val]
  refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · have := a.injective.ne hy
    simp only [Precedes, Fin.lt_def, h]
    exact Nat.pos_of_ne_zero fun h0 ↦ this (Fin.ext (h0.trans h.symm))
  · by_contra hx
    have := h (a.symm ⟨0, (a x).pos⟩) fun h0 ↦ hx (by rw [← h0]; simp)
    simp [Precedes, Fin.lt_def] at this

theorem isFinal_iff : a.IsFinal x ↔ ∀ y, y ≠ x → a.Precedes y x := by
  rw [isFinal_iff_val]
  have hx := (a x).isLt
  refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · have hne : (a y : ℕ) ≠ a x := fun h' ↦ a.injective.ne hy (Fin.ext h')
    have := (a y).isLt
    simp only [Precedes, Fin.lt_def]
    omega
  · by_contra hn
    have := h (a.symm ⟨n - 1, by omega⟩) fun h0 ↦ hn (by rw [← h0]; simp; omega)
    simp only [Precedes, Fin.lt_def, Equiv.apply_symm_apply] at this
    omega

theorem isEnd_iff {d : HeadDirection} : a.IsEnd x d ↔ ∀ y, y ≠ x → a.headDirection x y = d := by
  cases d
  · simpa only [headDirection_eq_headInitial] using isInitial_iff
  · simp only [headDirection_eq_headFinal]
    refine isFinal_iff.trans (forall₂_congr fun y hy ↦ ?_)
    have : a y ≠ a x := a.injective.ne hy
    simp only [Precedes, not_lt]
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h this⟩

theorem isEnd_mirror {d : HeadDirection} : a.mirror.IsEnd x d ↔ a.IsEnd x d.swap := by
  have := (a x).isLt
  cases d <;> simp only [IsEnd, mirror_apply, Fin.val_rev, HeadDirection.swap_headInitial,
    HeadDirection.swap_headFinal] <;> omega

theorem isInitial_mirror : a.mirror.IsInitial x ↔ a.IsFinal x := isEnd_mirror

theorem isFinal_mirror : a.mirror.IsFinal x ↔ a.IsInitial x := isEnd_mirror

theorem isMedial_mirror : a.mirror.IsMedial x ↔ a.IsMedial x := by
  simp only [IsMedial, isInitial_mirror, isFinal_mirror, and_comm]

/-- Of three elements over three ranks, two are adjacent exactly when the third is not
medial. -/
theorem adjacent_iff_not_isMedial {a : Arrangement α 3} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : a.Adjacent x y ↔ ¬ a.IsMedial z := by
  have := a.injective.ne hxy
  have := a.injective.ne hxz
  have := a.injective.ne hyz
  have := (a x).isLt
  have := (a y).isLt
  have := (a z).isLt
  simp only [adjacent_iff_val, IsMedial, IsEnd, ne_eq, Fin.ext_iff] at *
  omega

/-! ### The elements before and after an element -/

section Fintype

variable [Fintype α] (a x)

/-- The elements after `x`. -/
def after : Finset α := {c | a.Precedes x c}

/-- The elements before `x`. -/
def before : Finset α := {c | a.Precedes c x}

variable {a x}

@[simp] theorem mem_after {c : α} : c ∈ a.after x ↔ a.Precedes x c := by simp [after]

@[simp] theorem mem_before {c : α} : c ∈ a.before x ↔ a.Precedes c x := by simp [before]

theorem notMem_after_self : x ∉ a.after x := by simp [Precedes]

theorem before_eq_after_mirror : a.before x = a.mirror.after x := by
  ext c
  simp [precedes_mirror]

end Fintype

/-! ### Lists -/

/-- The elements in their order. -/
def toList (a : Arrangement α n) : List α := (List.finRange n).map a.symm

@[simp] theorem length_toList (a : Arrangement α n) : a.toList.length = n := by simp [toList]

theorem toList_nodup (a : Arrangement α n) : a.toList.Nodup :=
  (List.nodup_finRange n).map a.symm.injective

theorem mem_toList (a : Arrangement α n) (x : α) : x ∈ a.toList := by
  simpa [toList] using ⟨a x, by simp⟩

section ofList

variable [DecidableEq α] {l : List α}

/-- The arrangement of the elements of a duplicate-free list, in the order of the list. -/
def ofList (l : List α) (hl : l.Nodup) : Arrangement {x // x ∈ l} l.length :=
  (hl.getEquiv l).symm

@[simp] theorem coe_ofList_apply (hl : l.Nodup) (x : {x // x ∈ l}) :
    (ofList l hl x : ℕ) = l.idxOf x.1 := rfl

theorem ofList_precedes_iff (hl : l.Nodup) {x y : {x // x ∈ l}} :
    (ofList l hl).Precedes x y ↔ l.idxOf x.1 < l.idxOf y.1 := Iff.rfl

/-- The arrangement read from a list lists the same elements in the same order. -/
theorem map_val_toList_ofList (hl : l.Nodup) : (ofList l hl).toList.map Subtype.val = l := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp [toList, ofList, List.Nodup.getEquiv]

end ofList

end Arrangement

/-- The three constituents of a transitive clause. -/
inductive Constituent where
  | subject
  | object
  | verb
  deriving DecidableEq, Repr, Fintype

/-- The letter of a constituent in the labels "SOV", "SVO", … of the typological literature. -/
def Constituent.letter : Constituent → Char
  | .subject => 'S'
  | .object => 'O'
  | .verb => 'V'

namespace Arrangement

/-- Subject, object, verb. -/
def sov : Arrangement Constituent 3 :=
  ⟨fun | .subject => 0 | .object => 1 | .verb => 2,
    fun | 0 => .subject | 1 => .object | 2 => .verb, by decide, by decide⟩

/-- Subject, verb, object. -/
def svo : Arrangement Constituent 3 :=
  ⟨fun | .subject => 0 | .verb => 1 | .object => 2,
    fun | 0 => .subject | 1 => .verb | 2 => .object, by decide, by decide⟩

/-- Verb, subject, object. -/
def vso : Arrangement Constituent 3 :=
  ⟨fun | .verb => 0 | .subject => 1 | .object => 2,
    fun | 0 => .verb | 1 => .subject | 2 => .object, by decide, by decide⟩

/-- Verb, object, subject. -/
def vos : Arrangement Constituent 3 :=
  ⟨fun | .verb => 0 | .object => 1 | .subject => 2,
    fun | 0 => .verb | 1 => .object | 2 => .subject, by decide, by decide⟩

/-- Object, verb, subject. -/
def ovs : Arrangement Constituent 3 :=
  ⟨fun | .object => 0 | .verb => 1 | .subject => 2,
    fun | 0 => .object | 1 => .verb | 2 => .subject, by decide, by decide⟩

/-- Object, subject, verb. -/
def osv : Arrangement Constituent 3 :=
  ⟨fun | .object => 0 | .subject => 1 | .verb => 2,
    fun | 0 => .object | 1 => .subject | 2 => .verb, by decide, by decide⟩

/-- The six basic orders. -/
def basicOrders : List (Arrangement Constituent 3) := [sov, svo, vso, vos, ovs, osv]

theorem mem_basicOrders : ∀ a : Arrangement Constituent 3, a ∈ basicOrders := by decide

/-- The label of an arrangement of the three constituents, "SOV" for `sov`. -/
def label (a : Arrangement Constituent 3) : String := .ofList (a.toList.map Constituent.letter)

/-- The basic order with the label `s`, if any. -/
def ofLabel? (s : String) : Option (Arrangement Constituent 3) := basicOrders.find? (·.label = s)

@[simp] theorem ofLabel?_label : ∀ a : Arrangement Constituent 3, ofLabel? a.label = some a := by
  decide

end Arrangement

end WordOrder
