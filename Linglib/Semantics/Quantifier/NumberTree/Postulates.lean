module

public import Linglib.Semantics.Quantifier.NumberTree.Basic

/-!
# Van Benthem's postulates on the tree of numbers

This file defines van Benthem's postulates of variety, continuity, absence of deadlock and
uniformity for a tree of numbers, and proves that *all*, *some*, *no* and *not all* are the only
trees that satisfy them.

## Main definitions

* `Quantifier.NumberTree.Variety`: the tree holds somewhere and fails somewhere.
* `Quantifier.NumberTree.Cont`: the tree and its complement each meet every row in an
  uninterrupted stretch.
* `Quantifier.NumberTree.Plus`: neither the tree nor its complement reaches a deadlock.
* `Quantifier.NumberTree.Uniform`: adding an individual has the same outcomes wherever the tree
  holds, and the same outcomes wherever it fails.

## Main results

* `Quantifier.NumberTree.variety_cont_plus_uniform_iff`: the trees with variety that satisfy the
  other three postulates are the four corners of the square of opposition.

## Implementation notes

`Variety` asks only that the quantifier hold somewhere and fail somewhere. Van Benthem's VAR is
stronger in both of its versions, so results assuming `Variety` apply under VAR. His paper asks
for a presence and an absence among the points `(0, 0)`, `(1, 0)` and `(0, 1)`, and the book's
chapter on quantifiers asks for both in every row below the top.

Continuity, absence of deadlock and uniformity each treat presence and absence of the quantifier
alike. Each is stated as a condition on presence that is imposed on the quantifier and on its
complement.

## References

* [van-benthem-1984]
* [van-benthem-1986]
-/

@[expose] public section

namespace Quantifier

namespace NumberTree

variable {q : NumberTree} {a b : ℕ}

/-! ### The postulates -/

/-- A quantifier has variety when it holds somewhere and fails somewhere. -/
structure Variety (q : NumberTree) : Prop where
  /-- A quantifier with variety holds somewhere. -/
  exists_apply : ∃ a b, q a b
  /-- A quantifier with variety fails somewhere. -/
  exists_not_apply : ∃ a b, ¬ q a b

/-- A quantifier is row-convex when it meets each row of the tree in an uninterrupted stretch. -/
def RowConvex (q : NumberTree) : Prop :=
  ∀ ⦃a₁ b₁ a b a₂ b₂ : ℕ⦄, a₁ + b₁ = a + b → a₂ + b₂ = a + b → a₁ ≤ a → a ≤ a₂ →
    q a₁ b₁ → q a₂ b₂ → q a b

/-- The postulate CONT asks that both the presence and the absence of the quantifier be
uninterrupted along each row. -/
structure Cont (q : NumberTree) : Prop where
  /-- The quantifier is row-convex. -/
  rowConvex : q.RowConvex
  /-- The complement of the quantifier is row-convex. -/
  rowConvex_compl : qᶜ.RowConvex

/-- A quantifier has no deadlock when adding an individual to `A` can always keep it true. -/
def NoDeadlock (q : NumberTree) : Prop := ∀ ⦃a b : ℕ⦄, q a b → q (a + 1) b ∨ q a (b + 1)

/-- The postulate PLUS asks that neither the truth nor the falsity of the quantifier reach a
deadlock. -/
structure Plus (q : NumberTree) : Prop where
  /-- The quantifier has no deadlock. -/
  noDeadlock : q.NoDeadlock
  /-- The complement of the quantifier has no deadlock. -/
  noDeadlock_compl : qᶜ.NoDeadlock

/-- A quantifier is homogeneous when adding an individual to `A` has the same two outcomes
wherever the quantifier holds. -/
def Homogeneous (q : NumberTree) : Prop :=
  ∀ ⦃a₁ b₁ a₂ b₂ : ℕ⦄, q a₁ b₁ → q a₂ b₂ →
    (q (a₁ + 1) b₁ ↔ q (a₂ + 1) b₂) ∧ (q a₁ (b₁ + 1) ↔ q a₂ (b₂ + 1))

/-- The postulate UNIF asks that adding an individual have the same outcomes wherever the
quantifier holds, and the same outcomes wherever it fails. -/
structure Uniform (q : NumberTree) : Prop where
  /-- The quantifier is homogeneous. -/
  homogeneous : q.Homogeneous
  /-- The complement of the quantifier is homogeneous. -/
  homogeneous_compl : qᶜ.Homogeneous

theorem Variety.compl (h : q.Variety) : qᶜ.Variety :=
  ⟨h.exists_not_apply, h.exists_apply.imp fun _ ↦ Exists.imp fun _ ↦ not_not_intro⟩

theorem Cont.compl (h : q.Cont) : qᶜ.Cont :=
  ⟨h.rowConvex_compl, by rw [compl_compl]; exact h.rowConvex⟩

theorem Plus.compl (h : q.Plus) : qᶜ.Plus :=
  ⟨h.noDeadlock_compl, by rw [compl_compl]; exact h.noDeadlock⟩

theorem Uniform.compl (h : q.Uniform) : qᶜ.Uniform :=
  ⟨h.homogeneous_compl, by rw [compl_compl]; exact h.homogeneous⟩

theorem Variety.innerNeg (h : q.Variety) : q.innerNeg.Variety :=
  ⟨let ⟨a, b, hq⟩ := h.exists_apply; ⟨b, a, hq⟩, let ⟨a, b, hq⟩ := h.exists_not_apply; ⟨b, a, hq⟩⟩

theorem RowConvex.innerNeg (h : q.RowConvex) : q.innerNeg.RowConvex :=
  fun _ _ _ _ _ _ h₁ h₂ _ _ p₁ p₂ ↦ h (by omega) (by omega) (by omega) (by omega) p₂ p₁

theorem NoDeadlock.innerNeg (h : q.NoDeadlock) : q.innerNeg.NoDeadlock :=
  fun _ _ hq ↦ (h hq).symm

theorem Homogeneous.innerNeg (h : q.Homogeneous) : q.innerNeg.Homogeneous :=
  fun _ _ _ _ h₁ h₂ ↦ (h h₁ h₂).symm

theorem Cont.innerNeg (h : q.Cont) : q.innerNeg.Cont :=
  ⟨h.rowConvex.innerNeg, h.rowConvex_compl.innerNeg⟩

theorem Plus.innerNeg (h : q.Plus) : q.innerNeg.Plus :=
  ⟨h.noDeadlock.innerNeg, h.noDeadlock_compl.innerNeg⟩

theorem Uniform.innerNeg (h : q.Uniform) : q.innerNeg.Uniform :=
  ⟨h.homogeneous.innerNeg, h.homogeneous_compl.innerNeg⟩

/-! ### The square of opposition

The four corners are the only quantifiers with variety that satisfy CONT, PLUS and UNIF. -/

theorem variety_all : NumberTree.all.Variety := ⟨⟨0, 0, rfl⟩, 1, 0, one_ne_zero⟩

theorem cont_all : NumberTree.all.Cont := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ h₁ h₂ ↦ ?_, fun _ _ _ _ _ _ _ _ _ _ h₁ _ ↦ ?_⟩ <;>
    simp only [NumberTree.all, compl_apply] at * <;> omega

theorem plus_all : NumberTree.all.Plus :=
  ⟨fun _ _ h ↦ .inr h, fun _ _ _ ↦ .inl (Nat.succ_ne_zero _)⟩

theorem uniform_all : NumberTree.all.Uniform := by
  refine ⟨fun _ _ _ _ h₁ h₂ ↦ ?_, fun _ _ _ _ h₁ h₂ ↦ ?_⟩ <;>
    simp only [NumberTree.all, compl_apply] at * <;> omega

/-- A quantifier that holds at `(0, 0)` and whose row `1` reads absence, presence is *all*. -/
private theorem eq_all (hC : q.RowConvex) (hU : q.Uniform) (h00 : q 0 0) (h10 : ¬ q 1 0)
    (h01 : q 0 1) : q = NumberTree.all := by
  have hT : ∀ {a b}, q a b → ¬ q (a + 1) b ∧ q a (b + 1) := fun h ↦
    let ⟨hl, hr⟩ := hU.homogeneous h h00; ⟨fun h' ↦ h10 (hl.mp h'), hr.mpr h01⟩
  have hcol : ∀ b, q 0 b := fun b ↦ by
    induction b with
    | zero => exact h00
    | succ b ih => exact (hT ih).2
  have h20 : ¬ q 2 0 := fun h ↦
    (hT (hcol 1)).1 (hC (a₁ := 0) (b₁ := 2) (a := 1) (b := 1) (b₂ := 0) rfl rfl zero_le_one
      one_le_two (hcol 2) h)
  have hF : ∀ {a b}, ¬ q a b → ¬ q (a + 1) b ∧ ¬ q a (b + 1) := fun h ↦
    let ⟨hl, hr⟩ := hU.homogeneous_compl h h10; ⟨hl.mpr h20, hr.mpr (hT (hcol 1)).1⟩
  have hrow : ∀ a b, ¬ q (a + 1) b := fun a ↦ by
    induction a with
    | zero => exact fun b ↦ (hT (hcol b)).1
    | succ a ih => exact fun b ↦ (hF (ih b)).1
  funext a b
  cases a with
  | zero => exact propext ⟨fun _ ↦ rfl, fun _ ↦ hcol b⟩
  | succ a => exact propext ⟨fun h ↦ (hrow a b h).elim, fun h ↦ (Nat.succ_ne_zero a h).elim⟩

/-- A quantifier satisfying the postulates that holds at `(0, 0)` is *all* or *no*. -/
private theorem eq_all_or_eq_no (hV : q.Variety) (hC : q.Cont) (hP : q.Plus) (hU : q.Uniform)
    (h00 : q 0 0) : q = NumberTree.all ∨ q = NumberTree.no := by
  by_cases h10 : q 1 0 <;> by_cases h01 : q 0 1
  · have hT : ∀ {a b}, q a b → q (a + 1) b ∧ q a (b + 1) := fun h ↦
      let ⟨hl, hr⟩ := hU.homogeneous h h00; ⟨hl.mpr h10, hr.mpr h01⟩
    have hcol : ∀ b, q 0 b := fun b ↦ by
      induction b with
      | zero => exact h00
      | succ b ih => exact (hT ih).2
    have hall : ∀ a b, q a b := fun a ↦ by
      induction a with
      | zero => exact hcol
      | succ a ih => exact fun b ↦ (hT (ih b)).1
    obtain ⟨a, b, hq⟩ := hV.exists_not_apply
    exact (hq (hall a b)).elim
  · right
    have := eq_all (q := q.innerNeg) hC.rowConvex.innerNeg hU.innerNeg h00 h01 h10
    rw [← innerNeg_innerNeg q, this, innerNeg_all]
  · exact .inl (eq_all hC.rowConvex hU h00 h10 h01)
  · exact ((hP.noDeadlock h00).elim h10 h01).elim

/-- The quantifiers with variety that satisfy CONT, PLUS and UNIF are exactly *all*, *some*,
*no* and *not all*. -/
theorem variety_cont_plus_uniform_iff :
    q.Variety ∧ q.Cont ∧ q.Plus ∧ q.Uniform ↔
      q = NumberTree.all ∨ q = NumberTree.some ∨ q = NumberTree.no ∨ q = NumberTree.notAll := by
  constructor
  · rintro ⟨hV, hC, hP, hU⟩
    by_cases h00 : q 0 0
    · exact (eq_all_or_eq_no hV hC hP hU h00).imp_right fun h ↦ .inr (.inl h)
    · rcases eq_all_or_eq_no hV.compl hC.compl hP.compl hU.compl h00 with h | h
      · exact .inr (.inr (.inr (by rw [← compl_compl q, h, compl_all])))
      · exact .inr (.inl (by rw [← compl_compl q, h, compl_no]))
  · have hV : NumberTree.no.Variety := variety_all.innerNeg
    have hC : NumberTree.no.Cont := cont_all.innerNeg
    have hP : NumberTree.no.Plus := plus_all.innerNeg
    have hU : NumberTree.no.Uniform := uniform_all.innerNeg
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨variety_all, cont_all, plus_all, uniform_all⟩
    · exact ⟨hV.compl, hC.compl, hP.compl, hU.compl⟩
    · exact ⟨hV, hC, hP, hU⟩
    · exact ⟨variety_all.compl, cont_all.compl, plus_all.compl, uniform_all.compl⟩

/-- *At least two* is not uniform. -/
theorem not_uniform_two_le : ¬ Uniform fun _ b ↦ 2 ≤ b := fun h ↦ by
  have := (h.homogeneous_compl (a₁ := 0) (b₁ := 0) (a₂ := 0) (b₂ := 1) (by simp [compl_apply])
    (by simp [compl_apply])).2
  simp [compl_apply] at this

end NumberTree

end Quantifier
