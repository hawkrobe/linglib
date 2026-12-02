module

public import Linglib.Semantics.Quantifier.Invariance
public import Linglib.Semantics.Quantifier.Invariants
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.UpperLower.Basic
public import Linglib.Core.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card
public import Linglib.Core.Logic.Function.DependsOn
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Finite.Sum

/-!
# The tree of numbers

This file defines quantifiers on van Benthem's tree of numbers. A conservative quantifier that is
invariant under permutations of the universe holds of finite sets `A` and `B` according to the
two numbers `a = |A \ B|` and `b = |A ∩ B|` alone, so it is a set of points `(a, b)`. The points
with `a + b = n` form the `n`-th row of the tree, the ways of splitting an `n`-element `A`.

On this representation inner negation, which negates the scope, swaps the two coordinates, and
outer negation is the complement. The four corners of the square of opposition are *all*,
*some*, *no* and *not all*, and the two negations carry each corner to its neighbours.

Van Benthem's postulates of variety, continuity, absence of deadlock and uniformity are each
invariant under both negations. That symmetry carries the verification of the postulates, and the
proof that the corners are the only quantifiers satisfying them, from *all* to the other three.

A tree is read as a determiner denotation on a universe by `toDet`, and the tree of a determiner
denotation is read off by `ofDet`; the two form a Galois connection. The trees are exactly the
conservative determiner denotations that are the same on every finite universe, which is proved
in `Quantifier/Global.lean`.

## Main definitions

* `Quantifier.NumberTree`: a quantifier as a relation between `|A \ B|` and `|A ∩ B|`.
* `Quantifier.NumberTree.toDet`: the determiner denotation of a tree on a universe.
* `Quantifier.NumberTree.ofDet`: the tree of a determiner denotation on a finite universe.
* `Quantifier.NumberTree.cardinal`: the tree of a set of numbers, which holds according to `|A ∩ B|`
  alone.

## Main results

* `Quantifier.NumberTree.variety_cont_plus_uniform_iff`: the quantifiers that satisfy the four
  postulates are the four corners of the square of opposition.
* `Quantifier.NumberTree.ofDet_iff`: a conservative, permutation-invariant determiner denotation
  holds of `A` and `B` exactly when its tree holds of `|A \ B|` and `|A ∩ B|`.
* `Quantifier.NumberTree.gc_ofDet_toDet`: reading a tree off a determiner denotation and reading it
  back form a Galois connection.
* `Quantifier.NumberTree.scopeMonotone_cardinal_iff`: a cardinal quantifier is scope monotone if and
  only if its set of numbers is an upper set.

## Implementation notes

A tree is a relation between two numbers, `ℕ → ℕ → Prop`, and not a set of pairs of numbers. It is
defined by saying when it holds of `a` and `b`, it is decided by a `DecidableRel` instance, and
its inner negation exchanges the two arguments. As a set of pairs, `toDet` would be the preimage
of the tree under the map taking a restrictor and a scope to their two sizes; that map is written
out in `toDet` and in `range_toDet`.

Sizes are `Set.ncard`, which is `0` on an infinite set, so the theorems that relate a tree to a
determiner denotation assume a finite universe.

`Variety` asks only that the quantifier hold somewhere and fail somewhere. Van Benthem's VAR is
stronger in both of its versions, so results assuming `Variety` apply under VAR. His paper asks
for a presence and an absence among the points `(0, 0)`, `(1, 0)` and `(0, 1)`, and the book's
chapter on quantifiers, which restates the tree and the postulates, asks for both in every row
below the top.

Continuity, absence of deadlock and uniformity each treat presence and absence of the quantifier
alike. Each is stated as a condition on presence (`RowConvex`, `NoDeadlock`, `Homogeneous`) that
is imposed on the quantifier and on its complement.

## TODO

* Prove that on a universe of `n` individuals `ofDet` is a bijection from the conservative,
  quantity-invariant quantifiers onto the sets of points in rows `0` to `n`, which with
  `card_powerset_points` gives van Benthem's count, the one `KeenanStavi1986.card_logical`
  proves in the coordinates `(|A|, |A ∩ B|)`.

## References

* [keenan-stavi-1986]
* [peters-westerstahl-2006]
* [van-benthem-1984]
* [van-benthem-1986]
-/

@[expose] public section

namespace Quantifier

/-- A quantifier on the tree of numbers is a relation between `a = |A \ B|` and `b = |A ∩ B|`. -/
abbrev NumberTree := ℕ → ℕ → Prop

namespace NumberTree

variable {q : NumberTree} {a b : ℕ}

theorem compl_apply : qᶜ a b ↔ ¬ q a b := Iff.rfl

/-! ### Negations and the square of opposition -/

/-- Inner negation negates the scope, which swaps `A \ B` with `A ∩ B`. -/
def innerNeg (q : NumberTree) : NumberTree := fun a b ↦ q b a

@[simp] theorem innerNeg_apply : q.innerNeg a b ↔ q b a := Iff.rfl

@[simp] theorem innerNeg_innerNeg (q : NumberTree) : q.innerNeg.innerNeg = q := rfl

theorem innerNeg_compl (q : NumberTree) : qᶜ.innerNeg = q.innerNegᶜ := rfl

instance [DecidableRel q] : DecidableRel q.innerNeg := fun a b ↦ inferInstanceAs (Decidable (q b a))

instance [DecidableRel q] : DecidableRel qᶜ := fun a b ↦ inferInstanceAs (Decidable ¬ q a b)

/-- The quantifier *all* holds when nothing in `A` lies outside `B`. -/
protected def all : NumberTree := fun a _ ↦ a = 0

/-- The quantifier *some* holds when something in `A` lies in `B`. -/
protected def some : NumberTree := fun _ b ↦ b ≠ 0

/-- The quantifier *no* holds when nothing in `A` lies in `B`. -/
protected def no : NumberTree := fun _ b ↦ b = 0

/-- The quantifier *not all* holds when something in `A` lies outside `B`. -/
protected def notAll : NumberTree := fun a _ ↦ a ≠ 0

instance : DecidableRel NumberTree.all := fun a _ ↦ inferInstanceAs (Decidable (a = 0))
instance : DecidableRel NumberTree.some := fun _ b ↦ inferInstanceAs (Decidable (b ≠ 0))
instance : DecidableRel NumberTree.no := fun _ b ↦ inferInstanceAs (Decidable (b = 0))
instance : DecidableRel NumberTree.notAll := fun a _ ↦ inferInstanceAs (Decidable (a ≠ 0))

theorem innerNeg_all : NumberTree.all.innerNeg = NumberTree.no := rfl

theorem innerNeg_some : NumberTree.some.innerNeg = NumberTree.notAll := rfl

theorem compl_all : NumberTree.allᶜ = NumberTree.notAll := rfl

theorem compl_no : NumberTree.noᶜ = NumberTree.some := rfl

/-! ### Cardinal quantifiers

A cardinal quantifier holds according to `|A ∩ B|` alone: `cardinal s` holds if the number of
members of the restrictor that are in the scope belongs to `s`. The numerals are cardinal. -/

/-- The cardinal quantifier of a set `s` of numbers holds if `|A ∩ B| ∈ s`
([keenan-stavi-1986]). -/
def cardinal (s : Set ℕ) : NumberTree := fun _ b ↦ b ∈ s

@[simp] theorem cardinal_apply {s : Set ℕ} : cardinal s a b ↔ b ∈ s := Iff.rfl

instance {s : Set ℕ} [DecidablePred (· ∈ s)] : DecidableRel (cardinal s) :=
  fun _ b ↦ inferInstanceAs (Decidable (b ∈ s))

theorem cardinal_injective : Function.Injective cardinal :=
  fun _ _ h ↦ Set.ext fun b ↦ iff_of_eq (congrFun (congrFun h 0) b)

@[simp] theorem cardinal_inj {s t : Set ℕ} : cardinal s = cardinal t ↔ s = t :=
  cardinal_injective.eq_iff

theorem cardinal_compl (s : Set ℕ) : cardinal sᶜ = (cardinal s)ᶜ := rfl

theorem cardinal_inter (s t : Set ℕ) : cardinal (s ∩ t) = cardinal s ⊓ cardinal t := rfl

theorem cardinal_union (s t : Set ℕ) : cardinal (s ∪ t) = cardinal s ⊔ cardinal t := rfl

@[simp] theorem cardinal_univ : cardinal Set.univ = ⊤ := rfl

@[simp] theorem cardinal_empty : cardinal ∅ = ⊥ := rfl

/-- `cardinal` as a complete lattice homomorphism from the sets of numbers to the trees. -/
def cardinalHom : CompleteLatticeHom (Set ℕ) NumberTree where
  toFun := cardinal
  map_sInf' S := by funext a b; simp [cardinal, sInf_apply]
  map_sSup' S := by funext a b; simp [cardinal, sSup_apply]

@[simp] theorem coe_cardinalHom : ⇑cardinalHom = cardinal := rfl

/-- A tree is cardinal if and only if it does not depend on `|A \ B|`. -/
theorem mem_range_cardinal_iff : q ∈ Set.range cardinal ↔ ∀ a b, q a b ↔ q 0 b :=
  ⟨by rintro ⟨s, rfl⟩ a b; rfl,
    fun h ↦ ⟨{b | q 0 b}, by funext a b; exact propext (h a b).symm⟩⟩

theorem cardinal_singleton_zero : cardinal {0} = NumberTree.no := rfl

/-- The tree of a relation `c` between `|A ∩ B|` and `|A|` holds at `(a, b)` when `c` relates `b`
to `a + b`, the form in which proportions of the restrictor are stated. -/
def ofSizes (c : ℕ → ℕ → Prop) : NumberTree := fun a b ↦ c b (a + b)

@[simp] theorem ofSizes_apply {c : ℕ → ℕ → Prop} : ofSizes c a b ↔ c b (a + b) := Iff.rfl

instance {c : ℕ → ℕ → Prop} [DecidableRel c] : DecidableRel (ofSizes c) :=
  fun a b ↦ inferInstanceAs (Decidable (c b (a + b)))

/-! ### Rows

Row `n` of the tree lists the ways of splitting `n` members of `A` between `B` and its complement.
A point of the row is given by the number of members inside `B`. -/

/-- The points of row `n` at which a quantifier holds, each given by `|A ∩ B|`. -/
def row (q : NumberTree) [DecidableRel q] (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun b ↦ q (n - b) b

@[simp] theorem mem_row [DecidableRel q] {n : ℕ} {b : Fin (n + 1)} :
    b ∈ q.row n ↔ q (n - b) b := by
  simp [row]

/-! ### Scope monotonicity

Enlarging the scope `B` by an element of `A` moves one individual from `A \ B` to `A ∩ B`, a step
to the right along a row of the tree. -/

/-- A quantifier is scope monotone when a step right along a row preserves truth. -/
def ScopeMonotone (q : NumberTree) : Prop := ∀ a b, q (a + 1) b → q a (b + 1)

/-- A quantifier is scope antitone when a step left along a row preserves truth. -/
def ScopeAntitone (q : NumberTree) : Prop := ∀ a b, q a (b + 1) → q (a + 1) b

theorem ScopeMonotone.compl (h : q.ScopeMonotone) : qᶜ.ScopeAntitone :=
  fun a b h₁ h₂ ↦ h₁ (h a b h₂)

theorem ScopeAntitone.compl (h : q.ScopeAntitone) : qᶜ.ScopeMonotone :=
  fun a b h₁ h₂ ↦ h₁ (h a b h₂)

theorem ScopeMonotone.innerNeg (h : q.ScopeMonotone) : q.innerNeg.ScopeAntitone :=
  fun a b ↦ h b a

theorem ScopeAntitone.innerNeg (h : q.ScopeAntitone) : q.innerNeg.ScopeMonotone :=
  fun a b ↦ h b a

/-- A cardinal quantifier is scope monotone if and only if its set of numbers is an upper set. -/
theorem scopeMonotone_cardinal_iff {s : Set ℕ} : (cardinal s).ScopeMonotone ↔ IsUpperSet s :=
  ⟨fun h _ b hab ha ↦ Nat.le_induction ha (fun n _ hn ↦ h 0 n hn) b hab,
    fun h _ b hb ↦ h (Nat.le_succ b) hb⟩

/-- A cardinal quantifier is scope antitone if and only if its set of numbers is a lower set. -/
theorem scopeAntitone_cardinal_iff {s : Set ℕ} : (cardinal s).ScopeAntitone ↔ IsLowerSet s := by
  rw [← isUpperSet_compl, ← scopeMonotone_cardinal_iff, cardinal_compl]
  exact ⟨ScopeAntitone.compl, fun h ↦ compl_compl (cardinal s) ▸ h.compl⟩

theorem ScopeMonotone.shift (h : q.ScopeMonotone) (k : ℕ) {a b : ℕ} (hq : q (a + k) b) :
    q a (b + k) := by
  induction k generalizing b with
  | zero => exact hq
  | succ k ih =>
    have := ih (h _ _ (by rwa [← Nat.add_assoc] at hq))
    rwa [Nat.add_assoc, Nat.add_comm 1 k] at this

theorem scopeMonotone_ofSizes {c : ℕ → ℕ → Prop} (hc : ∀ p, Monotone (c · p)) :
    (ofSizes c).ScopeMonotone := fun a b h ↦ by
  rw [ofSizes_apply, show a + (b + 1) = a + 1 + b by omega]
  exact hc _ b.le_succ h

theorem scopeAntitone_ofSizes {c : ℕ → ℕ → Prop} (hc : ∀ p, Antitone (c · p)) :
    (ofSizes c).ScopeAntitone := fun a b h ↦ by
  rw [ofSizes_apply, show a + 1 + b = a + (b + 1) by omega]
  exact hc _ b.le_succ h

theorem scopeMonotone_all : NumberTree.all.ScopeMonotone :=
  fun _ _ h ↦ absurd h (Nat.succ_ne_zero _)

theorem scopeAntitone_no : NumberTree.no.ScopeAntitone := scopeMonotone_all.innerNeg

theorem scopeMonotone_some : NumberTree.some.ScopeMonotone := scopeAntitone_no.compl

theorem scopeAntitone_notAll : NumberTree.notAll.ScopeAntitone := scopeMonotone_all.compl

/-! ### Relational conditions

A condition on the relation `Q A B` between sets becomes a condition on the tree once the sets
are replaced by the sizes of the cells of their Venn diagram. -/

/-- A quantifier is asymmetric when `Q A B` excludes `Q B A`. The two share `|A ∩ B|`, and
`|A \ B|` and `|B \ A|` are arbitrary. -/
def Asymmetric (q : NumberTree) : Prop := ∀ a b c, q a c → ¬ q b c

/-- A quantifier is strongly connected when `Q A B` or `Q B A` holds of any two sets. -/
def StronglyConnected (q : NumberTree) : Prop := ∀ a b c, q a c ∨ q b c

/-- A quantifier is irreflexive when `Q A A` never holds. -/
def Irreflexive (q : NumberTree) : Prop := ∀ n, ¬ q 0 n

/-- A quantifier is Euclidean when `Q X Y` and `Q X Z` give `Q Y Z`. Among the cells of the Venn
diagram of `X`, `Y` and `Z`, `p` counts `X ∩ Y ∩ Z`, `x` the rest of `X ∩ Y`, `y` the rest of
`X ∩ Z`, `s` the rest of `X`, `t` the rest of `Y ∩ Z`, and `u` the rest of `Y`. -/
def Euclidean (q : NumberTree) : Prop :=
  ∀ p x y s t u, q (y + s) (p + x) → q (x + s) (p + y) → q (x + u) (p + t)

/-- The only asymmetric quantifier is the empty one. -/
theorem Asymmetric.eq_bot (h : q.Asymmetric) : q = ⊥ :=
  funext₂ fun a c ↦ eq_false fun hq ↦ h a a c hq hq

/-- The only strongly connected quantifier is the universal one. -/
theorem StronglyConnected.eq_top (h : q.StronglyConnected) : q = ⊤ :=
  funext₂ fun a c ↦ eq_true ((h a a c).elim id id)

/-- An irreflexive quantifier for which `Q A B` and `Q B A` give `Q A A` is asymmetric. -/
theorem Irreflexive.asymmetric (hI : q.Irreflexive)
    (hT : ∀ a b c, q a c → q b c → q 0 (a + c)) : q.Asymmetric :=
  fun a b c h₁ h₂ ↦ hI _ (hT a b c h₁ h₂)

/-- A nonempty Euclidean quantifier is universal. -/
theorem Euclidean.eq_top (h : q.Euclidean) (hq : ∃ a b, q a b) : q = ⊤ := by
  obtain ⟨d, c, hdc⟩ := hq
  have h₁ : ∀ t u, q u (c + t) := fun t u ↦ by
    simpa using h c 0 0 d t u (by simpa using hdc) (by simpa using hdc)
  have h₂ : ∀ t u, q (c + u) t := fun t u ↦ by
    have hl : q (2 * c) c := by simpa using h₁ 0 (2 * c)
    have hr : q c (2 * c) := by simpa [two_mul] using h₁ c c
    simpa using h 0 c (2 * c) 0 t u (by simpa using hl) (by simpa using hr)
  refine funext₂ fun a b ↦ eq_true ?_
  simpa using h 0 0 c 0 b a (by simpa using h₂ 0 0) (by simpa using h₁ 0 0)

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

/-! ### Maturity levels -/

/-- The line `a + b = 2 * n` is a maturity level of a tree when the value at `(n, n)` determines
its generated downward triangle, the values at `(n + k, n - k)` determine their downward left lines,
and the values at `(n - k, n + k)` determine their downward right lines ([van-benthem-1984]). -/
def MaturityLevel (q : NumberTree) (n : ℕ) : Prop :=
  (∀ a b, n ≤ a → n ≤ b → (q a b ↔ q n n)) ∧
    (∀ k a, k ≤ n → n + k ≤ a → (q a (n - k) ↔ q (n + k) (n - k))) ∧
    ∀ k b, k ≤ n → n + k ≤ b → (q (n - k) b ↔ q (n - k) (n + k))

/-- A tree reaches a maturity level exactly when, past some threshold, its values depend on the two
counts only up to that threshold. -/
theorem exists_maturityLevel_iff :
    (∃ n, q.MaturityLevel n) ↔
      ∃ n, ∀ a b a' b', min n a = min n a' → min n b = min n b' → (q a b ↔ q a' b') := by
  constructor
  · rintro ⟨n, h₁, h₂, h₃⟩
    have stepA (a a' b : ℕ) (ha : 2 * n ≤ a) (ha' : 2 * n ≤ a') : q a b ↔ q a' b := by
      by_cases hb : n ≤ b
      · exact (h₁ a b (by omega) hb).trans (h₁ a' b (by omega) hb).symm
      · have e : n - (n - b) = b := by omega
        have h := h₂ (n - b) a (by omega) (by omega)
        have h' := h₂ (n - b) a' (by omega) (by omega)
        rw [e] at h h'
        exact h.trans h'.symm
    have stepB (a b b' : ℕ) (hb : 2 * n ≤ b) (hb' : 2 * n ≤ b') : q a b ↔ q a b' := by
      by_cases ha : n ≤ a
      · exact (h₁ a b ha (by omega)).trans (h₁ a b' ha (by omega)).symm
      · have e : n - (n - a) = a := by omega
        have h := h₃ (n - a) b (by omega) (by omega)
        have h' := h₃ (n - a) b' (by omega) (by omega)
        rw [e] at h h'
        exact h.trans h'.symm
    refine ⟨2 * n, fun a b a' b' ha hb ↦ Iff.trans (b := q a' b) ?_ ?_⟩
    · by_cases h : 2 * n ≤ a
      · exact stepA a a' b h (by omega)
      · obtain rfl : a = a' := by omega
        exact .rfl
    · by_cases h : 2 * n ≤ b
      · exact stepB a' b b' h (by omega)
      · obtain rfl : b = b' := by omega
        exact .rfl
  · rintro ⟨n, h⟩
    exact ⟨n, fun _ _ _ _ ↦ h _ _ _ _ (by omega) (by omega), fun _ _ _ _ ↦ h _ _ _ _ (by omega) rfl,
      fun _ _ _ _ ↦ h _ _ _ _ rfl (by omega)⟩

/-! ### Additivity -/

/-- A quantifier is additive when its points are closed under coordinatewise addition. -/
def Additive (q : NumberTree) : Prop :=
  ∀ ⦃a b a' b' : ℕ⦄, q a b → q a' b' → q (a + a') (b + b')

theorem Additive.innerNeg (h : q.Additive) : q.innerNeg.Additive := fun _ _ _ _ h₁ h₂ ↦ h h₁ h₂

theorem additive_all : NumberTree.all.Additive := fun _ _ _ _ h₁ h₂ ↦ by
  simp only [NumberTree.all] at *; omega

theorem additive_notAll : NumberTree.notAll.Additive := fun _ _ _ _ h₁ _ ↦ by
  simp only [NumberTree.notAll] at *; omega

theorem additive_no : NumberTree.no.Additive := additive_all.innerNeg

theorem additive_some : NumberTree.some.Additive := additive_notAll.innerNeg

/-! ### The tree of a determiner denotation

A determiner denotation counts its arguments with `Set.ncard`, which asks for no decidability;
the counts are meaningful when the sets are finite. -/

section OfDet

open Det

variable {α : Type*} {d : Det α} {A B A' B' : Set α}

/-- A determiner denotation has quantity when `d A B` depends only on the sizes of the four cells
of the Venn diagram, `A ∩ B`, `A \ B`, `B \ A` and `(A ∪ B)ᶜ`. -/
def _root_.Quantifier.Det.Quantity (d : Det α) : Prop :=
  ∀ A B A' B' : Set α, (A ∩ B).ncard = (A' ∩ B').ncard → (A \ B).ncard = (A' \ B').ncard →
    (B \ A).ncard = (B' \ A').ncard → (A ∪ B)ᶜ.ncard = (A' ∪ B')ᶜ.ncard → (d A B ↔ d A' B')

open Classical in
private theorem nat_card_fiber (A B : Set α) (p q : Bool) :
    Nat.card {x // (decide (x ∈ A), decide (x ∈ B)) = (p, q)} =
      ((bif p then A else Aᶜ) ∩ (bif q then B else Bᶜ)).ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by cases p <;> cases q <;> simp)

theorem _root_.Quantifier.Det.QuantityInvariant.quantity [Finite α] (h : d.QuantityInvariant) :
    d.Quantity := by
  classical
  intro A B A' B' hTT hTF hFT hFF
  have hFT' : (Aᶜ ∩ B).ncard = (A'ᶜ ∩ B').ncard := by
    rwa [Set.inter_comm, Set.inter_comm A'ᶜ]
  rw [Set.compl_union, Set.compl_union] at hFF
  obtain ⟨e, he⟩ := Equiv.exists_comp_eq_of_card_fiber_eq
    (f := fun x ↦ (decide (x ∈ A'), decide (x ∈ B')))
    (g := fun x ↦ (decide (x ∈ A), decide (x ∈ B)))
    fun ⟨p, q⟩ ↦ by
      rw [nat_card_fiber, nat_card_fiber]
      cases p <;> cases q
      exacts [hFF, hFT', hTF, hTT]
  have hA : e ⁻¹' A' = A := Set.ext fun x ↦ decide_eq_decide.1 (congrArg Prod.fst (congrFun he x))
  have hB : e ⁻¹' B' = B := Set.ext fun x ↦ decide_eq_decide.1 (congrArg Prod.snd (congrFun he x))
  rw [← h e A' B', hA, hB]

private theorem ncard_preimage_perm (σ : Equiv.Perm α) (s : Set α) : (σ ⁻¹' s).ncard = s.ncard :=
  Set.ncard_preimage_of_injective_subset_range σ.injective (by simp)

theorem _root_.Quantifier.Det.Quantity.quantityInvariant (h : d.Quantity) :
    d.QuantityInvariant :=
  fun σ A B ↦ h _ _ A B (ncard_preimage_perm σ (A ∩ B)) (ncard_preimage_perm σ (A \ B))
    (ncard_preimage_perm σ (B \ A)) (ncard_preimage_perm σ (A ∪ B)ᶜ)

/-- A conservative, permutation-invariant determiner denotation on a finite universe depends only
on `|A \ B|` and `|A ∩ B|`. -/
theorem _root_.Quantifier.Det.iff_of_ncard_eq [Finite α] (hC : d.Conservative)
    (hQ : d.QuantityInvariant) (hd : (A \ B).ncard = (A' \ B').ncard)
    (hi : (A ∩ B).ncard = (A' ∩ B').ncard) : d A B ↔ d A' B' := by
  have hA := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
  have hA' := Set.ncard_inter_add_ncard_sdiff_eq_ncard A' B'
  have hc := Set.ncard_add_ncard_compl A
  have hc' := Set.ncard_add_ncard_compl A'
  rw [hC A B, hC A' B']
  refine hQ.quantity _ _ _ _ ?_ ?_ ?_ ?_
  · rwa [Set.inter_eq_right.2 Set.inter_subset_left, Set.inter_eq_right.2 Set.inter_subset_left]
  · rwa [Set.sdiff_self_inter, Set.sdiff_self_inter]
  · rw [Set.sdiff_eq_empty.2 Set.inter_subset_left, Set.sdiff_eq_empty.2 Set.inter_subset_left]
  · rw [Set.union_eq_left.2 Set.inter_subset_left, Set.union_eq_left.2 Set.inter_subset_left]
    omega

/-- A quantity-invariant quantifier on a finite universe holds of sets of the same size alike. -/
theorem _root_.Quantifier.QuantityInvariant.iff_of_ncard_eq [Finite α] {Q : Quantifier α}
    (hQ : Q.QuantityInvariant) {B B' : Set α} (h : B.ncard = B'.ncard) : Q B ↔ Q B' := by
  have hd : Det.QuantityInvariant (fun _ B ↦ Q B : Det α) := fun σ _ B ↦ hQ σ B
  refine hd.quantity Set.univ B Set.univ B' (by simpa) ?_ (by simp) (by simp)
  have := Set.ncard_add_ncard_compl B
  have := Set.ncard_add_ncard_compl B'
  rw [← Set.compl_eq_univ_sdiff, ← Set.compl_eq_univ_sdiff]
  omega

/-- A conservative permutation-invariant determiner denotation that is asymmetric fails of `A` and
`B` when `A \ B` and `B \ A` have the same size. -/
theorem _root_.Quantifier.Det.not_apply_of_asymm [Finite α] (hC : d.Conservative)
    (hQ : d.QuantityInvariant) [Std.Asymm d] (h : (A \ B).ncard = (B \ A).ncard) : ¬ d A B :=
  fun hd ↦ Std.Asymm.asymm A B hd ((Det.iff_of_ncard_eq hC hQ h (by rw [Set.inter_comm])).1 hd)

/-- The tree of a determiner denotation holds of `(a, b)` when the denotation holds of some `A`
and `B` with `|A \ B| = a` and `|A ∩ B| = b`. -/
def ofDet (d : Det α) : NumberTree := fun a b ↦
  ∃ A B : Set α, (A \ B).ncard = a ∧ (A ∩ B).ncard = b ∧ d A B

/-- A conservative, permutation-invariant determiner denotation on a finite universe holds of `A`
and `B` exactly when its tree holds of `|A \ B|` and `|A ∩ B|`. -/
theorem ofDet_iff [Finite α] (hC : d.Conservative) (hQ : d.QuantityInvariant) (A B : Set α) :
    ofDet d (A \ B).ncard (A ∩ B).ncard ↔ d A B :=
  ⟨fun ⟨_, _, hd, hi, h⟩ ↦ (Det.iff_of_ncard_eq hC hQ hd hi).mp h, fun h ↦ ⟨A, B, rfl, rfl, h⟩⟩

/-- The determiner denotation of a tree holds of `A` and `B` when the tree holds of `|A \ B|` and
`|A ∩ B|`. -/
def toDet (q : NumberTree) : Det α := fun A B ↦ q (A \ B).ncard (A ∩ B).ncard

theorem toDet_apply (q : NumberTree) (A B : Set α) :
    q.toDet A B ↔ q (A \ B).ncard (A ∩ B).ncard := Iff.rfl

theorem ofDet_le_iff_le_toDet {q : NumberTree} : ofDet d ≤ q ↔ d ≤ q.toDet :=
  ⟨fun h A B hd ↦ h _ _ ⟨A, B, rfl, rfl, hd⟩, fun h _ _ ⟨A, B, ha, hb, hd⟩ ↦ ha ▸ hb ▸ h A B hd⟩

/-- Reading the tree off a determiner denotation and reading a tree back as a determiner denotation
form a Galois connection. -/
theorem gc_ofDet_toDet : GaloisConnection (ofDet (α := α)) toDet :=
  fun _ _ ↦ ofDet_le_iff_le_toDet

theorem le_toDet_ofDet (d : Det α) : d ≤ (ofDet d).toDet := gc_ofDet_toDet.le_u_l d

/-- A conservative, permutation-invariant determiner denotation on a finite universe is the
determiner denotation of its tree. -/
theorem toDet_ofDet [Finite α] (hC : d.Conservative) (hQ : d.QuantityInvariant) :
    (ofDet d).toDet = d :=
  funext₂ fun A B ↦ propext (ofDet_iff hC hQ A B)

@[simp] theorem toDet_inf (q r : NumberTree) : (q ⊓ r).toDet = (q.toDet ⊓ r.toDet : Det α) := rfl

@[simp] theorem toDet_sup (q r : NumberTree) : (q ⊔ r).toDet = (q.toDet ⊔ r.toDet : Det α) := rfl

@[simp] theorem toDet_top : (⊤ : NumberTree).toDet = (⊤ : Det α) := rfl

@[simp] theorem toDet_bot : (⊥ : NumberTree).toDet = (⊥ : Det α) := rfl

/-- `toDet` as a complete lattice homomorphism from the trees to the determiner denotations. -/
def toDetHom : CompleteLatticeHom NumberTree (Det α) where
  toFun := toDet
  map_sInf' S := by funext A B; simp [toDet, sInf_apply]
  map_sSup' S := by funext A B; simp [toDet, sSup_apply]

@[simp] theorem coe_toDetHom : ⇑(toDetHom (α := α)) = toDet := rfl

@[simp] theorem toDet_compl (q : NumberTree) : qᶜ.toDet = (q.toDetᶜ : Det α) := rfl

@[simp] theorem toDet_innerNeg (q : NumberTree) :
    q.innerNeg.toDet = (q.toDet : Det α).innerNeg := by
  funext A B; simp only [toDet, innerNeg_apply, Det.innerNeg, Set.sdiff_compl]; rfl

/-- On a finite universe the determiner denotation of a decidable tree is decidable at decidable
arguments. -/
instance toDet.decidable [Fintype α] (q : NumberTree) [DecidableRel q] (A B : Set α)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] : Decidable (q.toDet A B) :=
  decidable_of_iff (q (A \ B).toFinset.card (A ∩ B).toFinset.card) <| by
    rw [toDet_apply, Set.ncard_eq_toFinset_card' (A \ B), Set.ncard_eq_toFinset_card' (A ∩ B)]

/-- The determiner denotation of a tree is conservative. -/
theorem conservative_toDet (q : NumberTree) : (q.toDet : Det α).Conservative := fun A B ↦ by
  rw [toDet_apply, toDet_apply, Set.sdiff_self_inter, Set.inter_eq_right.2 Set.inter_subset_left]

theorem quantity_toDet (q : NumberTree) : (q.toDet : Det α).Quantity :=
  fun _ _ _ _ hi hd _ _ ↦ by rw [toDet_apply, toDet_apply, hi, hd]

theorem quantityInvariant_toDet (q : NumberTree) : (q.toDet : Det α).QuantityInvariant :=
  (quantity_toDet q).quantityInvariant

/-- The determiner denotation of a tree is unchanged by pulling back along an injection whose
range contains the restrictor. -/
theorem toDet_preimage {β : Type*} {f : α → β} (hf : f.Injective) {A : Set β} (B : Set β)
    (hA : A ⊆ Set.range f) (q : NumberTree) : q.toDet (f ⁻¹' A) (f ⁻¹' B) ↔ q.toDet A B := by
  rw [toDet_apply, toDet_apply, ← Set.preimage_sdiff, ← Set.preimage_inter,
    Set.ncard_preimage_of_injective_subset_range hf (Set.sdiff_subset.trans hA),
    Set.ncard_preimage_of_injective_subset_range hf (Set.inter_subset_left.trans hA)]

/-! ### Cardinal determiner denotations -/

/-- A determiner denotation is cardinal when it depends only on `|A ∩ B|`: `d A B ↔ d A' B'`
whenever `A ∩ B` and `A' ∩ B'` have the same number of members ([keenan-stavi-1986]). -/
def _root_.Quantifier.Det.Cardinal (d : Det α) : Prop :=
  ∀ A B A' B' : Set α, (A ∩ B).ncard = (A' ∩ B').ncard → (d A B ↔ d A' B')

theorem _root_.Quantifier.Det.Cardinal.intersective (h : d.Cardinal) : d.Intersective :=
  fun _ _ _ _ he ↦ h _ _ _ _ (by rw [he])

theorem _root_.Quantifier.Det.Cardinal.quantityInvariant (h : d.Cardinal) :
    d.QuantityInvariant :=
  fun σ A B ↦ h _ _ _ _ (by rw [← Set.preimage_inter]; exact ncard_preimage_perm σ (A ∩ B))

theorem cardinal_toDet_cardinal (s : Set ℕ) : ((cardinal s).toDet : Det α).Cardinal :=
  fun _ _ _ _ h ↦ by rw [toDet_apply, toDet_apply, cardinal_apply, cardinal_apply, h]

/-- A determiner denotation is cardinal if and only if it is the determiner denotation of the
cardinal quantifier of some set of numbers. -/
theorem _root_.Quantifier.Det.cardinal_iff_exists_toDet :
    d.Cardinal ↔ ∃ s : Set ℕ, (cardinal s).toDet = d :=
  ⟨fun h ↦ ⟨{n | ∃ A B : Set α, (A ∩ B).ncard = n ∧ d A B}, funext₂ fun A B ↦ propext
      ⟨fun ⟨_, _, he, hd⟩ ↦ (h _ _ _ _ he).1 hd, fun hd ↦ ⟨A, B, rfl, hd⟩⟩⟩,
    fun ⟨s, hs⟩ ↦ hs ▸ cardinal_toDet_cardinal s⟩

/-- On a finite universe the cardinal determiner denotations are the intersective,
permutation-invariant ones ([keenan-stavi-1986], [peters-westerstahl-2006]). -/
theorem _root_.Quantifier.Det.cardinal_iff_intersective_and_quantityInvariant [Finite α] :
    d.Cardinal ↔ d.Intersective ∧ d.QuantityInvariant :=
  ⟨fun h ↦ ⟨h.intersective, h.quantityInvariant⟩, fun ⟨hi, hq⟩ A B A' B' h ↦
    hi.iff_inter_univ.trans <|
      (Det.iff_of_ncard_eq hi.conservative hq (by simp) (by simpa using h)).trans
        hi.iff_inter_univ.symm⟩

/-- The determiner denotations of the trees of numbers are the determiner denotations that depend
only on `|A \ B|` and `|A ∩ B|`. -/
theorem range_toDet :
    Set.range (toDet : NumberTree → Det α) =
      Det.invariants fun ((A, B) : Set α × Set α) ↦ ((A \ B).ncard, (A ∩ B).ncard) := by
  ext d
  rw [SetLike.mem_coe, Det.mem_invariants_iff_exists]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨fun p ↦ q p.1 p.2, fun A B ↦ hq ▸ Iff.rfl⟩,
    fun ⟨p, hp⟩ ↦ ⟨fun a b ↦ p (a, b), funext₂ fun A B ↦ propext (hp A B).symm⟩⟩

/-- Enlarging the scope from `B` to `B'` moves the `k` members of `A` in `B' \ B` from outside the
scope to inside it. -/
theorem exists_ncard_eq_add_of_subset [Finite α] (A : Set α) {B B' : Set α} (hB : B ⊆ B') :
    ∃ k, (A \ B).ncard = (A \ B').ncard + k ∧ (A ∩ B').ncard = (A ∩ B).ncard + k := by
  refine ⟨((A \ B) ∩ B').ncard, ?_, ?_⟩
  · have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (A \ B) B'
    have e : (A \ B) \ B' = A \ B' := by ext x; have := @hB x; grind
    rw [e] at h
    omega
  · have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (A ∩ B') B
    have e₁ : A ∩ B' ∩ B = A ∩ B := by ext x; have := @hB x; grind
    have e₂ : (A ∩ B') \ B = (A \ B) ∩ B' := by ext; grind
    rw [e₁, e₂] at h
    omega

theorem ScopeMonotone.toDet [Finite α] {q : NumberTree} (h : q.ScopeMonotone) :
    (q.toDet : Det α).ScopeMonotone := by
  intro A B B' hB hq
  obtain ⟨k, h₁, h₂⟩ := exists_ncard_eq_add_of_subset A hB
  rw [toDet_apply, h₁] at hq
  rw [toDet_apply, h₂]
  exact h.shift k hq

theorem ScopeAntitone.toDet [Finite α] {q : NumberTree} (h : q.ScopeAntitone) :
    (q.toDet : Det α).ScopeAntitone :=
  fun A _ _ hB hq ↦ Classical.byContradiction fun hn ↦ h.compl.toDet A hB hn hq

end OfDet

/-! ### Counting quantifiers -/

/-- The points of rows `0` to `n` of the tree, each given with its row. -/
def points (n : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) := (Finset.range (n + 1)).sigma Finset.antidiagonal

theorem card_points (n : ℕ) : (points n).card = (n + 1) * (n + 2) / 2 := by
  have h : ∀ n, (∑ k ∈ Finset.range (n + 1), (k + 1)) * 2 = (n + 1) * (n + 2) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [points, Finset.card_sigma, Finset.sum_congr rfl fun k _ ↦ Finset.Nat.card_antidiagonal k,
    ← h n, Nat.mul_div_cancel _ two_pos]

/-- There are `2 ^ ((n + 1) * (n + 2) / 2)` sets of points in rows `0` to `n`. -/
theorem card_powerset_points (n : ℕ) :
    (points n).powerset.card = 2 ^ ((n + 1) * (n + 2) / 2) := by
  rw [Finset.card_powerset, card_points]

/-! ### Constant rows and the individuals a quantifier depends on -/

/-- A quantifier is constant on the `n`-th row when whether it holds of an `n`-element restrictor
does not depend on the scope. -/
def ConstantOnRow (q : NumberTree) (n : ℕ) : Prop :=
  ∀ a b a' b', a + b = n → a' + b' = n → (q a b ↔ q a' b')

/-- A quantifier is constant on rows `0` to `n` when, on a universe of `n` individuals, it does
not depend on its arguments at all. -/
def ConstantBelow (q : NumberTree) (n : ℕ) : Prop :=
  ∀ a b a' b', a + b ≤ n → a' + b' ≤ n → (q a b ↔ q a' b')

theorem not_constantOnRow_iff {n : ℕ} :
    ¬ q.ConstantOnRow n ↔ ∃ a b, a + b + 1 = n ∧ ¬ (q (a + 1) b ↔ q a (b + 1)) := by
  refine ⟨fun h ↦ by_contra fun hn ↦ h ?_,
    fun ⟨a, b, hab, h⟩ hc ↦ h (hc _ _ _ _ (by omega) (by omega))⟩
  simp only [not_exists, not_and, not_not] at hn
  have key : ∀ b ≤ n, (q (n - b) b ↔ q n 0) := fun b hb ↦ by
    induction b with
    | zero => rfl
    | succ b ih =>
      have := hn (n - (b + 1)) b (by omega)
      rw [show n - (b + 1) + 1 = n - b by omega] at this
      exact this.symm.trans (ih (by omega))
  intro a b a' b' h h'
  rw [show a = n - b by omega, show a' = n - b' by omega, key b (by omega), key b' (by omega)]

theorem not_constantBelow_iff {n : ℕ} :
    ¬ q.ConstantBelow n ↔
      ∃ a b, a + b + 1 ≤ n ∧ (¬ (q (a + 1) b ↔ q a b) ∨ ¬ (q a (b + 1) ↔ q a b)) := by
  refine ⟨fun h ↦ by_contra fun hn ↦ h ?_, fun ⟨a, b, hab, h⟩ hc ↦ h.elim
    (· (hc _ _ _ _ (by omega) (by omega))) (· (hc _ _ _ _ (by omega) (by omega)))⟩
  simp only [not_exists, not_and, not_or, not_not] at hn
  have h0 : ∀ b ≤ n, (q 0 b ↔ q 0 0) := fun b hb ↦ by
    induction b with
    | zero => rfl
    | succ b ih => exact (hn 0 b (by omega)).2.trans (ih (by omega))
  have ha : ∀ a b, a + b ≤ n → (q a b ↔ q 0 b) := fun a b h ↦ by
    induction a with
    | zero => rfl
    | succ a ih => exact (hn a b (by omega)).1.trans (ih (by omega))
  intro a b a' b' h h'
  rw [ha a b h, ha a' b' h', h0 b (by omega), h0 b' (by omega)]

section Dependence

variable {α : Type*} [Finite α]

private theorem toDet_iff_of_ncard {A B : Set α} {n b : ℕ} (hA : A.ncard = n)
    (hAB : (A ∩ B).ncard = b) : q.toDet A B ↔ q (n - b) b := by
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
  rw [toDet_apply, hAB, show (A \ B).ncard = n - b by omega]

theorem toDet_some_iff {A B : Set α} : NumberTree.some.toDet A B ↔ (A ∩ B).Nonempty := by
  rw [toDet_apply, NumberTree.some, ne_eq, Set.ncard_eq_zero, ← ne_eq,
    ← Set.nonempty_iff_ne_empty]

theorem toDet_no_iff {A B : Set α} : NumberTree.no.toDet A B ↔ ¬ (A ∩ B).Nonempty := by
  rw [← toDet_some_iff, ← compl_no, toDet_compl]; exact not_not.symm

theorem toDet_all_iff {A B : Set α} : NumberTree.all.toDet A B ↔ A ⊆ B := by
  rw [toDet_apply, NumberTree.all, Set.ncard_eq_zero, Set.sdiff_eq_empty]

/-- The determiner denotation of a tree depends on whether an individual is in its scope only if
the individual is in its restrictor and the tree is not constant on the restrictor's row. -/
theorem dependsOn_toDet_compl_singleton_iff (A : Set α) (e : α) :
    Set.DependsOn (q.toDet A) {e}ᶜ ↔ (e ∈ A → q.ConstantOnRow A.ncard) := by
  rw [Set.dependsOn_iff_forall_mem]
  refine ⟨fun hdep hA ↦ by_contra fun hc ↦ ?_, fun h D D' hD ↦ propext ?_⟩
  · obtain ⟨a, b, hab, hq⟩ := not_constantOnRow_iff.1 hc
    obtain ⟨S, hS, hSb⟩ := Set.exists_subset_card_eq (s := A \ {e}) (n := b)
      (by have := Set.ncard_sdiff_singleton_add_one hA; omega)
    have heS : e ∉ S := fun h ↦ (hS h).2 rfl
    have h₁ : (A ∩ S).ncard = b := by
      rw [Set.inter_eq_right.2 fun _ h ↦ (hS h).1, hSb]
    have h₂ : (A ∩ insert e S).ncard = b + 1 := by
      rw [Set.inter_eq_right.2 (Set.insert_subset hA fun _ h ↦ (hS h).1),
        Set.ncard_insert_of_notMem heS, hSb]
    have hagree : ∀ i ∈ ({e}ᶜ : Set α), i ∈ S ↔ i ∈ insert e S :=
      fun i hi ↦ (or_iff_right hi).symm
    have e₁ : q.toDet A S ↔ q (a + 1) b := by
      rw [toDet_iff_of_ncard rfl h₁, ← hab, show a + b + 1 - b = a + 1 by omega]
    have e₂ : q.toDet A (insert e S) ↔ q a (b + 1) := by
      rw [toDet_iff_of_ncard rfl h₂, ← hab, show a + b + 1 - (b + 1) = a by omega]
    exact hq (e₁.symm.trans ((Iff.of_eq (hdep hagree)).trans e₂))
  · by_cases hA : e ∈ A
    · rw [toDet_apply, toDet_apply]
      have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A D
      have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A D'
      exact h hA _ _ _ _ (by omega) (by omega)
    · have hs : ∀ P : Prop → Prop, {x | x ∈ A ∧ P (x ∈ D)} = {x | x ∈ A ∧ P (x ∈ D')} := fun P ↦
        Set.ext fun x ↦ by
          by_cases hx : x = e
          · subst hx; simp [hA]
          · simp only [Set.mem_ofPred_eq, hD x hx]
      rw [toDet_apply, toDet_apply]
      exact Iff.of_eq (congrArg₂ q (congrArg Set.ncard (hs Not)) (congrArg Set.ncard (hs id)))

omit [Finite α] in
/-- The determiner denotation of a tree depends on its restrictor, by conservativity. -/
theorem dependsOn_toDet (q : NumberTree) (A : Set α) : Set.DependsOn (q.toDet A) A :=
  fun B ↦ propext (conservative_toDet q A B).symm

/-- The restrictor is the least set the determiner denotation of a tree depends on, when the tree
is not constant on the restrictor's row. -/
theorem isLeast_dependsOn_toDet {A : Set α} (hq : ¬ q.ConstantOnRow A.ncard) :
    IsLeast {s | Set.DependsOn (q.toDet A) s} A :=
  ⟨dependsOn_toDet q A, fun _ hs e he ↦ by_contra fun hes ↦ hq <|
    (dependsOn_toDet_compl_singleton_iff A e).1 (hs.mono (Set.subset_compl_singleton_iff.2 hes)) he⟩

theorem exists_not_dependsOn_toDet_restrictor_iff (e : α) :
    (∃ B, ¬ Set.DependsOn (fun A ↦ q.toDet A B) {e}ᶜ) ↔ ¬ q.ConstantBelow (Nat.card α) := by
  simp only [Set.dependsOn_iff_forall_mem]
  refine ⟨fun ⟨B, hB⟩ hc ↦ hB fun A A' _ ↦ propext ?_, fun hc ↦ ?_⟩
  · show q.toDet A B ↔ q.toDet A' B
    rw [toDet_apply, toDet_apply]
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A' B
    have := Set.ncard_le_card A
    have := Set.ncard_le_card A'
    exact hc _ _ _ _ (by omega) (by omega)
  obtain ⟨a, b, hab, hq⟩ := not_constantBelow_iff.1 hc
  obtain ⟨T, hT, hTn⟩ := Set.exists_subset_card_eq (s := Set.univ \ {e}) (n := a + b)
    (by have := Set.ncard_sdiff_singleton_add_one (Set.mem_univ e)
        rw [Set.ncard_univ] at this; omega)
  obtain ⟨S, hST, hSb⟩ := Set.exists_subset_card_eq (s := T) (n := b) (by omega)
  have heT : e ∉ T := fun h ↦ (hT h).2 rfl
  have heS : e ∉ S := fun h ↦ heT (hST h)
  have hA' : (insert e T).ncard = a + b + 1 := by rw [Set.ncard_insert_of_notMem heT, hTn]
  have hagree : ∀ i ∈ ({e}ᶜ : Set α), i ∈ T ↔ i ∈ insert e T :=
    fun i hi ↦ (or_iff_right hi).symm
  rcases hq with hq | hq
  · refine ⟨S, fun hdep ↦ hq ?_⟩
    have h₁ : (T ∩ S).ncard = b := by rw [Set.inter_eq_right.2 hST, hSb]
    have h₂ : (insert e T ∩ S).ncard = b := by
      rw [Set.inter_eq_right.2 (hST.trans (Set.subset_insert e T)), hSb]
    have e₁ : q.toDet T S ↔ q a b := by
      rw [toDet_iff_of_ncard hTn h₁, show a + b - b = a by omega]
    have e₂ : q.toDet (insert e T) S ↔ q (a + 1) b := by
      rw [toDet_iff_of_ncard hA' h₂, show a + b + 1 - b = a + 1 by omega]
    exact e₂.symm.trans ((Iff.of_eq (hdep hagree)).symm.trans e₁)
  · refine ⟨insert e S, fun hdep ↦ hq ?_⟩
    have h₁ : (T ∩ insert e S).ncard = b := by
      rw [Set.inter_insert_of_notMem heT, Set.inter_eq_right.2 hST, hSb]
    have h₂ : (insert e T ∩ insert e S).ncard = b + 1 := by
      rw [Set.inter_eq_right.2 (Set.insert_subset_insert hST), Set.ncard_insert_of_notMem heS, hSb]
    have e₁ : q.toDet T (insert e S) ↔ q a b := by
      rw [toDet_iff_of_ncard hTn h₁, show a + b - b = a by omega]
    have e₂ : q.toDet (insert e T) (insert e S) ↔ q a (b + 1) := by
      rw [toDet_iff_of_ncard hA' h₂, show a + b + 1 - (b + 1) = a by omega]
    exact e₂.symm.trans ((Iff.of_eq (hdep hagree)).symm.trans e₁)

end Dependence

end NumberTree

end Quantifier
