module

public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring

/-!
# The tree of numbers

This file defines quantifiers on van Benthem's tree of numbers. A conservative determiner
denotation that is invariant under permutations of the universe holds of finite sets `A` and `B`
according to `a = |A \ B|` and `b = |A ∩ B|` alone, so it is a relation between two numbers. The
points `(a, b)` with `a + b = n` form the `n`-th row of the tree. Inner negation exchanges the
two coordinates and outer negation is the complement.

## Main definitions

* `Quantifier.NumberTree`: a quantifier as a relation between `|A \ B|` and `|A ∩ B|`.
* `Quantifier.NumberTree.innerNeg`: the inner negation of a tree, which exchanges its arguments.
* `Quantifier.NumberTree.cardinal`: the tree of a set of numbers, which holds according to
  `|A ∩ B|` alone.
* `Quantifier.NumberTree.ScopeMonotone`: a tree is scope monotone if a step right along a row
  preserves it.

## Main results

* `Quantifier.NumberTree.scopeMonotone_cardinal_iff`: a cardinal quantifier is scope monotone if
  and only if its set of numbers is an upper set.
* `Quantifier.NumberTree.Asymmetric.eq_bot`: the only asymmetric tree is the empty one.

## Implementation notes

A tree is a relation between two numbers, `ℕ → ℕ → Prop`, and not a set of pairs of numbers. It is
defined by saying when it holds of `a` and `b`, it is decided by a `DecidableRel` instance, and
its inner negation exchanges the two arguments.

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

/-- The inner negation of a tree exchanges `|A \ B|` and `|A ∩ B|`. -/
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

/-- `q.row n` is the set of the points of row `n` at which `q` holds, each given by `|A ∩ B|`. -/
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

/-! ### Counting quantifiers -/

/-- `points n` is the set of the points of rows `0` to `n` of the tree, each given with its row. -/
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

end NumberTree

end Quantifier
