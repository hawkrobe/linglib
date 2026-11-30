module

public import Linglib.Phonology.OptimalityTheory.Typology
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fintype.Perm
public import Linglib.Core.GroupTheory.Perm.MinOn
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Elementary ranking conditions

This file defines Prince's elementary ranking conditions (ERCs). An ERC records, for a desired
winner against a competitor, which constraints prefer the winner, which prefer the loser, and
which are indifferent. A ranking satisfies an ERC when some constraint preferring the winner
dominates every constraint preferring the loser, so that a candidate is optimal under a ranking
exactly when the ranking satisfies its ERC against every competitor.

## Main definitions

* `ERCVal`, `ERC ι`: the values `W`, `L`, and `e`, and sign vectors over the constraints `ι`.
* `ERC.SatisfiedBy r α`: the ranking `r` satisfies the ERC `α`; `ERC.linearExtensions E` is
  the set of rankings satisfying every ERC in a finite set `E`.
* `ERC.W`, `ERC.L`, `ERC.support`: the winner-preferring, loser-preferring, and non-neutral
  constraints of an ERC.
* `ERC.IsTrivial`, `ERC.IsContradictory`, `ERC.IsSimple`: an ERC with no `L`, one with an `L`
  and no `W`, and one with exactly one `W` and one `L`.
* `ercOfProfiles`, `simpleERC`: the ERC of a winner and a loser given by their
  violation vectors, of two candidates of a tableau, and of a single domination `i ≫ j`.

## Main statements

* `ERC.satisfiedBy_iff_dominance`: a ranking satisfies an ERC iff every `L`-constraint is
  dominated by some `W`-constraint.
* `ERC.satisfiedBy_iff_lead`: a ranking satisfies an ERC iff its earliest non-neutral
  constraint, when one exists, is a `W`.
* `ERC.SatisfiedBy.mono`: raising coordinates in the order `L ≤ e ≤ W` weakens an ERC.
* `ERC.trivial_satisfiedBy`: an ERC with no `L` holds under every ranking.
* `ERC.linearExtensions_singleton_subset_iff`: given a `W` in the entailing ERC and an `L` in
  the entailed one, entailment between single ERCs is the coordinatewise order.
* `ERC.card_filter_satisfiedBy_mul_card`: the rankings satisfying an ERC with a non-neutral
  constraint are the fraction `|W| / |W ∪ L|` of all rankings.
* `ERC.not_satisfiedBy_neg`: an ERC with a non-neutral constraint and its negative hold under
  no common ranking.
* `satisfiedBy_ercOfProfiles_iff_le`: a ranking satisfies the ERC of a winner and a loser iff
  the winner's violations, read in the order of the ranking, are lexicographically at most the
  loser's.
* `Ranking.Enumeration.mem_optimal_iff_satisfiedBy`: a candidate is optimal under a ranking iff
  the ranking satisfies its ERC against every competitor.

## Implementation notes

* `ERCVal` is mathlib's `SignType`, with `W = 1`, `L = -1`, and `e = 0`, so that
  `ercOfProfiles` is a coordinatewise `SignType.sign`, Prince's negative of an ERC is `-α`, and
  satisfaction and the classes of ERCs are decidable through the instances of `SignType`.
* `ERC.IsTrivial` requires that an ERC have no `L`, Prince's class `W*`, whereas Prince calls
  an ERC trivial when it lacks a `W` or an `L`.
* Consistency and entailment of ERC sets have no definitions of their own: a finite set `E` is
  consistent when `ERC.linearExtensions E` is nonempty, and `E` entails `E'` when
  `ERC.linearExtensions E ⊆ ERC.linearExtensions E'`.
* `ERC.satisfiedBy_iff_exists_dominant`, Prince's `∃∀` form, requires a constraint to exist,
  as Prince assumes, since over no constraints the `∀∃` form holds vacuously and the `∃∀`
  form fails.

## TODO

Prince's fusion calculus has its first result here, that a ranking satisfying two ERCs satisfies
their fusion (`ERC.SatisfiedBy.fuse`). Its other main results, in terms of
`ERC.linearExtensions`:
* a set is inconsistent iff some subset fuses to an ERC with an `L` and no `W`;
* a set entails an ERC iff the fusion of some subset entails it.

## References

* [A. Prince, *Entailed Ranking Arguments* (2002)][prince-2002]
* [J. Riggle, *The Complexity of Ranking Hypotheses in Optimality Theory*
  (2009)][riggle-2009a]
* [N. Merchant, J. Riggle, *OT grammars, beyond partial orders: ERC sets and antimatroids*
  (2016)][merchant-riggle-2016]
* [N. Merchant and A. Prince, *The Mother of All Tableaux* (2022)][merchant-prince-2022]
-/

@[expose] public section

namespace OptimalityTheory

variable {ι : Type*} {n : ℕ}

/-! ### The three values -/

/-- An ERC value: `W` (winner-preferring), `L` (loser-preferring), or `e` (neutral), as
mathlib's `SignType` (`ERCVal.W`, `ERCVal.L`, `ERCVal.e`). -/
abbrev ERCVal := SignType

namespace ERCVal

/-- The winner-preferring value (`1`). -/
@[match_pattern] abbrev W : ERCVal := .pos
/-- The loser-preferring value (`-1`). -/
@[match_pattern] abbrev L : ERCVal := .neg
/-- The neutral value (`0`). -/
@[match_pattern] abbrev e : ERCVal := .zero

end ERCVal

/-! ### Elementary ranking conditions -/

/-- An *elementary ranking condition* over the constraints `ι`: a sign vector `ι → ERCVal`. -/
abbrev ERC (ι : Type*) := ι → ERCVal

namespace ERC

variable (α : ERC ι)

/-- An ERC is *trivial* when it has no `L`-constraint, so that every ranking satisfies it:
Prince's class `W*`. Prince's own term is wider and covers every ERC that lacks a `W` or an
`L`. -/
def IsTrivial : Prop := ∀ k, α k ≠ .L

instance [Fintype ι] : Decidable α.IsTrivial := Fintype.decidableForallFintype

/-- An ERC is *contradictory* when it has an `L`-constraint but no `W`-constraint: Prince's
class `L⁺`. -/
def IsContradictory : Prop := (∀ k, α k ≠ .W) ∧ (∃ k, α k = .L)

instance [Fintype ι] : Decidable α.IsContradictory := inferInstanceAs (Decidable (_ ∧ _))

/-- A *simple* ERC has exactly one `W` and one `L`. -/
def IsSimple : Prop := (∃! w, α w = .W) ∧ (∃! l, α l = .L)

end ERC

/-! ### ERC satisfaction -/

@[simp] private theorem ERCVal.lt_zero_iff (x : ERCVal) : x < 0 ↔ x = .L := by
  revert x; decide

@[simp] private theorem ERCVal.zero_lt_iff (x : ERCVal) : 0 < x ↔ x = .W := by
  revert x; decide

private theorem ERCVal.eq_L_of_le {x : ERCVal} (h : x ≤ .L) : x = .L := by
  revert x; decide

private theorem ERCVal.eq_W_of_le {x : ERCVal} (h : .W ≤ x) : x = .W := by
  revert x; decide

namespace ERC

variable (r : Ranking.Enumeration ι n) (α : ERC ι)

/-- A ranking `r` *satisfies* the ERC `α` when the sign vector of `α`, read in the order of `r`,
is lexicographically nonnegative. -/
def SatisfiedBy : Prop := toLex 0 ≤ toLex (α ∘ r)

/-- A ranking satisfies an ERC iff its earliest non-neutral constraint, when one exists, is
winner-preferring, which is Prince's description of satisfaction by a left-to-right sweep. -/
theorem satisfiedBy_iff_lead :
    α.SatisfiedBy r ↔ ∀ he : ∃ p, α (r p) ≠ .e, α (r (Fin.find _ he)) = .W := by
  rw [SatisfiedBy, Pi.toLex_le_toLex_iff_forall]
  refine ⟨fun h he ↦ by_contra fun hW ↦ ?_, fun hlead j hj ↦ ?_⟩
  · obtain ⟨i, hlt, hi⟩ := h _ <| lt_of_le_of_ne
      (not_lt.1 fun h0 ↦ hW ((ERCVal.zero_lt_iff _).1 h0)) (Fin.find_spec he)
    exact Fin.find_min he hlt hi.ne'
  · have he : ∃ p, α (r p) ≠ .e := ⟨j, hj.ne⟩
    have hW := (ERCVal.zero_lt_iff _).2 (hlead he)
    exact ⟨Fin.find _ he, (Fin.find_le_of_pos he hj.ne).lt_of_ne fun h ↦
      absurd (h ▸ hW) hj.asymm, hW⟩

/-- A ranking satisfies an ERC iff the ERC is not below zero in the lexicographic order of the
constraints under dominance. -/
theorem satisfiedBy_iff_not_lex : α.SatisfiedBy r ↔ ¬ Pi.Lex r.Dominates (· < ·) α 0 :=
  not_lt.symm.trans (Pi.toLex_comp_lt_toLex_comp_iff r (v := α) (w := 0)).not

/-- Satisfaction in Prince's `∀∃` form, his (3): every loser-preferring constraint is dominated
by some winner-preferring one. -/
theorem satisfiedBy_iff_dominance :
    α.SatisfiedBy r ↔ ∀ c, α c = .L → ∃ w, α w = .W ∧ r.Dominates w c :=
  (satisfiedBy_iff_not_lex r α).trans <| Pi.not_lex_iff_forall_exists.trans <| by
    simp only [Pi.zero_apply, ERCVal.lt_zero_iff, ERCVal.zero_lt_iff]

/-- An ERC *holds* of a relation on the constraints when every loser-preferring constraint is
below some winner-preferring one, the `∀∃` form of an elementary ranking condition in
[prince-2002]. Of the dominance of a ranking it is satisfaction, and of a partial order it is
satisfaction by every ranking that extends the order. -/
def Holds (R : ι → ι → Prop) (α : ERC ι) : Prop := ∀ j, α j = .L → ∃ i, α i = .W ∧ R i j

instance [Fintype ι] (R : ι → ι → Prop) [DecidableRel R] : Decidable (α.Holds R) :=
  inferInstanceAs (Decidable (∀ _, _ → ∃ _, _))

theorem Holds.mono {R S : ι → ι → Prop} {α : ERC ι} (h : α.Holds R) (hRS : R ≤ S) :
    α.Holds S :=
  fun j hj ↦ (h j hj).imp fun i hi ↦ ⟨hi.1, hRS i j hi.2⟩

/-- A ranking satisfies an ERC iff the ERC holds of its dominance. -/
theorem satisfiedBy_iff_holds : α.SatisfiedBy r ↔ α.Holds r.Dominates :=
  satisfiedBy_iff_dominance r α

/-- A satisfied ERC whose only winner-preferring constraint is `i` puts `i` above each of its
loser-preferring constraints: a ranking argument. -/
theorem SatisfiedBy.dominates {r : Ranking.Enumeration ι n} {α : ERC ι} {i j : ι}
    (h : α.SatisfiedBy r) (hi : ∀ k, α k = .W → k = i) (hj : α j = .L) : r.Dominates i j := by
  obtain ⟨w, hw, hd⟩ := (satisfiedBy_iff_holds r α).1 h j hj
  exact hi w hw ▸ hd

/-! ### Fusion -/

/-- The fusion of two ERC values ([prince-2002]): `L` absorbs, `e` is the identity, and each
value is idempotent. -/
def _root_.OptimalityTheory.ERCVal.fuse : ERCVal → ERCVal → ERCVal
  | .L, _ | _, .L => .L
  | .W, _ | _, .W => .W
  | .e, .e => .e

/-- The fusion of two ERCs, coordinatewise. -/
def fuse (α β : ERC ι) : ERC ι := fun k ↦ (α k).fuse (β k)

variable {r α} {β : ERC ι} {k : ι}

theorem fuse_eq_L_iff : α.fuse β k = .L ↔ α k = .L ∨ β k = .L := by
  unfold fuse
  cases α k <;> cases β k <;> decide

theorem fuse_eq_W_iff :
    α.fuse β k = .W ↔ (α k = .W ∨ β k = .W) ∧ α k ≠ .L ∧ β k ≠ .L := by
  unfold fuse
  cases α k <;> cases β k <;> decide

/-- A ranking that satisfies two ERCs satisfies their fusion. -/
theorem SatisfiedBy.fuse (hα : α.SatisfiedBy r) (hβ : β.SatisfiedBy r) :
    (α.fuse β).SatisfiedBy r := by
  rw [satisfiedBy_iff_holds] at hα hβ ⊢
  intro j hj
  -- some constraint preferring a winner dominates `j`
  obtain ⟨i₀, hi₀, hi₀j⟩ : ∃ i, (α i = .W ∨ β i = .W) ∧ r.Dominates i j := by
    rcases fuse_eq_L_iff.1 hj with h | h
    · exact (hα j h).imp fun i hi ↦ ⟨Or.inl hi.1, hi.2⟩
    · exact (hβ j h).imp fun i hi ↦ ⟨Or.inr hi.1, hi.2⟩
  -- take the most dominant such constraint
  let P : Finset (Fin n) := {p | α (r p) = .W ∨ β (r p) = .W}
  have hP : P.Nonempty := ⟨r.symm i₀, by simpa [P] using hi₀⟩
  have hmem := P.min'_mem hP
  have hmin : ∀ i, (α i = .W ∨ β i = .W) → P.min' hP ≤ r.symm i := fun i hi ↦
    P.min'_le _ (by simpa [P] using hi)
  refine ⟨r (P.min' hP), fuse_eq_W_iff.2 ⟨by simpa [P] using hmem, fun h ↦ ?_, fun h ↦ ?_⟩, ?_⟩
  · obtain ⟨i, hi, hd⟩ := hα _ h
    exact absurd (hmin i (Or.inl hi)) (not_le.2 (by simpa [Ranking.Enumeration.Dominates] using hd))
  · obtain ⟨i, hi, hd⟩ := hβ _ h
    exact absurd (hmin i (Or.inr hi)) (not_le.2 (by simpa [Ranking.Enumeration.Dominates] using hd))
  · exact lt_of_le_of_lt (by simpa using hmin i₀ hi₀) hi₀j

/-- No ranking satisfies an ERC with an `L` and no `W`. -/
theorem IsContradictory.not_satisfiedBy (h : α.IsContradictory) : ¬ α.SatisfiedBy r :=
  fun hs ↦ by
    obtain ⟨k, hk⟩ := h.2
    obtain ⟨i, hi, -⟩ := (satisfiedBy_iff_holds r α).1 hs k hk
    exact h.1 i hi

/-- Two ERCs whose fusion has an `L` and no `W` are satisfied by no ranking together. -/
theorem not_satisfiedBy_of_isContradictory_fuse (h : (α.fuse β).IsContradictory)
    (hα : α.SatisfiedBy r) : ¬ β.SatisfiedBy r :=
  fun hβ ↦ h.not_satisfiedBy (hα.fuse hβ)

variable (r α)

instance : Decidable (α.SatisfiedBy r) :=
  inferInstanceAs (Decidable (toLex 0 ≤ toLex (α ∘ r)))

/-- Satisfaction in Prince's `∃∀` form, his (4): some winner-preferring constraint dominates
every loser-preferring one. The two forms agree because the ranking is total. -/
theorem satisfiedBy_iff_exists_dominant [NeZero n] :
    α.SatisfiedBy r ↔ ∃ d, ∀ c, α c = .L → (α d = .W ∧ r.Dominates d c) :=
  ⟨fun h ↦ (h.lt_or_eq : toLex 0 < toLex (α ∘ r) ∨ _).elim
    (fun h ↦ by
      obtain ⟨i, hi, hd⟩ := ((Pi.toLex_comp_lt_toLex_comp_iff r (v := 0) (w := α)).trans
        (Pi.lex_iff_exists_forall (r := r.Dominates))).1 h
      exact ⟨i, fun c hc ↦ ⟨(ERCVal.zero_lt_iff _).1 hi, hd c ((ERCVal.lt_zero_iff _).2 hc)⟩⟩)
    fun h ↦ ⟨r 0, fun c hc ↦ by
      have h0 : (0 : ERCVal) = α c := by simpa using congrFun (toLex_inj.1 h) (r.symm c)
      exact absurd (h0.trans hc) (by decide)⟩,
  fun ⟨d, hd⟩ ↦ (satisfiedBy_iff_dominance r α).2 fun c hc ↦ ⟨d, hd c hc⟩⟩

theorem trivial_satisfiedBy {α : ERC ι} (htriv : α.IsTrivial) (r : Ranking.Enumeration ι n) :
    α.SatisfiedBy r :=
  (satisfiedBy_iff_dominance r α).mpr fun l hl => absurd hl (htriv l)

/-- W-extension and L-retraction, Prince's Proposition 1.1(a): raising coordinates in the order
`L ≤ e ≤ W` weakens an ERC, so that a ranking satisfying `α` satisfies every `β ≥ α`. -/
theorem SatisfiedBy.mono {α β : ERC ι} {r : Ranking.Enumeration ι n} (h : α.SatisfiedBy r)
    (hαβ : α ≤ β) :
    β.SatisfiedBy r := by
  rw [satisfiedBy_iff_dominance] at h ⊢
  intro c hc
  obtain ⟨w, hw, hd⟩ := h c (ERCVal.eq_L_of_le ((hαβ c).trans_eq hc))
  exact ⟨w, ERCVal.eq_W_of_le (hw.symm.trans_le (hαβ w)), hd⟩

/-! ### The winner- and loser-preferring constraints -/

section Support

variable [Fintype ι] {α : ERC ι} {k : ι}

/-- `W(α)`, the winner-preferring constraints of an ERC ([merchant-riggle-2016]). -/
def W (α : ERC ι) : Finset ι := {k | α k = .W}

/-- `L(α)`, the loser-preferring constraints of an ERC ([merchant-riggle-2016]). -/
def L (α : ERC ι) : Finset ι := {k | α k = .L}

/-- The non-neutral constraints of an ERC, its support as a sign vector. -/
def support (α : ERC ι) : Finset ι := {k | α k ≠ .e}

@[simp] theorem mem_W : k ∈ α.W ↔ α k = .W := by
  rw [W, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ k)

@[simp] theorem mem_L : k ∈ α.L ↔ α k = .L := by
  rw [L, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ k)

@[simp] theorem mem_support : k ∈ α.support ↔ α k ≠ .e := by
  rw [support, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ k)

theorem W_subset_support : α.W ⊆ α.support := fun k hk ↦
  mem_support.2 fun h ↦ absurd ((mem_W.1 hk).symm.trans h) (by decide)

theorem L_subset_support : α.L ⊆ α.support := fun k hk ↦
  mem_support.2 fun h ↦ absurd ((mem_L.1 hk).symm.trans h) (by decide)

@[simp] theorem support_neg : (-α).support = α.support := by
  ext; simp

@[simp] theorem W_neg : (-α).W = α.L := by
  ext k
  rw [mem_W, mem_L, Pi.neg_apply, neg_eq_iff_eq_neg]
  rfl

end Support

/-! ### The earliest non-neutral constraint

A ranking satisfies an ERC with a non-neutral constraint exactly when the earliest of its
non-neutral constraints is winner-preferring. Each non-neutral constraint comes first equally
often, so that the rankings satisfying the ERC are the fraction `|W| / |W ∪ L|` of all
rankings. -/

section Earliest

variable [Fintype ι] {α : ERC ι} {r : Ranking.Enumeration ι n}

/-- A ranking satisfies an ERC with a non-neutral constraint iff its earliest non-neutral
constraint is winner-preferring. -/
theorem satisfiedBy_iff_exists_isMinOn (hα : ∃ k, α k ≠ .e) :
    α.SatisfiedBy r ↔ ∃ x ∈ α.W, IsMinOn r.symm α.support x := by
  obtain ⟨k, hk⟩ := hα
  rw [satisfiedBy_iff_dominance]
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hmin⟩ c hc ↦ ⟨x, mem_W.1 hx, ?_⟩⟩
  · obtain ⟨x, hx, hmin⟩ := α.support.exists_min_image r.symm ⟨k, mem_support.2 hk⟩
    refine ⟨x, mem_W.2 ?_, isMinOn_iff.2 hmin⟩
    rcases h' : α x with _ | _ | _
    · exact absurd h' (mem_support.1 hx)
    · obtain ⟨w, hw, hdom⟩ := h x h'
      exact absurd (hmin w (W_subset_support (mem_W.2 hw))) (not_le.2 hdom)
    · rfl
  · refine (isMinOn_iff.1 hmin c (L_subset_support (mem_L.2 hc))).lt_of_ne fun h ↦ ?_
    obtain rfl := r.symm.injective h
    exact absurd ((mem_W.1 hx).symm.trans hc) (by decide)

/-- The sign vector of an ERC, read in the order of a ranking, is lexicographically positive iff
the ranking's earliest non-neutral constraint exists and is winner-preferring. This is strict
satisfaction, which holds of no ranking when every constraint is neutral. -/
theorem lex_pos_iff_exists_isMinOn :
    toLex 0 < toLex (α ∘ r) ↔ ∃ x ∈ α.W, IsMinOn r.symm α.support x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hmin⟩ ↦ ?_⟩
  · have hα : ∃ k, α k ≠ .e := by
      by_contra! h0
      exact h.ne (congrArg toLex (funext fun p ↦ (h0 (r p)).symm))
    exact (satisfiedBy_iff_exists_isMinOn hα).1 h.le
  · have hx' := mem_support.1 (W_subset_support hx)
    refine lt_of_le_of_ne ((satisfiedBy_iff_exists_isMinOn ⟨x, hx'⟩).2 ⟨x, hx, hmin⟩)
      fun h ↦ hx' ?_
    simpa using (congrFun (toLex_inj.1 h) (r.symm x)).symm

/-- An ERC with a non-neutral constraint and its negative hold under no common ranking, since
they share their earliest non-neutral constraint, which prefers the winner of only one of
them. -/
theorem not_satisfiedBy_neg (hα : ∃ k, α k ≠ .e) (h : α.SatisfiedBy r) : ¬ (-α).SatisfiedBy r := by
  obtain ⟨x, hx, hxm⟩ := (satisfiedBy_iff_exists_isMinOn hα).1 h
  rw [satisfiedBy_iff_exists_isMinOn (by simpa using hα), support_neg, W_neg]
  rintro ⟨y, hy, hym⟩
  obtain rfl : x = y := r.symm.injective <| le_antisymm
    (isMinOn_iff.1 hxm y (L_subset_support hy)) (isMinOn_iff.1 hym x (W_subset_support hx))
  exact absurd ((mem_W.1 hx).symm.trans (mem_L.1 hy)) (by decide)

open Finset in
/-- The rankings satisfying an ERC, counted against all rankings: their number times the number
of non-neutral constraints is the number of rankings times the number of winner-preferring
ones. -/
theorem card_filter_satisfiedBy_mul_card [DecidableEq ι] (α : ERC ι) :
    #{σ : Ranking.Enumeration ι n | α.SatisfiedBy σ} * #α.support = Fintype.card
        (Ranking.Enumeration ι n) * #α.W := by
  rcases α.support.eq_empty_or_nonempty with hs | ⟨k, hk⟩
  · have hW : α.W = ∅ := subset_empty.1 (hs ▸ W_subset_support)
    rw [hs, hW, card_empty, mul_zero, mul_zero]
  · have hα : ∃ k, α k ≠ .e := ⟨k, mem_support.1 hk⟩
    have := Equiv.card_filter_isMinOn_symm_univ_mul_card (β := Fin n) α.support α.W
    rw [Finset.inter_eq_left.2 W_subset_support] at this
    convert this using 3
    ext σ
    simp only [mem_filter, mem_univ, true_and, satisfiedBy_iff_exists_isMinOn hα]

end Earliest

end ERC

/-! ### Linear extensions

A ranking satisfies a finite set of ERCs when it satisfies each member. The set is *consistent*
when some ranking satisfies it, that is, when `ERC.linearExtensions E` is nonempty, and `E`
*entails* `E'` when `ERC.linearExtensions E ⊆ ERC.linearExtensions E'`. -/

/-- The rankings of `n` constraints number `n!`. -/
theorem Ranking.Enumeration.card_eq_factorial [Fintype ι] [DecidableEq ι] (hn : Fintype.card ι =
    n) :
    Fintype.card (Ranking.Enumeration ι n) = n.factorial := by
  rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hn).symm, Fintype.card_fin]

namespace ERC

variable [Fintype ι] [DecidableEq ι]

/-- The rankings satisfying every member of a finite set of ERCs, which Merchant and Riggle call
its *linear extensions*. -/
def linearExtensions (E : Finset (ERC ι)) : Finset (Ranking.Enumeration ι n) :=
  Finset.univ.filter fun r => ∀ α ∈ E, ERC.SatisfiedBy r α

@[simp] theorem mem_linearExtensions {E : Finset (ERC ι)} {r : Ranking.Enumeration ι n} :
    r ∈ linearExtensions E ↔ ∀ α ∈ E, ERC.SatisfiedBy r α := by
  simp [linearExtensions]

@[simp] theorem linearExtensions_empty :
    linearExtensions (n := n) (∅ : Finset (ERC ι)) = Finset.univ := by
  ext r; simp

/-- Some ranking puts `p` first and `q` second. -/
private theorem exists_ranking_first_second (hn : Fintype.card ι = n) (p q : ι) :
    ∃ r : Ranking.Enumeration ι n, (∀ c, c ≠ p → r.Dominates p c) ∧
      ∀ c, c ≠ p → c ≠ q → r.Dominates q c := by
  let k : ι → ℕ := fun c ↦ if c = p then 0 else if c = q then 1 else 2
  obtain ⟨r, hr⟩ := Ranking.Enumeration.exists_dominates_iff
    (fun c ↦ toLex (k c, Fintype.equivFinOfCardEq hn c))
    (fun c d hcd ↦ (Fintype.equivFinOfCardEq hn).injective
      (Prod.ext_iff.mp (toLex.injective hcd)).2) hn
  refine ⟨r, fun c hc ↦ (hr p c).2 (Prod.Lex.toLex_lt_toLex.2 (.inl ?_)),
    fun c hcp hcq ↦ (hr q c).2 (Prod.Lex.toLex_lt_toLex.2 (.inl ?_))⟩
  all_goals (simp only [k]; split_ifs <;> simp_all)

/-- Raising coordinates weakens an ERC: the linear extensions of `α` are among those of every
`β ≥ α`. -/
theorem linearExtensions_singleton_subset_of_le {α β : ERC ι} (hαβ : α ≤ β) :
    linearExtensions (n := n) {α} ⊆ linearExtensions {β} := fun r hr ↦ by
  simp only [mem_linearExtensions, Finset.mem_singleton, forall_eq] at hr ⊢
  exact hr.mono hαβ

/-- Entailment between single ERCs is the coordinatewise order, Prince's Proposition 1.1. Prince
assumes both ERCs nontrivial, with a `W` and an `L` each, whereas the proof needs only a `W` in
the entailing ERC and an `L` in the entailed one: a coordinate on which `α` exceeds `β` yields a
ranking satisfying `α` alone, which puts that coordinate first and a `W` of `α` or an `L` of `β`
second. -/
theorem linearExtensions_singleton_subset_iff {α β : ERC ι} (hα : ∃ k, α k = .W)
    (hβ : ∃ k, β k = .L) (hn : Fintype.card ι = n := by simp) :
    linearExtensions (n := n) {α} ⊆ linearExtensions {β} ↔ α ≤ β := by
  refine ⟨fun hsub i ↦ le_of_not_gt fun hlt ↦ ?_, linearExtensions_singleton_subset_of_le⟩
  have h' (r : Ranking.Enumeration ι n) (hr : α.SatisfiedBy r) : β.SatisfiedBy r := by
    have hmem : r ∈ linearExtensions {α} := by simpa using hr
    simpa using hsub hmem
  have first {r : Ranking.Enumeration ι n} {p : ι} (hp : ∀ c, c ≠ p → r.Dominates p c) (x : ι) :
      ¬ r.Dominates x p := fun hx ↦ by
    by_cases hxp : x = p
    · subst hxp
      exact lt_irrefl _ hx
    · exact lt_asymm (hp x hxp) hx
  obtain ⟨w, hw⟩ := hα
  obtain ⟨l, hl⟩ := hβ
  have hcases : ∀ x y : ERCVal, y < x → (y = .L ∧ x ≠ .L) ∨ (x = .W ∧ y ≠ .W) := by decide
  rcases hcases _ _ hlt with ⟨hβi, hαi⟩ | ⟨hαi, hβi⟩
  · -- `i` first: `β` fails at `i`, and `α` holds through `i` or through `w` second
    obtain ⟨r, h₁, h₂⟩ := exists_ranking_first_second hn i w
    have hαr : α.SatisfiedBy r := (satisfiedBy_iff_dominance r α).2 fun c hc ↦ by
      have hci : c ≠ i := fun e ↦ hαi (e ▸ hc)
      by_cases hαW : α i = .W
      · exact ⟨i, hαW, h₁ c hci⟩
      · exact ⟨w, hw, h₂ c hci fun e ↦ by simp [e, hw] at hc⟩
    obtain ⟨x, -, hx⟩ := (satisfiedBy_iff_dominance r β).1 (h' r hαr) i hβi
    exact first h₁ x hx
  · -- `i` first: `α` holds through `i`, and `β` fails at `i` or at `l` second
    obtain ⟨r, h₁, h₂⟩ := exists_ranking_first_second hn i l
    have hαr : α.SatisfiedBy r := (satisfiedBy_iff_dominance r α).2 fun c hc ↦
      ⟨i, hαi, h₁ c fun e ↦ by simp [e, hαi] at hc⟩
    have hβr := (satisfiedBy_iff_dominance r β).1 (h' r hαr)
    by_cases hβL : β i = .L
    · obtain ⟨x, -, hx⟩ := hβr i hβL
      exact first h₁ x hx
    · obtain ⟨x, hxW, hx⟩ := hβr l hl
      have hxi : x = i := by
        by_contra hxi
        by_cases hxl : x = l
        · subst hxl
          exact lt_irrefl _ hx
        · exact lt_asymm (h₂ x hxi hxl) hx
      exact hβi (hxi ▸ hxW)

end ERC

/-! ### Simple ERCs -/

/-- The ERC requiring constraint `i` to dominate constraint `j`, with every other constraint
neutral. -/
def simpleERC [DecidableEq ι] (i j : ι) : ERC ι :=
  fun k => if k = i then .W else if k = j then .L else .e

section Simple

variable [DecidableEq ι] {i j : ι}

theorem simpleERC_eq_W_iff (k : ι) :
    simpleERC i j k = .W ↔ k = i := by
  simp only [simpleERC]; split_ifs with h₁ h₂ <;> simp_all

theorem simpleERC_eq_L_iff (hij : i ≠ j) (k : ι) :
    simpleERC i j k = .L ↔ k = j := by
  simp only [simpleERC]; split_ifs with h₁ h₂ <;> simp_all

@[simp] theorem simpleERC_apply_W : simpleERC i j i = .W :=
  (simpleERC_eq_W_iff i).mpr rfl

theorem simpleERC_apply_L (hij : i ≠ j) : simpleERC i j j = .L :=
  (simpleERC_eq_L_iff hij j).mpr rfl

theorem simpleERC_self_isTrivial (i : ι) : (simpleERC i i).IsTrivial := fun k => by
  simp only [simpleERC]; split_ifs <;> decide

theorem simpleERC_satisfiedBy_iff (hij : i ≠ j) (r : Ranking.Enumeration ι n) :
    (simpleERC i j).SatisfiedBy r ↔ r.Dominates i j := by
  rw [ERC.satisfiedBy_iff_dominance]
  constructor
  · intro h
    obtain ⟨w, hw, hdom⟩ := h j ((simpleERC_eq_L_iff hij j).mpr rfl)
    rwa [(simpleERC_eq_W_iff w).mp hw] at hdom
  · intro hdom l hl
    rw [(simpleERC_eq_L_iff hij l).mp hl]
    exact ⟨i, simpleERC_apply_W, hdom⟩

theorem simpleERC_satisfiedBy_toRel_iff (i j : ι) (r : Ranking.Enumeration ι n) :
    (simpleERC i j).SatisfiedBy r ↔ r.toRel i j := by
  rcases eq_or_ne i j with rfl | hij
  · exact iff_of_true (ERC.trivial_satisfiedBy (simpleERC_self_isTrivial i) r) (le_refl _)
  · rw [simpleERC_satisfiedBy_iff hij, r.toRel_iff_dominates hij]

theorem simpleERC_consistent [Fintype ι] (hij : i ≠ j) (hn : Fintype.card ι = n := by simp) :
    (ERC.linearExtensions (n := n) {simpleERC i j}).Nonempty :=
  have ⟨r, hr⟩ := Ranking.Enumeration.exists_dominates hij hn
  ⟨r, by simp [(simpleERC_satisfiedBy_iff hij r).mpr hr]⟩

theorem simpleERC_isSimple (hij : i ≠ j) : (simpleERC i j).IsSimple :=
  ⟨⟨i, simpleERC_apply_W, fun y hy => (simpleERC_eq_W_iff y).mp hy⟩,
   ⟨j, simpleERC_apply_L hij, fun y hy => (simpleERC_eq_L_iff hij y).mp hy⟩⟩

theorem simpleERC_isSimple_or_isTrivial (i j : ι) :
    (simpleERC i j).IsSimple ∨ (simpleERC i j).IsTrivial := by
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr (simpleERC_self_isTrivial i), .inl (simpleERC_isSimple hij)]

end Simple

/-! ### The ERCs of violation profiles and tableaux -/

/-- The ERC of a winner and a loser given by their violation vectors: the coordinatewise sign of
the loser's violations less the winner's, as in Riggle's Definition 3. -/
def ercOfProfiles (winner loser : ι → ℕ) : ERC ι :=
  fun k => SignType.sign ((loser k : ℤ) - (winner k : ℤ))

theorem ercOfProfiles_eq_W_iff (w l : ι → ℕ) (k : ι) :
    ercOfProfiles w l k = .W ↔ w k < l k := by
  simp only [ercOfProfiles, SignType.pos_eq_one, sign_eq_one_iff]; omega

theorem ercOfProfiles_eq_L_iff (w l : ι → ℕ) (k : ι) :
    ercOfProfiles w l k = .L ↔ l k < w k := by
  simp only [ercOfProfiles, SignType.neg_eq_neg_one, sign_eq_neg_one_iff]; omega

theorem ercOfProfiles_eq_e_iff (w l : ι → ℕ) (k : ι) :
    ercOfProfiles w l k = .e ↔ w k = l k := by
  simp only [ercOfProfiles, SignType.zero_eq_zero, sign_eq_zero_iff]; omega

@[simp] theorem mem_W_ercOfProfiles [Fintype ι] {w l : ι → ℕ} {k : ι} :
    k ∈ (ercOfProfiles w l).W ↔ w k < l k :=
  ERC.mem_W.trans (ercOfProfiles_eq_W_iff w l k)

@[simp] theorem mem_L_ercOfProfiles [Fintype ι] {w l : ι → ℕ} {k : ι} :
    k ∈ (ercOfProfiles w l).L ↔ l k < w k :=
  ERC.mem_L.trans (ercOfProfiles_eq_L_iff w l k)

@[simp] theorem mem_support_ercOfProfiles [Fintype ι] {w l : ι → ℕ} {k : ι} :
    k ∈ (ercOfProfiles w l).support ↔ w k ≠ l k :=
  ERC.mem_support.trans (ercOfProfiles_eq_e_iff w l k).not

/-- Swapping winner and loser negates the ERC, which is Prince's *negative* of an ERC, his
(20). -/
theorem ercOfProfiles_swap (w l : ι → ℕ) :
    ercOfProfiles l w = -ercOfProfiles w l := by
  funext k
  rw [Pi.neg_apply, ercOfProfiles, ercOfProfiles, ← neg_sub, Left.sign_neg]

theorem lex_nonneg_ercOfProfiles_iff (w l : ViolationProfile n) :
    toLex (fun _ => (0 : ERCVal)) ≤ toLex (ercOfProfiles (ofLex w) (ofLex l)) ↔ w ≤ l :=
  Pi.toLex_le_toLex_iff_forall.trans <|
    (forall_congr' fun p => imp_congr
      ((ERCVal.lt_zero_iff _).trans (ercOfProfiles_eq_L_iff w l p))
      (exists_congr fun q => and_congr_right fun _ =>
        (ERCVal.zero_lt_iff _).trans (ercOfProfiles_eq_W_iff w l q))).trans
    (Pi.toLex_le_toLex_iff_forall (x := ofLex w) (y := ofLex l)).symm

/-- A ranking satisfies the ERC of a winner and a loser iff the winner's violations, read in the
order of the ranking, are lexicographically at most the loser's. -/
theorem satisfiedBy_ercOfProfiles_iff_le (r : Ranking.Enumeration ι n) (w l : ι → ℕ) :
    (ercOfProfiles w l).SatisfiedBy r ↔ toLex (w ∘ r) ≤ toLex (l ∘ r) :=
  lex_nonneg_ercOfProfiles_iff (toLex (w ∘ r)) (toLex (l ∘ r))

/-- The sign vector of the ERC of a winner and a loser is lexicographically positive in the order
of a ranking iff the winner's violations, read in that order, are strictly below the loser's. -/
theorem lex_pos_ercOfProfiles_iff_lt (r : Ranking.Enumeration ι n) (w l : ι → ℕ) :
    toLex 0 < toLex (ercOfProfiles w l ∘ r) ↔ toLex (w ∘ r) < toLex (l ∘ r) := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  refine and_congr (satisfiedBy_ercOfProfiles_iff_le r w l) (not_congr ?_)
  simp only [toLex_inj, funext_iff]
  exact forall_congr' fun p ↦ eq_comm.trans (ercOfProfiles_eq_e_iff w l (r p))

/-- A candidate is optimal under a ranking iff the ranking satisfies its ERC against every
competitor. -/
theorem Ranking.Enumeration.mem_optimal_iff_satisfiedBy {C : Type*} (σ : Ranking.Enumeration ι n)
    (T : Tableau C ι) (s : Finset C) (w : C) :
    w ∈ σ.optimal T s ↔ w ∈ s ∧ ∀ l ∈ s, (ercOfProfiles (T w) (T l)).SatisfiedBy σ :=
  Ranking.Enumeration.mem_optimal_iff.trans <| and_congr_right fun _ ↦ forall₂_congr fun l _ ↦
    (satisfiedBy_ercOfProfiles_iff_le σ (T w) (T l)).symm

/-- A ranking argument: when `c` is optimal under a ranking, every constraint preferring a
competitor `d` is dominated by some constraint preferring `c`. -/
theorem Ranking.Enumeration.exists_dominates_of_mem_optimal {C : Type*} {T : Tableau C ι}
    {σ : Ranking.Enumeration ι n} {s : Finset C} {c d : C} {j : ι}
    (h : c ∈ σ.optimal T s) (hd : d ∈ s)
    (hj : T d j < T c j) : ∃ i, T c i < T d i ∧ σ.Dominates i j :=
  ((ERC.satisfiedBy_iff_dominance σ _).1
    (((σ.mem_optimal_iff_satisfiedBy T s c).1 h).2 d hd) j
    ((ercOfProfiles_eq_L_iff _ _ j).2 hj)).imp fun _ hw ↦
      ⟨(ercOfProfiles_eq_W_iff _ _ _).1 hw.1, hw.2⟩

/-- When `i` is the only constraint preferring an optimal candidate `c` to a competitor `d`, `i`
dominates every constraint preferring `d`. -/
theorem Ranking.Enumeration.dominates_of_mem_optimal {C : Type*} {T : Tableau C ι}
    {σ : Ranking.Enumeration ι n} {s : Finset C} {c d : C} {i j : ι}
    (h : c ∈ σ.optimal T s) (hd : d ∈ s)
    (hi : ∀ k, T c k < T d k → k = i) (hj : T d j < T c j) : σ.Dominates i j := by
  obtain ⟨w, hw, hdom⟩ := Ranking.Enumeration.exists_dominates_of_mem_optimal h hd hj
  exact hi w hw ▸ hdom

/-- The winner–loser ERCs of the candidate `o` at the input `i`, one against each rival. -/
def ConstraintSystem.ercs {I O : Type*} (S : ConstraintSystem I O ι) (i : I) (o : O) :
    Set (ERC ι) :=
  {α | ∃ o' ∈ S.gen i, o' ≠ o ∧ ercOfProfiles (S.marks i o) (S.marks i o') = α}

/-- A ranking picks a candidate whose violations differ from every rival's iff it satisfies the
candidate's ERC against each rival ([prince-2002]). -/
theorem ConstraintSystem.picksAt_iff_forall_ercs_satisfiedBy {I O : Type*}
    {S : ConstraintSystem I O ι} {σ : Ranking.Enumeration ι n} {i : I} {o : O} (ho : o ∈ S.gen i)
    (hvp : ∀ o' ∈ S.gen i, o' ≠ o → (S.marks i o) ≠ (S.marks i o')) :
    S.PicksAt σ i o ↔ ∀ α ∈ S.ercs i o, α.SatisfiedBy σ := by
  refine ⟨fun h α hα ↦ ?_, fun h ↦ ConstraintSystem.picksAt_iff.2 ⟨ho, fun o' ho' hne ↦ ?_⟩⟩
  · obtain ⟨o', ho', hne, rfl⟩ := hα
    exact (satisfiedBy_ercOfProfiles_iff_le σ _ _).2
      ((ConstraintSystem.picksAt_iff.1 h).2 o' ho' hne).le
  · refine lt_of_le_of_ne ((satisfiedBy_ercOfProfiles_iff_le σ _ _).1
      (h _ ⟨o', ho', hne, rfl⟩)) fun heq ↦ hvp o' ho' hne (funext fun c ↦ ?_)
    simpa using congrFun (toLex_inj.1 heq) (σ.symm c)

/-- The *ERC grammar* of the language of a ranking: the ERC of each winner of each input against
every candidate of that input ([merchant-prince-2022]). -/
def ConstraintSystem.ercGrammar {I O : Type*} (S : ConstraintSystem I O ι)
    (r : Ranking.Enumeration ι n) :
    Set (ERC ι) :=
  {α | ∃ i, ∃ w ∈ S.language r i, ∃ o ∈ S.gen i,
    ercOfProfiles (S.marks i w) (S.marks i o) = α}

/-- The rankings that satisfy the ERC grammar of a language are exactly those with that
language, so the ERC grammar characterizes the ranking grammar ([merchant-prince-2022]). -/
theorem ConstraintSystem.forall_ercGrammar_satisfiedBy_iff {I O : Type*}
    {S : ConstraintSystem I O ι} {r r' : Ranking.Enumeration ι n} :
    (∀ α ∈ S.ercGrammar r, α.SatisfiedBy r') ↔ S.language r' = S.language r := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h α hα ↦ ?_⟩
  · rcases (S.gen i).eq_empty_or_nonempty with he | hne
    · have h0 (ρ : Ranking.Enumeration ι n) : S.language ρ i = ∅ :=
        Finset.eq_empty_of_forall_notMem fun o ho ↦
          Finset.notMem_empty o (he ▸ ConstraintSystem.language_subset ho)
      rw [h0, h0]
    · obtain ⟨w, hw⟩ := ConstraintSystem.language_nonempty (r := r) hne
      have hw' : w ∈ S.language r' i :=
        (r'.mem_optimal_iff_satisfiedBy (S.marks i) (S.gen i) w).2
          ⟨ConstraintSystem.language_subset hw, fun o ho ↦ h _ ⟨i, w, hw, o, ho, rfl⟩⟩
      ext o
      rw [ConstraintSystem.mem_language_iff_of_mem hw', ConstraintSystem.mem_language_iff_of_mem hw]
  · obtain ⟨i, w, hw, o, ho, rfl⟩ := hα
    exact ((r'.mem_optimal_iff_satisfiedBy (S.marks i) (S.gen i) w).1
      (by rw [h]; exact hw : w ∈ S.language r' i)).2 o ho

end OptimalityTheory
