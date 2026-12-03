module

public import Linglib.Core.Dynamics.FixedPoints
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Relator
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Cover
public import Mathlib.Order.Preorder.Finite

/-!
# Reachability along a relation

This file supplements `Mathlib/Logic/Relation.lean` with facts about the reflexive transitive
closure `Relation.ReflTransGen r` and the transitive closure `Relation.TransGen r` of a relation
`r`, read as reachability along `r`.

On a finite type with `r` decidable, both closures are decidable: the set of points reached from
`a` is computed by closing `{a}` under the successors of its members until it stops growing.
Mathlib has the analogue for finite simple graphs, `SimpleGraph.Reachable`, not for an arbitrary
relation.

When no point reaches itself in one or more steps, the reflexive transitive closure is a partial
order. Its strict order is the transitive closure, each of its covering pairs is a pair of `r`,
and when `r` relates each point to at most one other, the covering pairs are exactly those of `r`.

## Main definitions

* `Relation.ReflTransGen.reach`: the points reached from a point, as a `Finset`.
* `Relation.reachIn`: whether a point is reached within a number of steps, by structural
  recursion.
* `partialOrderOfAcyclic`: the reflexive transitive closure of an acyclic relation, as a partial
  order.

## Main results

* `Relation.ReflTransGen.mem_reach_iff`: `reach` is the set of points reached.
* `Relation.ReflTransGen.exists_boundary`: a path from inside a set to outside it has a step
  that leaves the set.
* `Finite.wellFounded_of_irrefl_transGen`: on a finite type, an acyclic relation is well
  founded.
* `Relation.not_transGen_self_of_forall_lt`: a relation that lowers a rank is acyclic.
* `Relation.reflTransGen_iff_reachIn`: along a relation that lowers a natural-number rank,
  reachability is reachability within the rank of the source.
* `covBy_partialOrderOfAcyclic_iff`: for a relation with at most one successor at each point,
  the covering pairs of `partialOrderOfAcyclic` are the pairs of the relation.

## Implementation notes

`reach` iterates one round of closure `(insert a s).card` times without testing for the fixed
point, so that `by decide` evaluates a plain `Nat.iterate`. The bound comes from cardinality alone:
a strictly growing chain of subsets of a finite set is no longer than the set.
-/

@[expose] public section

open Function

variable {α : Type*} {r : α → α → Prop} {a b c : α}

/-- On a finite carrier, a relation whose transitive closure is irreflexive is well founded. -/
theorem Finite.wellFounded_of_irrefl_transGen [Finite α] (h : ∀ a, ¬ Relation.TransGen r a a) :
    WellFounded r :=
  have : Std.Irrefl (Relation.TransGen r) := ⟨h⟩
  Subrelation.wf (fun h ↦ Relation.TransGen.single h) (Finite.wellFounded_of_trans_of_irrefl _)

namespace Relation

theorem ReflTransGen.rank_le {β : Type*} [Preorder β] {rank : α → β}
    (hrank : ∀ a b, r a b → rank b < rank a) (hab : ReflTransGen r a b) : rank b ≤ rank a := by
  induction hab with
  | refl => exact le_rfl
  | tail _ hr ih => exact (hrank _ _ hr).le.trans ih

/-- A relation along which a rank strictly decreases has irreflexive transitive closure. -/
theorem not_transGen_self_of_forall_lt {β : Type*} [Preorder β] {rank : α → β}
    (hrank : ∀ a b, r a b → rank b < rank a) (a : α) : ¬ TransGen r a a := fun ha ↦
  lt_irrefl _ (transGen_minimal (r' := (· > ·) on rank) hrank a a ha)

namespace ReflTransGen

/-! ### Closure facts -/

/-- Over a left-unique relation, positions reaching a common target are comparable, dually to
`Relation.ReflTransGen.total_of_right_unique`. -/
theorem total_of_left_unique (U : Relator.LeftUnique r) (ac : ReflTransGen r a c)
    (bc : ReflTransGen r b c) : ReflTransGen r a b ∨ ReflTransGen r b a :=
  (total_of_right_unique (show Relator.RightUnique (Function.swap r) from fun _ _ _ h h' ↦ U h h')
    (reflTransGen_swap.2 ac) (reflTransGen_swap.2 bc)).symm.imp
    reflTransGen_swap.1 reflTransGen_swap.1

/-- On a finite carrier, if the relation is acyclic and every element other than `a` has a
predecessor, then `a` reaches everything. -/
theorem of_forall_exists [Finite α] (hirr : ∀ v, ¬ TransGen r v v) (h : ∀ v, v ≠ a → ∃ u, r u v)
    (v : α) : ReflTransGen r a v :=
  (Finite.wellFounded_of_irrefl_transGen hirr).induction v fun v ih ↦ by
    by_cases hv : v = a
    · exact hv ▸ .refl
    · obtain ⟨u, hu⟩ := h v hv
      exact (ih u hu).tail hu

/-- The closure of an acyclic relation is antisymmetric: two converse paths would close a cycle. -/
theorem antisymm (hirr : ∀ v, ¬ TransGen r v v) (hab : ReflTransGen r a b)
    (hba : ReflTransGen r b a) : a = b := by
  rcases reflTransGen_iff_eq_or_transGen.1 hab with rfl | hab'
  · rfl
  rcases reflTransGen_iff_eq_or_transGen.1 hba with rfl | hba'
  · rfl
  exact absurd (hab'.trans hba') (hirr a)

/-- A reflexive-transitive path from inside `S` to outside it crosses the boundary at a single
step, the source reaching the exit and the entry reaching the target. This is the
`Relation.ReflTransGen` analogue of `SimpleGraph.Walk.exists_boundary_dart`. -/
theorem exists_boundary {S : Set α} (h : ReflTransGen r a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ c d, r c d ∧ c ∈ S ∧ d ∉ S ∧ ReflTransGen r a c ∧ ReflTransGen r d b := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d hac hcd ih =>
    by_cases hc : c ∈ S
    · exact ⟨c, d, hcd, hc, hb, hac, .refl⟩
    · obtain ⟨p, q, hpq, hpS, hqS, hap, hqc⟩ := ih hc
      exact ⟨p, q, hpq, hpS, hqS, hap, hqc.tail hcd⟩

/-! ### Decidability -/

section Reach

variable [DecidableEq α] {step : α → Finset α} {s : Finset α}

/-- One round of closing a set under a successor function. -/
def closeStep (step : α → Finset α) (S : Finset α) : Finset α := S ∪ S.biUnion step

/-- The nodes reached from `a` along `step`, when every successor lies in the finite set `s`. -/
def reach (step : α → Finset α) (s : Finset α) (a : α) : Finset α :=
  (closeStep step)^[(insert a s).card] {a}

theorem mem_iterate_closeStep_self (n : ℕ) : a ∈ (closeStep step)^[n] {a} := by
  induction n with
  | zero => exact Finset.mem_singleton_self a
  | succ n ih => rw [iterate_succ_apply']; exact Finset.mem_union_left _ ih

theorem of_mem_iterate_closeStep :
    ∀ (n : ℕ) {b : α}, b ∈ (closeStep step)^[n] {a} → ReflTransGen (fun x y ↦ y ∈ step x) a b
  | 0, _, h => by rw [iterate_zero_apply, Finset.mem_singleton] at h; exact h ▸ .refl
  | n + 1, _, h => by
    rw [iterate_succ_apply', closeStep, Finset.mem_union, Finset.mem_biUnion] at h
    obtain h | ⟨c, hc, hcb⟩ := h
    · exact of_mem_iterate_closeStep n h
    · exact (of_mem_iterate_closeStep n hc).tail hcb

theorem mem_reach_iff (hs : ∀ x, step x ⊆ s) :
    b ∈ reach step s a ↔ ReflTransGen (fun x y ↦ y ∈ step x) a b := by
  refine ⟨of_mem_iterate_closeStep _, fun h ↦ ?_⟩
  have hmaps : Set.MapsTo (closeStep step) {T | T ⊆ insert a s} {T | T ⊆ insert a s} :=
    fun T hT ↦ Finset.union_subset hT <| Finset.biUnion_subset.2 fun x _ ↦
      (hs x).trans (Finset.subset_insert _ _)
  have hfix : IsFixedPt (closeStep step) (reach step s a) :=
    isFixedPt_iterate_of_forall_lt (φ := fun T ↦ (insert a s).card - T.card) hmaps
      (fun T hT hfix ↦ by
        have h₁ : T.card < (closeStep step T).card :=
          Finset.card_lt_card (Finset.subset_union_left.ssubset_of_ne (Ne.symm hfix))
        have h₂ := Finset.card_le_card (hmaps hT)
        change _ - (closeStep step T).card < _ - T.card
        omega)
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (Nat.sub_le _ _)
  induction h with
  | refl => exact mem_iterate_closeStep_self _
  | tail _ hcb ih =>
    rw [← hfix.eq]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, ih, hcb⟩)

end Reach

variable [Fintype α] [DecidableEq α] [DecidableRel r]

/-- Reachability on a `Fintype` is decidable, the analogue for a relation of mathlib's
`DecidableRel G.Reachable` for finite simple graphs. Concrete `decide`s over this instance may
need `+kernel`. -/
instance : DecidableRel (ReflTransGen r) := fun a b ↦
  decidable_of_iff (b ∈ reach (fun a ↦ Finset.univ.filter (r a ·)) Finset.univ a) <| by
    rw [mem_reach_iff fun _ ↦ Finset.subset_univ _]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

instance : DecidableRel (TransGen r) := fun _ _ ↦
  decidable_of_iff _ TransGen.head'_iff.symm

end ReflTransGen

/-! ### Search to the depth of a rank -/

section ReachIn

variable [DecidableEq α] {step : α → List α} {rank : α → ℕ} {n : ℕ}

/-- Whether `b` is reachable from `a` in at most `n` steps along the successor lists `step`. -/
def reachIn (step : α → List α) : ℕ → α → α → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || (step a).any fun c ↦ reachIn step n c b

/-- Along edges that decrease a natural-number rank, `b` is reachable from `a` exactly when it is
reachable within `rank a` steps. -/
theorem reflTransGen_iff_reachIn (hstep : ∀ a b, r a b ↔ b ∈ step a)
    (hrank : ∀ a b, r a b → rank b < rank a) (h : rank a ≤ n) :
    ReflTransGen r a b ↔ reachIn step n a b = true := by
  induction n generalizing a with
  | zero =>
    rw [ReflTransGen.cases_head_iff]
    simp only [reachIn, beq_iff_eq]
    exact or_iff_left fun ⟨c, hc, _⟩ ↦ by have := hrank a c hc; omega
  | succ n ih =>
    rw [ReflTransGen.cases_head_iff]
    simp only [reachIn, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    refine or_congr_right <| exists_congr fun c ↦ ⟨fun ⟨hc, hcb⟩ ↦ ⟨(hstep a c).1 hc, ?_⟩,
      fun ⟨hc, hcb⟩ ↦ ⟨(hstep a c).2 hc, ?_⟩⟩
    · exact (ih (by have := hrank a c hc; omega)).1 hcb
    · exact (ih (by have := hrank a c ((hstep a c).2 hc); omega)).2 hcb

/-- Reachability along edges listed by `step` that decrease a natural-number rank is decidable by
searching from `a` to the depth of its rank. The search is structurally recursive, so `decide`
and `rfl` evaluate it on carriers where the closure computation of the `Fintype` instance is too
deep. -/
@[reducible] def ReflTransGen.decidableOfRank (step : α → List α) (rank : α → ℕ)
    (hstep : ∀ a b, r a b ↔ b ∈ step a) (hrank : ∀ a b, r a b → rank b < rank a) (a b : α) :
    Decidable (ReflTransGen r a b) :=
  decidable_of_iff _ (reflTransGen_iff_reachIn hstep hrank le_rfl).symm

end ReachIn

end Relation

/-! ### The closure of an acyclic relation as an order -/

/-- The partial order whose `≤` is the reflexive transitive closure of an acyclic relation. -/
@[reducible] def partialOrderOfAcyclic (r : α → α → Prop)
    (h : ∀ a, ¬ Relation.TransGen r a a) : PartialOrder α where
  le := Relation.ReflTransGen r
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ := Relation.ReflTransGen.antisymm h

section Acyclic

open Relation

variable {h : ∀ a, ¬ TransGen r a a}

theorem partialOrderOfAcyclic_lt_iff : (partialOrderOfAcyclic r h).lt a b ↔ TransGen r a b := by
  let _ := partialOrderOfAcyclic r h
  refine ⟨fun hab ↦ ?_, fun hab ↦ lt_of_le_of_ne hab.to_reflTransGen fun e ↦ h a (e ▸ hab)⟩
  exact (reflTransGen_iff_eq_or_transGen.1 hab.le).resolve_left hab.ne'

/-- A covering pair of the order generated by a relation is a pair of the relation. -/
theorem rel_of_covBy_partialOrderOfAcyclic
    (hab : @CovBy α (partialOrderOfAcyclic r h).toLT a b) : r a b := by
  let _ := partialOrderOfAcyclic r h
  obtain ⟨c, hac, hcb⟩ := TransGen.tail'_iff.1 (partialOrderOfAcyclic_lt_iff.1 hab.lt)
  rcases reflTransGen_iff_eq_or_transGen.1 hac with rfl | hac'
  · exact hcb
  · exact absurd (partialOrderOfAcyclic_lt_iff.2 (.single hcb))
      (hab.2 (partialOrderOfAcyclic_lt_iff.2 hac'))

/-- When each point is related to at most one other, the covering pairs of the order generated by
the relation are the pairs of the relation. -/
theorem covBy_partialOrderOfAcyclic_iff (U : Relator.RightUnique r) :
    @CovBy α (partialOrderOfAcyclic r h).toLT a b ↔ r a b := by
  refine ⟨rel_of_covBy_partialOrderOfAcyclic, fun hab ↦
    ⟨partialOrderOfAcyclic_lt_iff.2 (.single hab), fun c hac hcb ↦ ?_⟩⟩
  obtain ⟨b', hab', hb'c⟩ := TransGen.head'_iff.1 (partialOrderOfAcyclic_lt_iff.1 hac)
  cases U hab hab'
  exact h b (.trans_right hb'c (partialOrderOfAcyclic_lt_iff.1 hcb))

end Acyclic
