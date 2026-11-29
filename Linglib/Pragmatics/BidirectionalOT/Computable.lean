module

public import Linglib.Pragmatics.BidirectionalOT.Basic

/-!
# Strong and weak bidirection on finite generators

The strongly optimal and the super-optimal pairs of a `Finset` of pairs, computed when the
preferences are decidable, so that equality with a literal `Finset` is closed by `decide`.

## Main definitions

* `BidirectionalOT.strongOptimal`, `BidirectionalOT.superoptimal`: the two sets as `Finset`s.

## Main results

* `BidirectionalOT.coe_superoptimal`: the computation yields the super-optimal pairs.

## Implementation notes

The squared blocking step is iterated from `pairs` with `pairs.card` as fuel and an early exit,
so it needs no convergence hypothesis and `decide` stays shallow.

## References

* [blutner-2000]
* [jaeger-2002]
-/

@[expose] public section

namespace BidirectionalOT

open Function OrderDual Relation
open OrderHom hiding id

universe u v

variable {X : Type*} {F : Type u} {M : Type v} {α : Type*}

open Preferences

/-! ### Computable forms -/

section Finset

variable (pairs : Finset (F × M)) (P : Preferences F M)
  [DecidableRel P.speaker] [DecidableRel P.hearer] {S : Finset (F × M)} {p : F × M}

/-- The pairs of `pairs` that `S` does not block. -/
def undominatedFinset (S : Finset (F × M)) : Finset (F × M) :=
  pairs.filter fun p ↦ ¬ Dominates P.any ↑S p

variable {pairs P} in
@[simp] theorem mem_undominatedFinset :
    p ∈ undominatedFinset pairs P S ↔ p ∈ pairs ∧ ¬ Dominates P.any ↑S p :=
  Finset.mem_filter

@[simp] theorem coe_undominatedFinset :
    (↑(undominatedFinset pairs P S) : Set (F × M)) = undominated P.any ↑pairs ↑S :=
  Finset.coe_filter _ _

theorem undominatedFinset_subset : undominatedFinset pairs P S ⊆ pairs := Finset.filter_subset _ _

theorem undominatedFinset_antitone : Antitone (undominatedFinset pairs P) := fun _ _ hST _ hp ↦
  mem_undominatedFinset.2 ⟨(mem_undominatedFinset.1 hp).1,
    fun hb ↦ (mem_undominatedFinset.1 hp).2 (hb.mono (Finset.coe_subset.2 hST))⟩

/-- Strong bidirection, computably. -/
def strongOptimal : Finset (F × M) := undominatedFinset pairs P pairs

variable {pairs P} in
@[simp] theorem mem_strongOptimal :
    p ∈ strongOptimal pairs P ↔ p ∈ pairs ∧ ¬ Dominates P.any ↑pairs p :=
  mem_undominatedFinset

theorem coe_strongOptimal : (↑(strongOptimal pairs P) : Set (F × M)) = strongOptimalSet ↑pairs P :=
  coe_undominatedFinset pairs P

variable [DecidableEq F] [DecidableEq M]

/-- The squared blocking step iterated from `S` until it is fixed, at most `n` times; the
computation behind `superoptimal`. -/
def superoptimalAux (S : Finset (F × M)) : ℕ → Finset (F × M)
  | 0 => S
  | n + 1 =>
    if undominatedFinset pairs P (undominatedFinset pairs P S) = S then S
    else superoptimalAux (undominatedFinset pairs P (undominatedFinset pairs P S)) n

private theorem superoptimalAux_spec (S : Finset (F × M)) (n : ℕ) :
    ∃ k ≤ n, superoptimalAux pairs P S n =
        (undominatedFinset pairs P ∘ undominatedFinset pairs P)^[k] S ∧
      (IsFixedPt (undominatedFinset pairs P ∘ undominatedFinset pairs P)
          (superoptimalAux pairs P S n) ∨
        k = n) := by
  induction n generalizing S with
  | zero => exact ⟨0, le_rfl, rfl, .inr rfl⟩
  | succ n ih =>
    by_cases h : undominatedFinset pairs P (undominatedFinset pairs P S) = S
    · exact ⟨0, Nat.zero_le _, by simp [superoptimalAux, h],
        .inl (by simp [superoptimalAux, h, IsFixedPt])⟩
    · obtain ⟨k, hk, hT, hfix⟩ := ih (undominatedFinset pairs P (undominatedFinset pairs P S))
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [iterate_succ_apply, comp_apply, ← hT]; simp [superoptimalAux, h]
      · simpa [superoptimalAux, h] using hfix.imp_right fun hk ↦ by omega

/-- The super-optimal pairs, computably: the squared blocking step iterated from `pairs` until
fixed, which happens within `pairs.card` steps. Equality with a literal `Finset` is closed by
`decide`. -/
def superoptimal : Finset (F × M) := superoptimalAux pairs P pairs pairs.card

private theorem isFixedPt_iterate_card {β : Type*} {g : Finset β → Finset β} (hg : Monotone g)
    {s : Finset β} (hs : g s ⊆ s) : IsFixedPt g (g^[s.card] s) := by
  have hdesc : ∀ n, g^[n + 1] s ⊆ g^[n] s := fun n ↦ by
    induction n with
    | zero => exact hs
    | succ n ih =>
      have := hg ih
      rwa [← iterate_succ_apply' g, ← iterate_succ_apply' g] at this
  have key : ∀ n, IsFixedPt g (g^[n] s) ∨ (g^[n] s).card + n ≤ s.card := fun n ↦ by
    induction n with
    | zero => exact .inr (by simp)
    | succ n ih =>
      by_cases hfix : IsFixedPt g (g^[n] s)
      · exact .inl (by rw [iterate_succ_apply', hfix.eq]; exact hfix)
      · have hlt : (g^[n + 1] s).card < (g^[n] s).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hdesc n,
            fun h ↦ hfix (by show g (g^[n] s) = g^[n] s; rw [← iterate_succ_apply' g, h])⟩)
        exact .inr (by have := ih.resolve_left hfix; omega)
  rcases key s.card with h | h
  · exact h
  · have hempty : g^[s.card] s = ∅ := Finset.card_eq_zero.1 (by omega)
    have hsub := hdesc s.card
    rw [iterate_succ_apply', hempty] at hsub
    show g (g^[s.card] s) = g^[s.card] s
    rw [hempty]
    exact Finset.subset_empty.1 hsub

theorem coe_superoptimal : (↑(superoptimal pairs P) : Set (F × M)) = superoptimalSet ↑pairs P := by
  have hcoe : ∀ n,
      (↑((undominatedFinset pairs P ∘ undominatedFinset pairs P)^[n] pairs) : Set (F × M)) =
        (undominatedSq P.any ↑pairs)^[n] ↑pairs := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; simp
  have hle : ∀ n,
      (undominatedSq P.any ↑pairs).gfp ≤ (undominatedSq P.any ↑pairs)^[n] ↑pairs := fun n ↦ by
    induction n with
    | zero => exact superoptimalSet_subset _ _
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (undominatedSq P.any ↑pairs).map_gfp.symm.le.trans
        ((undominatedSq P.any ↑pairs).monotone ih)
  obtain ⟨k, -, hT, hfix⟩ := superoptimalAux_spec pairs P pairs pairs.card
  have hfix : IsFixedPt (undominatedFinset pairs P ∘ undominatedFinset pairs P)
      (superoptimal pairs P) :=
    hfix.elim id fun hk ↦ by
      rw [superoptimal, hT, hk]
      exact isFixedPt_iterate_card
        ((undominatedFinset_antitone pairs P).comp (undominatedFinset_antitone pairs P))
        (undominatedFinset_subset pairs P (S := undominatedFinset pairs P pairs))
  have hΦ : undominatedSq P.any ↑pairs ↑(superoptimal pairs P) = ↑(superoptimal pairs P) := by
    simpa using congrArg (fun s : Finset (F × M) ↦ (↑s : Set (F × M))) hfix.eq
  refine le_antisymm (le_gfp _ hΦ.ge) ?_
  rw [superoptimal, hT, hcoe]
  exact hle k

theorem superoptimal_subset : superoptimal pairs P ⊆ pairs := by
  rw [← Finset.coe_subset, coe_superoptimal]
  exact superoptimalSet_subset _ _

theorem strongOptimal_subset_superoptimal : strongOptimal pairs P ⊆ superoptimal pairs P := by
  rw [← Finset.coe_subset, coe_strongOptimal, coe_superoptimal]
  exact strongOptimalSet_subset_superoptimalSet _ _

end Finset

/-- The fixed-point equation of a harmony, computably. A finite set of harmonies is well-founded
once the order is a preorder. -/
theorem mem_superoptimal [Preorder α] [DecidableEq F] [DecidableEq M] [DecidableLT α]
    (pairs : Finset (F × M)) (f : F × M → α) {p : F × M} :
    p ∈ superoptimal pairs (ofHarmony f) ↔
      p ∈ pairs ∧ ¬ Dominates (ofHarmony f).any ↑(superoptimal pairs (ofHarmony f)) p := by
  rw [← Finset.mem_coe, coe_superoptimal,
    mem_superoptimalSet _ _ (wellFoundedOn_ofHarmony (pairs.finite_toSet.image f).isWF),
    Finset.mem_coe]


end BidirectionalOT
