module

public import Linglib.Core.Order.BooleanSubalgebra
public import Linglib.Semantics.Exhaustification.InnocentExclusion
public import Linglib.Semantics.Questions.Partition.OfProps

/-!
# Relevance of alternatives

Fox and Katzir restrict the formal alternatives `F` of a sentence to a set `A` of contextually
relevant ones, with relevance closed under the Boolean operations. The propositions relevant
given `A` are those determined by the question `Setoid.ofProps A` that `A` raises. A sentence `p`
is exhaustively relevant given `A` when its *only*-meaning `exh A p` is relevant, and `A` is an
allowable restriction of `F` when it keeps the assertion and prunes nothing exhaustively relevant.

Exhaustifying against `A` keeps a relevant proposition relevant. Every relevant proposition is
therefore exhaustively relevant, and an allowable restriction contains every relevant formal
alternative. A sentence `p` is exhaustively relevant exactly when the question determines `p`
among the worlds where every member of `A` that `p` does not entail is false.

Relevance relative to a context set is the same notion over the subtype of the context, each
proposition restricted to it by preimage.

## Main definitions

* `Exhaustification.ExhaustivelyRelevant`: the *only*-meaning of a sentence is determined by the
  question the restriction raises.
* `Exhaustification.IsAllowableRestriction`: a restriction that keeps the assertion and prunes
  nothing exhaustively relevant.

## Main results

* `Exhaustification.exhaustivelyRelevant_iff_mem_closure`: given a finite restriction, a sentence
  is exhaustively relevant exactly when its *only*-meaning lies in the Boolean subalgebra the
  restriction generates.
* `Exhaustification.determines_exh`: exhaustification keeps a relevant proposition relevant.
* `Exhaustification.exhaustivelyRelevant_iff_determinesOn`: exhaustive relevance is determination
  by the question the alternatives raise, among the worlds where the excluded ones are false.
* `Exhaustification.IsAllowableRestriction.inter_determined_subset`: an allowable restriction
  contains every relevant formal alternative.
* `Exhaustification.determines_exhIE`: innocent exclusion keeps an alternative relevant.

## Implementation notes

Fox and Katzir state exhaustive relevance with the Boolean closure of `A`. The propositions that
`Setoid.ofProps A` determines are the closure of `A` under complements and arbitrary unions, which
is the Boolean subalgebra `A` generates when `A` is finite. Stated with the generated subalgebra,
each result below would need `A` to be finite, to form the union of the excluded alternatives.

## References

* [fox-katzir-2011]
-/

@[expose] public section

namespace Exhaustification

open BooleanSubalgebra Setoid

variable {W : Type*} {F A : Set (Set W)} {S p : Set W} {u v : W}

/-- A sentence is exhaustively relevant given a restriction when the question the restriction
raises determines its *only*-meaning. -/
def ExhaustivelyRelevant (A : Set (Set W)) (p : Set W) : Prop :=
  (ofProps A).Determines (exh A p)

/-- A restriction of the formal alternatives is allowable when it keeps the assertion and prunes
nothing exhaustively relevant. -/
structure IsAllowableRestriction (F A : Set (Set W)) (S : Set W) : Prop where
  /-- The restriction is a set of formal alternatives. -/
  subset : A ⊆ F
  /-- The restriction keeps the assertion. -/
  self_mem : S ∈ A
  /-- No pruned alternative is exhaustively relevant. -/
  not_exhaustivelyRelevant : ∀ p ∈ F \ A, ¬ ExhaustivelyRelevant A p

/-- Given a finite restriction, a sentence is exhaustively relevant exactly when its
*only*-meaning lies in the Boolean closure of the restriction. -/
theorem exhaustivelyRelevant_iff_mem_closure (hA : A.Finite) :
    ExhaustivelyRelevant A p ↔ exh A p ∈ closure A := by
  rw [← determined_ofProps hA]; rfl

theorem not_exhaustivelyRelevant_of_separates (h : ∀ a ∈ A, u ∈ a ↔ v ∈ a)
    (hu : u ∈ exh A p) (hv : v ∉ exh A p) : ¬ ExhaustivelyRelevant A p :=
  fun hp ↦ hv ((hp.iff (ofProps_iff.2 h)).1 hu)

theorem determines_excludes (A : Set (Set W)) (p : Set W) :
    (ofProps A).Determines (excludes A p) := by
  rw [excludes_eq_compl_sUnion]
  exact (Determines.sUnion fun _ (h : _ ∈ {q ∈ A | ¬ p ⊆ q}) ↦ ofProps_determines h.1).compl

/-- Exhaustification keeps a proposition among those the question of the alternatives
determines. -/
theorem determines_exh (hp : (ofProps A).Determines p) : (ofProps A).Determines (exh A p) :=
  hp.inter (determines_excludes A p)

/-- Every proposition in the Boolean closure of a restriction is exhaustively relevant. -/
theorem exhaustivelyRelevant_of_mem_closure (hp : p ∈ closure A) : ExhaustivelyRelevant A p :=
  determines_exh (closure_le_determined_ofProps hp)

/-- A sentence is exhaustively relevant exactly when the question the restriction raises
determines it among the worlds where every alternative it does not entail is false. -/
theorem exhaustivelyRelevant_iff_determinesOn :
    ExhaustivelyRelevant A p ↔ (ofProps A).DeterminesOn p (excludes A p) := by
  have hE := determines_excludes A p
  rw [ExhaustivelyRelevant, determines_iff]
  refine ⟨fun h w hw v hv hwv ↦ ?_, fun h w v hwv ↦ ?_⟩
  · simpa only [exh, Set.mem_inter_iff, hw, hv, and_true] using h w v hwv
  · by_cases hw : w ∈ excludes A p
    · have hv := (hE.iff hwv).1 hw
      simpa only [exh, Set.mem_inter_iff, hw, hv, and_true] using h hw hv hwv
    · exact iff_of_false (fun h ↦ hw h.2) fun h ↦ hw ((hE.iff hwv).2 h.2)

/-- An allowable restriction contains every formal alternative that its question determines. -/
theorem IsAllowableRestriction.inter_determined_subset (h : IsAllowableRestriction F A S) :
    F ∩ (ofProps A).determined ⊆ A :=
  fun q hq ↦ by_contra fun hqA ↦ h.not_exhaustivelyRelevant q ⟨hq.1, hqA⟩ (determines_exh hq.2)

theorem IsAllowableRestriction.inter_closure_subset (h : IsAllowableRestriction F A S) :
    F ∩ closure A ⊆ A :=
  fun _ hq ↦ h.inter_determined_subset ⟨hq.1, closure_le_determined_ofProps hq.2⟩

/-- Innocent exclusion keeps an alternative among the propositions the question of the
alternatives determines. -/
theorem determines_exhIE (hS : S ∈ A) : (ofProps A).Determines (exhᴵᴱ A S) := by
  have heq : exhᴵᴱ A S = S ∩ (⋃₀ IE A S)ᶜ := by
    ext w
    simp only [mem_exhIE_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sUnion, not_exists,
      not_and]
  exact heq ▸ (ofProps_determines hS).inter
    (Determines.sUnion fun _ (ha : _ ∈ IE A S) ↦ ofProps_determines ha.1).compl

/-- Exhaustifying a member of a finite set of alternatives stays in the Boolean closure of the
set. -/
theorem exhIE_mem_closure (hA : A.Finite) (hS : S ∈ A) : exhᴵᴱ A S ∈ closure A :=
  determined_ofProps hA ▸ determines_exhIE hS

end Exhaustification
