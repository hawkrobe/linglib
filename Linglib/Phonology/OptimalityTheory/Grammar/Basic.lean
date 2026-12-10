module

public import Linglib.Phonology.OptimalityTheory.ElementaryRankingCondition
public import Mathlib.Order.Concept

/-!
# Optimality-theoretic grammars

A set of elementary ranking conditions delimits the rankings that satisfy all of them, and a set
of rankings delimits the conditions that all of them satisfy. An Optimality-theoretic grammar over
`n` constraints is a set of rankings closed under this correspondence together with its
conditions: a formal concept of the satisfaction relation between rankings and ERCs. Its extent is
the set of its rankings and its intent the set of ERCs they all satisfy, so that distinct sets of
conditions can present the same grammar.

Grammars are a complete lattice under inclusion of their rankings, mathlib's concept lattice. The
meet of two grammars has the rankings they share, the join is the least grammar containing the
rankings of both, the top has every ranking, and the bottom is the grammar of all conditions.

## Main definitions

* `OptimalityTheory.Grammar.Enumeration`, `OptimalityTheory.Grammar`: the grammars over the
  constraints `ι`.
* `OptimalityTheory.Grammar.Enumeration.ofERCs`: the grammar presented by a set of ERCs.

## Main results

* `OptimalityTheory.Grammar.Enumeration.ofERCs_eq_iff`: two sets of ERCs present the same grammar
  iff the same rankings satisfy them.
* `OptimalityTheory.Grammar.Enumeration.eq_bot_iff_extent`: over at least one constraint, the
  bottom grammar is the one with no ranking.

## Implementation notes

A grammar need not have a ranking: the grammar of an inconsistent set of conditions is the
bottom of the lattice, where Merchant and Riggle consider consistent sets only. Consistency is the
hypothesis `G.extent.Nonempty` of the statements that need it.

## References

* [N. Merchant, J. Riggle, *OT grammars, beyond partial orders: ERC sets and antimatroids*
  (2016)][merchant-riggle-2016]
* [A. Prince, *Entailed Ranking Arguments* (2002)][prince-2002]
-/

@[expose] public section

namespace OptimalityTheory

variable {ι : Type*} {n : ℕ}

/-- An *Optimality-theoretic grammar* over the constraints `ι`: a formal concept of the satisfaction
relation between rankings and ERCs. Its extent is the set of its rankings and its intent the set
of ERCs that all of them satisfy. -/
abbrev Grammar.Enumeration (ι : Type*) (n : ℕ) :=
  Concept (Ranking.Enumeration ι n) (ERC ι) ERC.SatisfiedBy

/-- The grammars over the constraints `ι`, with rankings given by the constraints alone. What is
proved of a `Grammar.Enumeration ι n` holds of it. -/
abbrev Grammar (ι : Type*) [Fintype ι] := Grammar.Enumeration ι (Fintype.card ι)

namespace Grammar.Enumeration

variable {E E' : Set (ERC ι)} {σ : Ranking.Enumeration ι n} {G : Grammar.Enumeration ι n}

/-- The grammar presented by a set of ERCs, whose rankings are those satisfying all of them. -/
abbrev ofERCs (E : Set (ERC ι)) : Grammar.Enumeration ι n := Concept.ofAttributes _ E

theorem mem_extent_ofERCs : σ ∈ (ofERCs E).extent ↔ ∀ α ∈ E, α.SatisfiedBy σ := Iff.rfl

theorem coe_linearExtensions [Fintype ι] [DecidableEq ι] (E : Finset (ERC ι)) :
    ((ERC.linearExtensions E : Finset (Ranking.Enumeration ι n)) : Set (Ranking.Enumeration ι n)) =
      (ofERCs (E : Set (ERC ι))).extent := by
  ext σ
  rw [Finset.mem_coe, ERC.mem_linearExtensions, mem_extent_ofERCs]
  rfl

theorem mem_extent_iff : σ ∈ G.extent ↔ ∀ α ∈ G.intent, α.SatisfiedBy σ :=
  ⟨fun h _ hα ↦ G.rel_extent_intent h hα, fun h ↦ by rw [← G.lowerPolar_intent]; exact h⟩

/-- Two sets of ERCs present the same grammar iff the same rankings satisfy them. -/
theorem ofERCs_eq_iff : (ofERCs E : Grammar.Enumeration ι n) = ofERCs E' ↔
    ∀ σ : Ranking.Enumeration ι n, (∀ α ∈ E, α.SatisfiedBy σ) ↔ ∀ α ∈ E', α.SatisfiedBy σ :=
  Concept.extent_injective.eq_iff.symm.trans Set.ext_iff

/-- Over at least one constraint the bottom grammar has no ranking, since no ranking satisfies
the ERC with every constraint loser-preferring. -/
theorem extent_bot [Nonempty ι] : (⊥ : Grammar.Enumeration ι n).extent = ∅ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine Set.eq_empty_of_forall_notMem fun σ hσ ↦ ?_
  have h : ERC.SatisfiedBy σ (fun _ ↦ .L) :=
    Concept.extent_subset_extent_iff.2 (bot_le (a := ofERCs {fun _ ↦ .L})) hσ
      (Set.mem_singleton _)
  obtain ⟨w, hw, -⟩ := (ERC.satisfiedBy_iff_dominance σ _).1 h i rfl
  exact absurd hw (by decide)

/-- A grammar over at least one constraint is inconsistent iff it has no ranking. -/
theorem eq_bot_iff_extent [Nonempty ι] : G = ⊥ ↔ G.extent = ∅ :=
  ⟨fun h ↦ h ▸ extent_bot, fun h ↦ Concept.ext (h.trans extent_bot.symm)⟩

/-- Two grammars share no ranking when an ERC of the one and an ERC of the other fuse to an ERC
with an `L` and no `W`. -/
theorem ofERCs_inf_ofERCs_eq_bot [Nonempty ι] {α β : ERC ι} (hα : α ∈ E) (hβ : β ∈ E')
    (h : (α.fuse β).IsContradictory) : (ofERCs E ⊓ ofERCs E' : Grammar.Enumeration ι n) = ⊥ :=
  eq_bot_iff_extent.2 <| Set.eq_empty_of_forall_notMem fun _ ⟨h₁, h₂⟩ ↦
    ERC.not_satisfiedBy_of_isContradictory_fuse h (h₁ hα) (h₂ hβ)

end Grammar.Enumeration

end OptimalityTheory
