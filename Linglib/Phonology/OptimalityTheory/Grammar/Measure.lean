module

public import Linglib.Phonology.OptimalityTheory.Grammar.Relation
public import Linglib.Core.GroupTheory.Perm.MinOn
public import Linglib.Core.Probability.UniformOn
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Preorder.Finite

/-!
# The uniform measure on the rankings of a grammar

A grammar with a ranking carries the uniform probability measure on its rankings, under which
another grammar has the share of the rankings that the two have in common. A ranking satisfies an
ERC strictly when its earliest non-neutral constraint is winner-preferring. Let `D` be a set of
non-neutral constraints that every feasible set of a grammar meets whenever it contains a
non-neutral constraint. When the permutations of the constraints that preserve `D` and the
grammar act transitively on `D`, each member of `D` comes first equally often, and the ERC holds
at the rate `|W ∩ D| / |D|`. For the grammar of a relation the condition on `D` holds when the
relation ranks `D` above the other non-neutral constraints.

## Main results

* `OptimalityTheory.Grammar.Enumeration.uniformOn_extent`: the uniform measure on the rankings of
  a grammar gives another grammar the share of the rankings they have in common.
* `OptimalityTheory.Grammar.Enumeration.uniformOn_extent_real_lex_pos`: the rate of an ERC under
  a grammar.
* `OptimalityTheory.ERC.uniformOn_real_lex_pos`: the rate of an ERC under the grammar of a
  partial order.
* `OptimalityTheory.ERC.uniformOn_real_satisfiedBy`: a uniformly random ranking satisfies an ERC
  with a non-neutral constraint at the rate `|W| / |W ∪ L|`.

## Implementation notes

The rate theorems are stated for strict satisfaction of an ERC, `toLex 0 < toLex (α ∘ σ)`, where
`ERC.SatisfiedBy` is the weak inequality. The strict form needs no side condition that some
constraint be non-neutral.

## References

* [A. Anttila, *Deriving Variation from Grammar* (1997)][anttila-1997]
* [A. Prince, *Entailed Ranking Arguments* (2002)][prince-2002]
* [J. Riggle, *Sampling Rankings* (2010)][riggle-2010]
-/

@[expose] public section

namespace OptimalityTheory

open Finset MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r : ι → ι → Prop}

omit [Fintype ι] [DecidableEq ι] in
/-- Rankings carry the discrete σ-algebra, so a distribution over rankings is a `Measure`. -/
instance : MeasurableSpace (Ranking.Enumeration ι n) := ⊤

omit [Fintype ι] [DecidableEq ι] in
instance : DiscreteMeasurableSpace (Ranking.Enumeration ι n) := ⟨fun _ ↦ trivial⟩

instance (r : ι → ι → Prop) [IsPartialOrder ι r] [DecidableRel r] [h : Nonempty
    (Ranking.Enumeration ι n)] :
    IsProbabilityMeasure
      (uniformOn ((Ranking.Enumeration.linearExtensions r : Finset
          (Ranking.Enumeration ι n)) : Set (Ranking.Enumeration ι n))) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _)
    (Ranking.Enumeration.linearExtensions_nonempty r h.some.card_eq)

open scoped ENNReal in
omit [Fintype ι] [DecidableEq ι] in
theorem Grammar.Enumeration.isProbabilityMeasure_uniformOn (G : Grammar.Enumeration ι n)
    (h : G.extent.Nonempty) :
    IsProbabilityMeasure (uniformOn G.extent) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn G.extent.toFinite h

open scoped ENNReal in
omit [Fintype ι] [DecidableEq ι] in
/-- The uniform measure on the rankings of a grammar gives another grammar the share of the
rankings that the two have in common. -/
theorem Grammar.Enumeration.uniformOn_extent (G H : Grammar.Enumeration ι n) :
    uniformOn G.extent H.extent = ((G ⊓ H).extent.ncard : ℝ≥0∞) / G.extent.ncard := by
  rw [uniformOn_apply_of_finite G.extent.toFinite, Concept.extent_inf]

/-! ### The rate of an ERC

A ranking satisfies an ERC strictly when its earliest non-neutral constraint is
winner-preferring. Let `D` be a set of non-neutral constraints that every feasible set of a
grammar meets whenever it contains a non-neutral constraint, as when a relation ranks `D` above
the remaining ones. Let the permutations preserving `D` and the grammar act transitively on `D`,
as when `D` is freely ranked. Then every ranking of the grammar decides the ERC at its earliest
member of `D`, and the rankings put each member of `D` earliest equally often, so the ERC holds
in the fraction `|W ∩ D| / |D|` of them. -/

section Rate

variable {α : ERC ι} {D : Finset ι}

/-- Let `D` be a set of non-neutral constraints of an ERC that every feasible set of a grammar
meets whenever it contains a non-neutral constraint, and let the permutations preserving `D` and
the grammar act transitively on `D`. Then the number of rankings of the grammar that strictly
satisfy the ERC, times `|D|`, is the number of its rankings times `|W ∩ D|`. -/
theorem Grammar.Enumeration.card_filter_lex_pos_mul_card (G : Grammar.Enumeration ι n)
    (hD : D ⊆ α.support)
    (h_lead : ∀ S, G.IsFeasible S → (∃ a ∈ S, a ∈ α.support) → ∃ d ∈ S, d ∈ D)
    (h_aut : ∀ d ∈ D, ∀ d' ∈ D, ∃ g : Equiv.Perm ι, g d = d' ∧ (∀ z, g z ∈ D ↔ z ∈ D) ∧
      ∀ σ : Ranking.Enumeration ι n, σ.trans g ∈ G.extent ↔ σ ∈ G.extent) :
    #(G.extent.toFinite.toFinset.filter
        fun σ : Ranking.Enumeration ι n ↦ toLex 0 < toLex (α ∘ σ)) * #D =
      #G.extent.toFinite.toFinset * #(α.W ∩ D) := by
  classical
  have key (σ : Ranking.Enumeration ι n) (hσ : σ ∈ G.extent.toFinite.toFinset) :
      toLex 0 < toLex (α ∘ σ) ↔ ∃ x ∈ α.W ∩ D, IsMinOn σ.symm D x := by
    rw [Set.Finite.mem_toFinset] at hσ
    rw [ERC.lex_pos_iff_exists_isMinOn]
    have hseg (a : ι) (ha : a ∈ α.support) : ∃ d ∈ D, σ.symm d ≤ σ.symm a := by
      obtain ⟨d, hd, hdD⟩ := h_lead _ (G.isFeasible_take hσ (σ.symm a).succ) ⟨a, by simp, ha⟩
      exact ⟨d, hdD, Fin.le_def.2 (Nat.lt_succ_iff.1 (by simpa using hd))⟩
    refine ⟨fun ⟨x, hx, hmin⟩ ↦ ?_, fun ⟨x, hx, hmin⟩ ↦ ?_⟩
    · obtain ⟨d, hd, hdx⟩ := hseg x (ERC.W_subset_support hx)
      obtain rfl : d = x := σ.symm.injective (hdx.antisymm (isMinOn_iff.1 hmin d (hD hd)))
      exact ⟨d, mem_inter.2 ⟨hx, hd⟩, hmin.of_subset (coe_subset.2 hD)⟩
    · refine ⟨x, (mem_inter.1 hx).1, isMinOn_iff.2 fun a ha ↦ ?_⟩
      obtain ⟨d, hd, hda⟩ := hseg a ha
      exact (isMinOn_iff.1 hmin d hd).trans hda
  rw [filter_congr key]
  convert Equiv.card_filter_isMinOn_symm_mul_card _ D _ fun d hd d' hd' ↦ ?_
  obtain ⟨g, hgd, hgD, hg⟩ := h_aut d hd d' hd'
  exact ⟨g, hgd, hgD, fun σ ↦ by simp only [Set.Finite.mem_toFinset]; exact hg σ⟩

/-- Under the same hypotheses, the uniform measure on the rankings of the grammar strictly
satisfies the ERC at the rate `|W ∩ D| / |D|`. -/
theorem Grammar.Enumeration.uniformOn_extent_real_lex_pos (G : Grammar.Enumeration ι n)
    (h : G.extent.Nonempty) (hD : D ⊆ α.support)
    (h_lead : ∀ S, G.IsFeasible S → (∃ a ∈ S, a ∈ α.support) → ∃ d ∈ S, d ∈ D)
    (h_aut : ∀ d ∈ D, ∀ d' ∈ D, ∃ g : Equiv.Perm ι, g d = d' ∧ (∀ z, g z ∈ D ↔ z ∈ D) ∧
      ∀ σ : Ranking.Enumeration ι n, σ.trans g ∈ G.extent ↔ σ ∈ G.extent) :
    (uniformOn G.extent).real {σ | toLex 0 < toLex (α ∘ σ)} = (#(α.W ∩ D) : ℝ) / #D := by
  classical
  have hcard := G.card_filter_lex_pos_mul_card hD h_lead h_aut
  have hinter : G.extent ∩ {σ | toLex 0 < toLex (α ∘ σ)} =
      ↑(G.extent.toFinite.toFinset.filter
        fun σ : Ranking.Enumeration ι n ↦ toLex 0 < toLex (α ∘ σ)) := by
    ext σ; simp
  rw [uniformOn_real_apply_of_finite G.extent.toFinite, hinter, Set.ncard_coe_finset,
    Set.ncard_eq_toFinset_card G.extent G.extent.toFinite]
  have hpos : 0 < #G.extent.toFinite.toFinset :=
    card_pos.2 ((Set.Finite.toFinset_nonempty _).2 h)
  rcases D.eq_empty_or_nonempty with rfl | hne
  · rw [card_empty, Nat.mul_zero, inter_empty, card_empty, Nat.mul_zero] at hcard
    have h0 : #(G.extent.toFinite.toFinset.filter
        fun σ : Ranking.Enumeration ι n ↦ toLex 0 < toLex (α ∘ σ)) = 0 :=
      card_eq_zero.2 <| filter_eq_empty_iff.2 fun σ hσ hlex ↦ by
        obtain ⟨x, hx, -⟩ := ERC.lex_pos_iff_exists_isMinOn.1 hlex
        obtain ⟨d, -, hd⟩ := h_lead _
          (G.isFeasible_take ((Set.Finite.mem_toFinset _).1 hσ) (σ.symm x).succ)
          ⟨x, by simp, ERC.W_subset_support hx⟩
        exact notMem_empty d hd
    rw [h0, inter_empty, card_empty, Nat.cast_zero, zero_div, div_zero]
  · rw [div_eq_div_iff (by exact_mod_cast hpos.ne') (by exact_mod_cast hne.card_pos.ne')]
    exact_mod_cast hcard.trans (Nat.mul_comm _ _)

/-- Let a relation rank a set `D` of non-neutral constraints of an ERC above the other
non-neutral ones, and let its automorphisms preserving `D` act transitively on `D`. Then the
number of its linear extensions that strictly satisfy the ERC, times `|D|`, is the number of its
linear extensions times `|W ∩ D|`. -/
theorem ERC.card_filter_lex_pos_mul_card [DecidableRel r] (hD : D ⊆ α.support)
    (h_lead : ∀ a ∈ α.support, a ∉ D → ∃ d ∈ D, r d a)
    (h_aut : ∀ d ∈ D, ∀ d' ∈ D, ∃ g : Equiv.Perm ι,
      g d = d' ∧ (∀ z, g z ∈ D ↔ z ∈ D) ∧ g ⁻¹'o r = r) :
    #((Ranking.Enumeration.linearExtensions r).filter
        fun σ : Ranking.Enumeration ι n ↦ toLex 0 < toLex (α ∘ σ)) * #D =
      #(Ranking.Enumeration.linearExtensions (n := n) r) * #(α.W ∩ D) := by
  have hext : (Grammar.Enumeration.ofRel r : Grammar.Enumeration ι n).extent.toFinite.toFinset =
      Ranking.Enumeration.linearExtensions r := by
    ext σ
    rw [Set.Finite.mem_toFinset, Grammar.Enumeration.mem_extent_ofRel,
      Ranking.Enumeration.mem_linearExtensions]
  rw [← hext]
  refine Grammar.Enumeration.card_filter_lex_pos_mul_card _ hD (fun S hS ⟨a, haS, ha⟩ ↦ ?_)
    fun d hd d' hd' ↦ ?_
  · by_cases haD : a ∈ D
    · exact ⟨a, haS, haD⟩
    · obtain ⟨d, hd, hda⟩ := h_lead a ha haD
      obtain ⟨σ, hσ, -⟩ := id hS
      exact ⟨d, (Grammar.Enumeration.isFeasible_ofRel ⟨σ, hσ⟩).1 hS d a hda haS, hd⟩
  · obtain ⟨g, hgd, hgD, hg⟩ := h_aut d hd d' hd'
    exact ⟨g, hgd, hgD, fun σ ↦ by
      rw [Grammar.Enumeration.mem_extent_ofRel, Grammar.Enumeration.mem_extent_ofRel,
        Ranking.Enumeration.isLinearExtension_trans_iff, hg]⟩

/-- When a grammar ranks a set `D` of non-neutral constraints above the other non-neutral ones
and its automorphisms preserving `D` act transitively on `D`, the uniform measure on its linear
extensions strictly satisfies the ERC at the rate `|W ∩ D| / |D|`. -/
theorem ERC.uniformOn_real_lex_pos [IsPartialOrder ι r] [DecidableRel r]
    (hD : D ⊆ α.support) (h_lead : ∀ a ∈ α.support, a ∉ D → ∃ d ∈ D, r d a)
    (h_aut : ∀ d ∈ D, ∀ d' ∈ D, ∃ g : Equiv.Perm ι,
      g d = d' ∧ (∀ z, g z ∈ D ↔ z ∈ D) ∧ g ⁻¹'o r = r)
    (hn : Fintype.card ι = n := by simp) :
    (uniformOn ((Ranking.Enumeration.linearExtensions r : Finset (Ranking.Enumeration ι n)) : Set
        (Ranking.Enumeration ι n))).real
        {σ : Ranking.Enumeration ι n | toLex 0 < toLex (α ∘ σ)} = (#(α.W ∩ D) : ℝ) / #D := by
  rw [uniformOn_finset_real_setOf]
  rcases D.eq_empty_or_nonempty with rfl | hne
  · -- every constraint is neutral, so no ranking satisfies the ERC strictly
    have : (Ranking.Enumeration.linearExtensions (n := n) r).filter
        (fun σ : Ranking.Enumeration ι n ↦ toLex 0 < toLex (α ∘ σ)) = ∅ :=
      filter_eq_empty_iff.2 fun σ _ hσ ↦ by
        obtain ⟨x, hx, -⟩ := ERC.lex_pos_iff_exists_isMinOn.1 hσ
        obtain ⟨d, hd, -⟩ := h_lead x (ERC.W_subset_support hx) (notMem_empty x)
        exact notMem_empty d hd
    rw [this, card_empty, inter_empty, card_empty, Nat.cast_zero, zero_div, div_zero]
  · have hpos := (Ranking.Enumeration.linearExtensions_nonempty r hn).card_pos
    rw [div_eq_div_iff (by exact_mod_cast hpos.ne') (by exact_mod_cast hne.card_pos.ne')]
    exact_mod_cast (ERC.card_filter_lex_pos_mul_card hD h_lead h_aut).trans (Nat.mul_comm _ _)

/-- A uniformly random ranking satisfies an ERC with a non-neutral constraint at the rate
`|W| / |W ∪ L|`. -/
theorem ERC.uniformOn_real_satisfiedBy (α : ERC ι) (h : ∃ k, α k ≠ .e)
    (hn : Fintype.card ι = n := by simp) :
    (uniformOn (Set.univ : Set (Ranking.Enumeration ι n))).real {σ | α.SatisfiedBy σ} =
      (#α.W : ℝ) / #α.support := by
  obtain ⟨k, hk⟩ := h
  rw [← Finset.coe_univ, uniformOn_finset_real_setOf, Finset.card_univ,
    Ranking.Enumeration.card_eq_factorial hn, div_eq_div_iff (by positivity)
      (by exact_mod_cast (Finset.card_pos.2 ⟨k, ERC.mem_support.2 hk⟩).ne')]
  exact_mod_cast
      (Ranking.Enumeration.card_eq_factorial hn ▸ α.card_filter_satisfiedBy_mul_card).trans
    (Nat.mul_comm _ _)

end Rate

end OptimalityTheory
