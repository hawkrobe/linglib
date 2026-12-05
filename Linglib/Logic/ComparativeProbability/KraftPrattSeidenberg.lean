module

public import Linglib.Logic.ComparativeProbability.FourAtoms
public import Linglib.Logic.ComparativeProbability.Scott
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases

/-!
# The Kraft–Pratt–Seidenberg theorems

This file defines Kraft, Pratt and Seidenberg's order on the subsets of five atoms and proves the
representation theorems for qualitative probabilities on a finite set. Below five atoms every
qualitative probability is induced by a probability measure. The Kraft–Pratt–Seidenberg order
satisfies de Finetti's axioms but no probability measure induces it, and adding null atoms
carries it to every larger set. Every qualitative probability on a finite set is induced by a
qualitatively additive measure.

## Main results

* `ComparativeProbability.KraftPrattSeidenberg.not_representable`: the Kraft–Pratt–Seidenberg
  order is not representable.
* `ComparativeProbability.representable_of_card_lt_five`: below five atoms every qualitative
  probability is representable.
* `ComparativeProbability.exists_not_representable_of_five_le_card`: from five atoms on, some
  qualitative probability is not representable.
* `ComparativeProbability.exists_qualAddMeasure_preimage_ge_eq`: every qualitative probability on a
  finite set is induced by a qualitatively additive measure.

## References

* [kraft-pratt-seidenberg-1959]
* [holliday-icard-2013]
-/

@[expose] public section

open MeasureTheory

namespace ComparativeProbability

/-! ### The Kraft–Pratt–Seidenberg order -/

namespace KraftPrattSeidenberg

/-- `order` lists the subsets of the atoms `p, q, r, s, t`, numbered `0, …, 4`, from least to most
likely in Kraft, Pratt and Seidenberg's counterexample (p. 415). The less likely half is
`∅ < q < r < s < qr < qs < p < pq < rs < t < qrs < rp < ps < tq < qrp < rt`; the more likely
half is their complements in reverse order, as in any additive simple ordering
(Proposition 1, p. 414). -/
def order : List (Finset (Fin 5)) :=
  let lower : List (Finset (Fin 5)) := [∅, {1}, {2}, {3}, {1, 2}, {1, 3}, {0}, {0, 1}, {2, 3},
    {4}, {1, 2, 3}, {0, 2}, {0, 3}, {1, 4}, {0, 1, 2}, {2, 4}]
  lower ++ (lower.map (·ᶜ)).reverse

/-- `rank s` is the position of `s` in the Kraft–Pratt–Seidenberg order. -/
def rank (s : Finset (Fin 5)) : ℕ := order.idxOf s

private theorem rank_sdiff : ∀ a b : Finset (Fin 5),
    rank b ≤ rank a ↔ rank (b \ a) ≤ rank (a \ b) := by
  decide

section

open scoped Classical

/-- `Rel A B` holds when `A` comes no earlier than `B` in the Kraft–Pratt–Seidenberg order. -/
noncomputable def Rel (A B : Set (Fin 5)) : Prop := rank B.toFinset ≤ rank A.toFinset

/-- The Kraft–Pratt–Seidenberg order is a qualitative probability. -/
instance : IsQualitativeProbability Rel where
  trans _ _ _ hab hbc := hbc.trans hab
  total A B := le_total _ _
  rel_bot' _ := by
    simp only [Rel, Set.bot_eq_empty, Set.toFinset_empty]
    exact (show rank ∅ = 0 by decide).trans_le (Nat.zero_le _)
  rel_iff_sdiff A B := by simp only [Rel, Set.toFinset_sdiff]; exact rank_sdiff _ _
  bot_not_ge_top := by
    simp only [Rel, Set.bot_eq_empty, Set.top_eq_univ, Set.toFinset_empty, Set.toFinset_univ]
    decide

@[simp] theorem rel_coe (A B : Finset (Fin 5)) : Rel ↑A ↑B ↔ rank B ≤ rank A := by
  simp only [Rel, Finset.toFinset_coe]

/-- No probability measure induces the Kraft–Pratt–Seidenberg order. It makes the comparisons
`p ≻ qs`, `pqs ≻ rt`, `rs ≻ pq` and `qt ≻ ps` strict, yet each atom lies on as many of their
left sides as right sides, which no probability measure allows (p. 414). -/
theorem not_representable : ¬Representable Rel := by
  rintro ⟨μ, _, hμ⟩
  let A : Fin 4 → Finset (Fin 5) := ![{0}, {0, 1, 3}, {2, 3}, {1, 4}]
  let B : Fin 4 → Finset (Fin 5) := ![{1, 3}, {2, 4}, {0, 1}, {0, 3}]
  have hlt (i : Fin 4) : AsymmRel (μ ⁻¹'o (· ≥ ·)) (A i) (B i) := by
    rw [hμ, AsymmRel, rel_coe, rel_coe]; fin_cases i <;> decide
  refine μ.not_asymmRel_of_balanced (A := fun i ↦ A i) (B := fun i ↦ B i) (funext fun s ↦ ?_)
    (fun i ↦ (hlt i).1) 0 (hlt 0)
  simp only [Finset.sum_apply, Set.indicator_apply, Finset.mem_coe]; revert s; decide

end

end KraftPrattSeidenberg

/-! ### The Kraft–Pratt–Seidenberg theorems -/

section Sorting

open MeasureTheory Finset

variable {W : Type*} [Fintype W] (r : Set W → Set W → Prop) [IsQualitativeProbability r]

/-- The atoms of a qualitative probability on a finite type can be listed in decreasing order. -/
private lemma exists_equiv_fin_sorted :
    ∃ e : Fin (Fintype.card W) ≃ W, ∀ i j, i ≤ j → r {e i} {e j} := by
  classical
  let κ : W → ℕ := fun w ↦ #{u | r {u} {w}}
  have hκ (w w' : W) (h : κ w ≤ κ w') : r {w} {w'} := by
    by_contra hn
    have hw : r {w'} {w} := (total_of r {w'} {w}).resolve_right hn
    refine h.not_gt (card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact trans_of r hu hw
    · have := hsub (show w ∈ ({u | r {u} {w}} : Finset W) by simpa using refl_of r {w})
      exact hn (by simpa using this)
  let e₀ := (Fintype.equivFin W).symm
  exact ⟨(Tuple.sort (κ ∘ e₀)).trans e₀, fun i j hij ↦ hκ _ _ (Tuple.monotone_sort (κ ∘ e₀) hij)⟩

/-- Every qualitative probability on fewer than five atoms is induced by a probability measure,
since it satisfies Scott cancellation. -/
theorem representable_of_card_lt_five [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (hcard : Fintype.card W < 5) : Representable r := by
  replace hcard : Fintype.card W ≤ 4 := by omega
  obtain ⟨e, he⟩ := exists_equiv_fin_sorted r
  let f : W → Fin 4 := fun w ↦ Fin.castLE hcard (e.symm w)
  have hf : Function.Injective f := (Fin.castLE_injective hcard).comp e.symm.injective
  have hpre (i : Fin (Fintype.card W)) : f ⁻¹' {Fin.castLE hcard i} = {e i} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f, (Fin.castLE_injective hcard).eq_iff,
      Equiv.symm_apply_eq]
  have hsort (i j : Fin 4) (hij : i ≤ j) : (Set.preimage f ⁻¹'o r) {i} {j} := by
    change r (f ⁻¹' {i}) (f ⁻¹' {j})
    by_cases hj : (j : ℕ) < Fintype.card W
    · have hi : (i : ℕ) < Fintype.card W := lt_of_le_of_lt hij hj
      have := he ⟨i, hi⟩ ⟨j, hj⟩ hij
      rwa [← hpre, ← hpre] at this
    · have hempty : f ⁻¹' {j} = ∅ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, f]
        rintro rfl
        exact hj (e.symm w).2
      rw [hempty]; exact rel_empty _
  exact (signCancellation_of_sorted _ hsort).representable.of_preimage hf

end Sorting

/-- On five or more atoms some qualitative probability is not representable: the
Kraft–Pratt–Seidenberg order on five of its atoms, with the others null. -/
theorem exists_not_representable_of_five_le_card {W : Type*} [Fintype W] [MeasurableSpace W]
    [DiscreteMeasurableSpace W] (hcard : 5 ≤ Fintype.card W) :
    ∃ r : Set W → Set W → Prop, IsQualitativeProbability r ∧ ¬Representable r := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 5) (by simpa using hcard)
  exact ⟨Set.preimage f ⁻¹'o KraftPrattSeidenberg.Rel, inferInstance, fun h ↦
    KraftPrattSeidenberg.not_representable (h.of_preimage f.injective)⟩

/-! ### Qualitatively additive representation -/

section Repr

variable {W : Type*} [Finite W] (r : Set W → Set W → Prop) [IsQualitativeProbability r]

/-- Counting the sets strictly less likely than a set ranks the sets as `r` does. -/
private theorem ncard_lt_le_ncard_lt_iff (A B : Set W) :
    {S | AsymmRel r B S}.ncard ≤ {S | AsymmRel r A S}.ncard ↔ r A B := by
  refine ⟨fun h ↦ by_contra fun hAB ↦ h.not_gt (Set.ncard_lt_ncard ?_), fun hAB ↦
    Set.ncard_le_ncard fun S hS ↦ asymmRel_of_rel_of_asymmRel hAB hS⟩
  have hBA : AsymmRel r B A := ⟨(total_of r A B).resolve_left hAB, hAB⟩
  exact ⟨fun S hS ↦ asymmRel_of_rel_of_asymmRel hBA.1 hS, fun h ↦ (h hBA).2 (refl_of r A)⟩

/-- Every qualitative probability on a finite set is
induced by a qualitatively additive measure: the number of sets strictly less likely than a
set, divided by the number strictly less likely than the whole space. Holliday and Icard's
logic FA is complete over these measures (Theorem 6, p. 523). -/
theorem exists_qualAddMeasure_preimage_ge_eq : ∃ m : QualAddMeasure ℚ W, m ⁻¹'o (· ≥ ·) = r := by
  let g : Set W → ℚ := fun A ↦ {S | AsymmRel r A S}.ncard
  have hg (A B : Set W) : r A B ↔ g B ≤ g A := by
    rw [Nat.cast_le, ncard_lt_le_ncard_lt_iff]
  have h0 : g ∅ = 0 := by simp [g, AsymmRel, rel_empty]
  have hpos : 0 < g Set.univ := h0 ▸ lt_of_not_ge ((hg ∅ Set.univ).not.mp not_rel_empty_univ)
  have hf : ((fun A ↦ g A / g Set.univ) ⁻¹'o (· ≥ ·)) = r := funext₂ fun A B ↦ propext <| by
    rw [Order.Preimage, ge_iff_le, div_le_div_iff_of_pos_right hpos, hg]
  have : IsQualitativeProbability ((fun A ↦ g A / g Set.univ) ⁻¹'o (· ≥ ·)) := hf ▸ ‹_›
  exact ⟨.ofInduced _ ((congrArg (· / g Set.univ) h0).trans (zero_div _)) (div_self hpos.ne'), hf⟩

end Repr

end ComparativeProbability
