module

public import Linglib.Logic.ComparativeProbability.MultiPrior

/-!
# Harrison-Trainor, Holliday & Icard (2016): cancellation axioms for comparative probability

For relations that need not be total, generalized finite cancellation is strictly stronger than
Scott's finite cancellation. The witness is a relation on the subsets of four states `a, b, c, d`:
`E ≿ F` when `E ⊇ F`, or `{a, c} ⊆ E` and `F ⊆ {b, d}`, or `{a, d} ⊆ E` and `F ⊆ {b, c}`. It is
reflexive, puts every set above `∅` and does not put `∅` above the whole space, and it satisfies
finite cancellation. It makes `{a, c} ≿ {b, d}` and `{a, d} ≿ {b, c}`, which are balanced against
two copies of `{b} ≿ {a}`, and it does not make `{a} ≿ {b}`. So no set of probability measures has
it as its unanimity order.

## Implementation notes

The states `a, b, c, d` are `0, 1, 2, 3` in `Fin 4`. Finite cancellation is proved for any
relation of the same shape: the superset order extended by pairs `T ⊆ E`, `F` disjoint from `T`,
for sets `T` through a common point.

## TODO

The paper's second proposition, the same separation on an atomless space under non-atomicity and
monotone continuity, is not formalized.

## References

* [harrison-trainor-holliday-icard-2016]
* [rios-insua-1992]
* [alon-lehrer-2014]
* [scott-1964]
-/

@[expose] public section

namespace HarrisonTrainorHollidayIcard2016

open ComparativeProbability MeasureTheory

/-- Proposition 1: `Rel E F` holds when `E ⊇ F`, or `{a, c} ⊆ E` and `F ⊆ {b, d}`, or
`{a, d} ⊆ E` and `F ⊆ {b, c}`. -/
def Rel (E F : Set (Fin 4)) : Prop :=
  F ⊆ E ∨ ({0, 2} ⊆ E ∧ F ⊆ {1, 3}) ∨ ({0, 3} ⊆ E ∧ F ⊆ {1, 2})

private theorem rel_iff (E F : Set (Fin 4)) : Rel E F ↔
    F ⊆ E ∨ ∃ T ∈ ({{0, 2}, {0, 3}} : Set (Set (Fin 4))), T ⊆ E ∧ Disjoint F T := by
  have h13 : ({1, 3} : Set (Fin 4)) = {0, 2}ᶜ := by ext s; fin_cases s <;> simp
  have h12 : ({1, 2} : Set (Fin 4)) = {0, 3}ᶜ := by ext s; fin_cases s <;> simp
  simp [Rel, h13, h12, Set.subset_compl_iff_disjoint_right]

/-- The superset order extended by the pairs `T ⊆ E`, `F` disjoint from `T`, for sets `T` through
a common point `a`, satisfies cancellation. -/
private theorem cancellation_of_common_point {W : Type*} (a : W) (𝒯 : Set (Set W))
    (ha : ∀ T ∈ 𝒯, a ∈ T) :
    Cancellation fun E F : Set W ↦ F ⊆ E ∨ ∃ T ∈ 𝒯, T ⊆ E ∧ Disjoint F T := by
  classical
  intro n x y hbal hprem
  have hb (s : W) : (x 0).indicator 1 s + ∑ i : Fin n, (x i.succ).indicator (1 : W → ℕ) s =
      (y 0).indicator 1 s + ∑ i : Fin n, (y i.succ).indicator (1 : W → ℕ) s := by
    simpa [Fin.sum_univ_succ] using congrFun hbal s
  have hle1 (A : Set W) (s : W) : A.indicator (1 : W → ℕ) s ≤ 1 := by
    by_cases h : s ∈ A <;> simp [h]
  have hmono {A B : Set W} (h : A ⊆ B) (s : W) :
      A.indicator (1 : W → ℕ) s ≤ B.indicator 1 s :=
    Set.indicator_le_indicator_of_subset h (fun _ ↦ Nat.zero_le _) s
  -- a premise through `T'` puts each point of `T'` on its left side only
  have hS {i : Fin n} {T' : Set W} (hTE' : T' ⊆ x i.succ) (hFT' : Disjoint (y i.succ) T') {s : W}
      (hs : s ∈ T') : (y i.succ).indicator (1 : W → ℕ) s + 1 ≤ (x i.succ).indicator 1 s := by
    rw [Set.indicator_of_mem (hTE' hs),
      Set.indicator_of_notMem fun h ↦ Set.disjoint_left.mp hFT' h hs]
    simp
  by_cases hall : ∀ i : Fin n, y i.succ ⊆ x i.succ
  · refine Or.inl fun s hs ↦ ?_
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hmono (hall i) s
    have h0 := hb s
    by_contra hsy
    rw [Set.indicator_of_mem hs, Set.indicator_of_notMem hsy] at h0
    simp only [Pi.one_apply] at h0
    omega
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    obtain ⟨T, hT, hTE, hFT⟩ := (hprem j).resolve_left hj
    have hA (i : Fin n) : (y i.succ).indicator (1 : W → ℕ) a ≤ (x i.succ).indicator 1 a := by
      rcases hprem i with h | ⟨T', hT', hTE', -⟩
      · exact hmono h a
      · rw [Set.indicator_of_mem (hTE' (ha T' hT'))]
        exact hle1 _ _
    -- `a` is on the left side only of each premise that is not a superset comparison
    have hothers (i : Fin n) (hij : i ≠ j) : y i.succ ⊆ x i.succ := by
      by_contra hi
      obtain ⟨T', hT', hTE', hFT'⟩ := (hprem i).resolve_left hi
      have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦
        show (y l.succ).indicator (1 : W → ℕ) a + ((if l = j then 1 else 0) +
            if l = i then 1 else 0) ≤ (x l.succ).indicator 1 a by
          rcases eq_or_ne l j with rfl | h1
          · simpa [hij.symm] using hS hTE hFT (ha T hT)
          · rcases eq_or_ne l i with rfl | h2
            · simpa [h1] using hS hTE' hFT' (ha T' hT')
            · simpa [h1, h2] using hA l
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
      have h0 := hb a
      have := hle1 (y 0) a
      omega
    have hT2 (s : W) (hs : s ∈ T) : s ∈ y 0 ∧ s ∉ x 0 := by
      have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦
        show (y l.succ).indicator (1 : W → ℕ) s + (if l = j then 1 else 0) ≤
            (x l.succ).indicator 1 s by
          rcases eq_or_ne l j with rfl | h1
          · simpa using hS hTE hFT hs
          · simpa [h1] using hmono (hothers l h1) s
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
      have h0 := hb s
      by_cases h1 : s ∈ y 0 <;> by_cases h2 : s ∈ x 0 <;> simp [h1, h2] at h0 ⊢ <;> omega
    exact Or.inr ⟨T, hT, fun s hs ↦ (hT2 s hs).1,
      Set.disjoint_left.mpr fun s hsx hs ↦ (hT2 s hs).2 hsx⟩

theorem cancellation_rel : Cancellation Rel := by
  have h := cancellation_of_common_point (0 : Fin 4) {{0, 2}, {0, 3}}
    (by rintro T (rfl | rfl) <;> simp)
  rwa [← show Rel = _ from funext₂ fun E F ↦ propext (rel_iff E F)] at h

theorem not_generalizedCancellation_rel : ¬GeneralizedCancellation Rel := fun h ↦ by
  have := h 2 1 ![{0, 2}, {0, 3}] ![{1, 3}, {1, 2}] {1} {0}
    (funext fun s ↦ by fin_cases s <;> simp [Fin.sum_univ_two])
    (fun i ↦ by fin_cases i <;> simp [Rel])
  simp [Rel] at this

/-- Proposition 1: the relation is reflexive, puts every set above `∅`, does not put `∅` above
the whole space, and satisfies finite cancellation but not generalized finite cancellation. -/
theorem separation : (∀ E, Rel E E) ∧ (∀ E, Rel E ∅) ∧ ¬Rel ∅ Set.univ ∧ Cancellation Rel ∧
    ¬GeneralizedCancellation Rel :=
  ⟨fun _ ↦ Or.inl subset_rfl, fun _ ↦ Or.inl (Set.empty_subset _),
    by rintro (h | ⟨h, -⟩ | ⟨h, -⟩) <;> exact @h 0 (by simp),
    cancellation_rel, not_generalizedCancellation_rel⟩

/-- The relation is the unanimity order of no set of probability measures. -/
theorem not_exists_set_measure : ¬∃ P : Set (Measure (Fin 4)), P.Nonempty ∧
    (∀ μ ∈ P, IsProbabilityMeasure μ) ∧ ∀ A B, Rel A B ↔ ∀ μ ∈ P, μ B ≤ μ A :=
  fun h ↦ not_generalizedCancellation_rel (exists_set_measure_iff.1 h).1

end HarrisonTrainorHollidayIcard2016
