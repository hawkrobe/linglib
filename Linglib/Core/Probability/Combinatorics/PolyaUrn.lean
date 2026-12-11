/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.Argmax
public import Linglib.Core.Probability.Exchangeable.Counts
public import Linglib.Core.Probability.Kernel.IonescuTulcea.SeqLaw
public import Linglib.Core.Probability.Kernel.OfWeights
public import Linglib.Core.Probability.Combinatorics.PolyaUrnProb

/-!
# The Pólya urn

A Pólya urn holds balls of the colours in `α` with weights `θ`. After draws in which colour `c`
came up `x c` times, the next draw is `c` with probability proportional to `θ c + x c`, and the
law of the first `n` draws is the sequence law of this prediction rule. The probability of a
sequence depends only on its counts, so the sequence is exchangeable.

## Main definitions

* `ProbabilityTheory.polyaUrnRule`: the prediction rule, a kernel from sequences to colours.
* `ProbabilityTheory.polyaUrn θ n`: the law of the first `n` draws.

## Main statements

* `ProbabilityTheory.polyaUrn_singleton`: the probability of a sequence is `polyaUrnProb` of its
  counts.
* `ProbabilityTheory.smulInvariantMeasure_polyaUrn`: the drawn sequence is exchangeable.
* `ProbabilityTheory.polyaUrn_real_setOf_countVec_eq`: the law of the counts is
  `polyaUrnCountProb`.
* `ProbabilityTheory.argmax_polyaUrn`: the most probable sequences are the constant ones at a
  colour of greatest weight.

## Implementation notes

The weights are a plain function `θ : α → ℝ`. The prediction rule is `Kernel.ofWeights` of the
weights `θ c + x c`, which is the zero measure where they all vanish, so the probability of a
sequence and exchangeability need only `0 ≤ θ`; the law is a probability measure when `0 < θ`.
One draw of `c` adds `Pi.single c 1` to the counts, so each step of a sequence is conjugacy there.

## TODO

* The frequencies of the colours among the draws converge almost surely to a limit with the
  Dirichlet law; the urn as a Dirichlet mixture of independent draws is in
  `Linglib.Core.Probability.Combinatorics.PolyaUrnProcess`.
* With `m` colours of weight `κ`, the partition of the draws by colour is the Pitman–Yor
  partition with discount `-κ` and concentration `m κ`.

## References

* [pitman-2006]
-/

@[expose] public section

open Finset MeasureTheory

namespace ProbabilityTheory

variable {α : Type*}

/-! ### The law of the draws -/

section Law

variable [DecidableEq α] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  (θ : α → ℝ)

/-- The Pólya urn prediction rule: after the draws `s`, colour `c` is drawn with probability
proportional to `θ c + countVec s c` ([pitman-2006] Exercise 2.2.2). -/
noncomputable def polyaUrnRule (n : ℕ) : Kernel (Fin n → α) α :=
  Kernel.ofWeights fun s c ↦ ENNReal.ofReal (θ c + countVec s c)

instance (n : ℕ) : IsFiniteKernel (polyaUrnRule θ n) :=
  inferInstanceAs (IsFiniteKernel (Kernel.ofWeights _))

/-- The *Pólya urn*: the law of the first `n` draws from the urn with weights `θ`. -/
noncomputable def polyaUrn (n : ℕ) : Measure (Fin n → α) :=
  seqLaw (polyaUrnRule θ) n

variable {θ}

theorem polyaUrnRule_apply_singleton (hθ : ∀ i, 0 ≤ θ i) {n : ℕ} (s : Fin n → α) (c : α) :
    polyaUrnRule θ n s {c} =
      ENNReal.ofReal ((θ c + countVec s c) / (∑ i, θ i + ∑ i, (countVec s i : ℝ))) := by
  rw [polyaUrnRule, Kernel.ofWeights_ofReal_apply_singleton
    (w := fun (s : Fin n → α) c ↦ θ c + countVec s c)
    (fun b ↦ add_nonneg (hθ b) (Nat.cast_nonneg _)), sum_add_distrib]

theorem isMarkovKernel_polyaUrnRule [Nonempty α] (hθ : ∀ i, 0 < θ i) (n : ℕ) :
    IsMarkovKernel (polyaUrnRule θ n) :=
  Kernel.isMarkovKernel_ofWeights
    (fun _ ↦ ⟨Classical.arbitrary α, (ENNReal.ofReal_pos.2
      (add_pos_of_pos_of_nonneg (hθ _) (Nat.cast_nonneg _))).ne'⟩)
    fun _ _ ↦ ENNReal.ofReal_ne_top

theorem isProbabilityMeasure_polyaUrn [Nonempty α] (hθ : ∀ i, 0 < θ i) (n : ℕ) :
    IsProbabilityMeasure (polyaUrn θ n) :=
  have := isMarkovKernel_polyaUrnRule hθ
  isProbabilityMeasure_seqLaw n

variable (hθ : ∀ i, 0 ≤ θ i)
include hθ

theorem polyaUrn_singleton : ∀ {n : ℕ} (s : Fin n → α),
    polyaUrn θ n {s} = ENNReal.ofReal (polyaUrnProb θ (countVec s))
  | 0, s => by simp [polyaUrn, Subsingleton.elim s default]
  | n + 1, s => by
    rw [polyaUrn, ← Fin.snoc_init_self s, seqLaw_succ_singleton_snoc, ← polyaUrn,
      polyaUrn_singleton, polyaUrnRule_apply_singleton hθ,
      ← ENNReal.ofReal_mul (polyaUrnProb_nonneg hθ _), countVec_snoc, polyaUrnProb_add_single]

theorem polyaUrn_real_singleton {n : ℕ} (s : Fin n → α) :
    (polyaUrn θ n).real {s} = polyaUrnProb θ (countVec s) := by
  rw [measureReal_def, polyaUrn_singleton hθ, ENNReal.toReal_ofReal (polyaUrnProb_nonneg hθ _)]

/-- The law of the counts: the sequences with the count vector of `s` have total probability
`polyaUrnCountProb`, the Dirichlet-multinomial probability of the counts. -/
theorem polyaUrn_real_setOf_countVec_eq {n : ℕ} (s : Fin n → α) :
    (polyaUrn θ n).real ({t | countVec t = countVec s} : Set (Fin n → α)) =
      polyaUrnCountProb θ (countVec s) := by
  have hF : ({t | countVec t = countVec s} : Set (Fin n → α)) =
      ↑({t | countVec t = countVec s} : Finset (Fin n → α)) := by simp
  rw [hF, measureReal_def, ← sum_measure_singleton, sum_congr rfl fun t ht ↦ by
      rw [polyaUrn_singleton hθ, (mem_filter.1 ht).2], sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (polyaUrnProb_nonneg hθ _),
    card_filter_countVec_eq_multinomial, polyaUrnCountProb]

/-- The sequence drawn from a Pólya urn is exchangeable ([pitman-2006] Exercise 2.2.2). -/
theorem smulInvariantMeasure_polyaUrn (n : ℕ) :
    SMulInvariantMeasure (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → α) (polyaUrn θ n) :=
  smulInvariantMeasure_perm_iff_countVec.2 fun s t h ↦ by
    rw [polyaUrn_singleton hθ, polyaUrn_singleton hθ, h]

end Law

section Argmax

variable [DecidableEq α] [Fintype α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- The most probable sequences of `n` draws from the Pólya urn are the constant ones at a colour
of greatest weight. -/
theorem argmax_polyaUrn {θ : α → ℝ} (hθ : ∀ i, 0 < θ i) (n : ℕ) :
    univ.argmax (fun s : Fin n → α ↦ polyaUrn θ n {s}) =
      (univ.argmax θ).image fun c _ ↦ c := by
  have hD : 0 < (ascPochhammer ℝ n).eval (∑ c, θ c) :=
    ascPochhammer_pos _ _ (sum_pos (fun c _ ↦ hθ c) univ_nonempty)
  have hle (s t : Fin n → α) : polyaUrn θ n {s} ≤ polyaUrn θ n {t} ↔
      ∏ c, (ascPochhammer ℝ (countVec s c)).eval (θ c) ≤
        ∏ c, (ascPochhammer ℝ (countVec t c)).eval (θ c) := by
    rw [polyaUrn_singleton fun c ↦ (hθ c).le, polyaUrn_singleton fun c ↦ (hθ c).le,
      ENNReal.ofReal_le_ofReal_iff (polyaUrnProb_nonneg (fun c ↦ (hθ c).le) _), polyaUrnProb,
      polyaUrnProb, sum_countVec, sum_countVec, div_le_div_iff_of_pos_right hD]
  have hconst (c₀ : α) :
      ∏ c, (ascPochhammer ℝ (countVec (fun _ : Fin n ↦ c₀) c)).eval (θ c) =
        (ascPochhammer ℝ n).eval (θ c₀) := by
    rw [prod_eq_single c₀ (fun c _ hc ↦ by simp [countVec, Ne.symm hc]) (by simp)]
    simp [countVec]
  ext s
  simp only [mem_argmax, mem_univ, true_and, forall_true_left, mem_image, hle]
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · obtain ⟨b, -, hb⟩ := exists_max_image univ θ univ_nonempty
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨b, fun c ↦ hb c (mem_univ c), Subsingleton.elim _ _⟩
    have hs (i j : Fin n) : s i = s j := by
      by_contra hne
      refine (hmax fun _ ↦ b).not_gt ?_
      rw [hconst]
      simpa [sum_countVec] using prod_ascPochhammer_eval_lt (c := countVec s)
        (fun c _ ↦ (hθ c).le) (fun c _ ↦ hb c (mem_univ c)) (hθ b) (mem_univ _) (mem_univ _) hne
        (card_ne_zero.2 ⟨i, by simp⟩) (card_ne_zero.2 ⟨j, by simp⟩)
    obtain ⟨c₀, rfl⟩ : ∃ c₀, s = fun _ ↦ c₀ := ⟨s ⟨0, hn⟩, funext fun i ↦ hs i _⟩
    refine ⟨c₀, fun c ↦ le_of_not_gt fun hc ↦ (hmax fun _ ↦ c).not_gt ?_, rfl⟩
    rw [hconst, hconst]
    exact strictMonoOn_ascPochhammer_eval hn.ne' (hθ _).le (hθ c).le hc
  · rintro ⟨c, hc, rfl⟩ t
    rw [hconst]
    simpa [sum_countVec] using prod_ascPochhammer_eval_le (s := univ) (c := countVec t)
      (fun i _ ↦ (hθ i).le) fun i _ ↦ hc i

theorem argmax_polyaUrn_const {a : ℝ} (ha : 0 < a) (n : ℕ) :
    univ.argmax (fun s : Fin n → α ↦ polyaUrn (fun _ ↦ a) n {s}) = univ.image fun c _ ↦ c := by
  rw [argmax_polyaUrn (fun _ ↦ ha), argmax_const]

end Argmax

end ProbabilityTheory
