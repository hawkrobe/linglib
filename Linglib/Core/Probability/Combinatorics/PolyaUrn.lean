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

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Appending a draw of `c` to `s` multiplies the probability by the share of `c` in the weights
raised by the counts of `s`. -/
theorem polyaUrnProb_countVec_snoc (θ : α → ℝ) {n : ℕ} (s : Fin n → α) (c : α) :
    polyaUrnProb θ (countVec (Fin.snoc s c : Fin (n + 1) → α)) =
      polyaUrnProb θ (countVec s) * ((θ c + countVec s c) / (∑ i, θ i + n)) := by
  rw [countVec_snoc, polyaUrnProb_add_single, ← Nat.cast_sum, sum_countVec]

variable {θ : α → ℝ} (hθ : ∀ i, 0 < θ i) {b : α} (hb : ∀ c, θ c ≤ θ b)
include hθ hb

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem polyaUrnProb_countVec_le_const : ∀ {n : ℕ} (s : Fin n → α),
    polyaUrnProb θ (countVec s) ≤ polyaUrnProb θ (countVec fun _ : Fin n ↦ b)
  | 0, s => by simp
  | n + 1, s => by
    have hD : (0 : ℝ) < ∑ i, θ i + n :=
      add_pos_of_pos_of_nonneg (sum_pos (fun i _ ↦ hθ i) univ_nonempty) n.cast_nonneg
    have hk : (countVec (Fin.init s) (s (Fin.last n)) : ℝ) ≤ n := by
      exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
    rw [← Fin.snoc_init_self s, ← Fin.snoc_init_self fun _ : Fin (n + 1) ↦ b,
      polyaUrnProb_countVec_snoc, polyaUrnProb_countVec_snoc]
    refine mul_le_mul (polyaUrnProb_countVec_le_const _) ?_ (div_nonneg ?_ hD.le)
      (polyaUrnProb_nonneg (fun i ↦ (hθ i).le) _)
    · rw [div_le_div_iff_of_pos_right hD]
      have : (countVec (Fin.init fun _ : Fin (n + 1) ↦ b) b : ℝ) = n := by simp [countVec, Fin.init]
      linarith [hb (s (Fin.last n))]
    · exact add_nonneg (hθ _).le (Nat.cast_nonneg _)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem eq_const_of_polyaUrnProb_countVec_const_le {n : ℕ} {s : Fin (n + 1) → α}
    (h : polyaUrnProb θ (countVec fun _ : Fin (n + 1) ↦ b) ≤ polyaUrnProb θ (countVec s)) :
    θ (s (Fin.last n)) = θ b ∧ ∀ i, s i = s (Fin.last n) := by
  have hD : (0 : ℝ) < ∑ i, θ i + n :=
    add_pos_of_pos_of_nonneg (sum_pos (fun i _ ↦ hθ i) univ_nonempty) n.cast_nonneg
  have hk : countVec (Fin.init s) (s (Fin.last n)) ≤ n := (card_filter_le _ _).trans_eq (by simp)
  have hk' : (countVec (Fin.init s) (s (Fin.last n)) : ℝ) ≤ n := by exact_mod_cast hk
  have hn : (countVec (Fin.init fun _ : Fin (n + 1) ↦ b) b : ℝ) = n := by simp [countVec, Fin.init]
  rw [← Fin.snoc_init_self s, ← Fin.snoc_init_self fun _ : Fin (n + 1) ↦ b,
    polyaUrnProb_countVec_snoc, polyaUrnProb_countVec_snoc] at h
  have h' := le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_right
    (polyaUrnProb_countVec_le_const hθ hb (Fin.init s))
    (div_nonneg (add_nonneg (hθ _).le (Nat.cast_nonneg _)) hD.le)))
    (polyaUrnProb_pos hθ _)
  rw [div_le_div_iff_of_pos_right hD, hn] at h'
  have hc := hb (s (Fin.last n))
  have hkn : countVec (Fin.init s) (s (Fin.last n)) = n := by
    refine le_antisymm hk ?_
    have : (n : ℝ) ≤ countVec (Fin.init s) (s (Fin.last n)) := by linarith
    exact_mod_cast this
  refine ⟨by linarith, Fin.lastCases rfl fun i ↦ ?_⟩
  exact (card_filter_eq_iff.1 (hkn.trans (by simp))) i (mem_univ i)

omit hb in
/-- The most probable sequences of `n` draws from the Pólya urn are the constant ones at a colour
of greatest weight. -/
theorem argmax_polyaUrn (n : ℕ) :
    univ.argmax (fun s : Fin n → α ↦ polyaUrn θ n {s}) =
      (univ.argmax θ).image fun c _ ↦ c := by
  have hle (s t : Fin n → α) : polyaUrn θ n {s} ≤ polyaUrn θ n {t} ↔
      polyaUrnProb θ (countVec s) ≤ polyaUrnProb θ (countVec t) := by
    rw [polyaUrn_singleton fun c ↦ (hθ c).le, polyaUrn_singleton fun c ↦ (hθ c).le,
      ENNReal.ofReal_le_ofReal_iff (polyaUrnProb_nonneg (fun c ↦ (hθ c).le) _)]
  ext s
  simp only [mem_argmax, mem_univ, true_and, forall_true_left, mem_image, hle]
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · obtain ⟨b, -, hb⟩ := exists_max_image univ θ univ_nonempty
    replace hb (c : α) : θ c ≤ θ b := hb c (mem_univ c)
    cases n with
    | zero => exact ⟨b, hb, Subsingleton.elim _ _⟩
    | succ n =>
      obtain ⟨h₁, h₂⟩ := eq_const_of_polyaUrnProb_countVec_const_le hθ hb (hmax fun _ ↦ b)
      exact ⟨_, fun c ↦ h₁ ▸ hb c, (funext h₂).symm⟩
  · rintro ⟨c, hc, rfl⟩ t
    exact polyaUrnProb_countVec_le_const hθ hc t

omit hθ hb in
theorem argmax_polyaUrn_const {a : ℝ} (ha : 0 < a) (n : ℕ) :
    univ.argmax (fun s : Fin n → α ↦ polyaUrn (fun _ ↦ a) n {s}) = univ.image fun c _ ↦ c := by
  rw [argmax_polyaUrn (fun _ ↦ ha), argmax_const]

end Argmax

end ProbabilityTheory
