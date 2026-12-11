/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Processing.LanguageModel.Autoregressive
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# The trajectory measure of an autoregressive sequence model

An autoregressive sequence model over a countable alphabet generates an infinite sequence of
symbols and end symbols: the first is drawn from the model after the empty prefix, and each later
one from the model after the symbols generated so far. The law of that sequence is a probability
measure on `ℕ → Option α`, built by the Ionescu-Tulcea theorem. Under it the sequences that begin
with the symbols of a string have the prefix probability of the string, and those that begin with
the string followed by an end symbol have its string probability.

## Main definitions

* `AutoregressiveSequenceModel.trajMeasure`: the law of the generated sequence.
* `AutoregressiveSequenceModel.prefixEvent`: the sequences that begin with the symbols of a
  string.
* `AutoregressiveSequenceModel.noEndBefore`: the sequences with no end symbol in the first `n`
  steps.

## Main results

* `AutoregressiveSequenceModel.trajMeasure_prefixEvent_inter`: the sequences that begin with `y`
  and continue with `o` have measure `M.prefixProb y * M.next y {o}`.
* `AutoregressiveSequenceModel.trajMeasure_noEndBefore`: the measure of no end symbol in the first
  `n` steps is the total prefix probability of the strings of length `n`.

## Implementation notes

The events studied here constrain a sequence only up to its first end symbol, so the law of what
follows an end symbol is immaterial. The step kernel continues from the symbols generated so far,
skipping end symbols.

The histories of `ProbabilityTheory.Kernel.traj` are functions on `Finset.Iic n`. They appear only
in the proof of the chain rule for the trajectory measure; every later statement is about events
of sequences.

## References

* [du-etal-2023]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace AutoregressiveSequenceModel

variable {α : Type*}

/-! ### Events of sequences -/

/-- The sequences that begin with the symbols of `x`. -/
def prefixEvent (x : List α) : Set (ℕ → Option α) := {ω | ∀ i : Fin x.length, ω i = some x[i]}

/-- The sequences with no end symbol in the first `n` steps. -/
def noEndBefore (n : ℕ) : Set (ℕ → Option α) := {ω | ∀ k < n, (ω k).isSome}

@[simp] theorem prefixEvent_nil : prefixEvent ([] : List α) = Set.univ := by simp [prefixEvent]

@[simp] theorem noEndBefore_zero : noEndBefore (α := α) 0 = Set.univ := by simp [noEndBefore]

theorem prefixEvent_concat (y : List α) (a : α) :
    prefixEvent (y ++ [a]) = prefixEvent y ∩ {ω | ω y.length = some a} := by
  ext ω
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun h i ↦ ?_⟩
  · simpa [List.getElem_append_left i.2] using h ⟨i, by simp⟩
  · simpa using h ⟨y.length, by simp⟩
  · obtain hi | hi := (Nat.lt_succ_iff_lt_or_eq.1 (by simpa using i.2) : i.1 < y.length ∨ _)
    · simpa [List.getElem_append_left hi] using h.1 ⟨i, hi⟩
    · simpa [List.getElem_append, hi] using h.2

theorem noEndBefore_antitone : Antitone (noEndBefore (α := α)) :=
  fun _ _ h _ hω k hk ↦ hω k (hk.trans_le h)

theorem noEndBefore_eq_iUnion (n : ℕ) :
    noEndBefore n = ⋃ x : {x : List α // x.length = n}, prefixEvent x.1 := by
  ext ω
  simp only [noEndBefore, Set.mem_ofPred_eq, Set.mem_iUnion, prefixEvent]
  refine ⟨fun h ↦ ⟨⟨List.ofFn fun i : Fin n ↦ (ω i).get (h i i.2), by simp⟩, fun i ↦ by simp⟩, ?_⟩
  rintro ⟨x, hx⟩ k hk
  have := hx ⟨k, by rw [x.2]; exact hk⟩
  simp [this]

theorem pairwise_disjoint_prefixEvent (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun x : {x : List α // x.length = n} ↦ prefixEvent x.1) := by
  refine fun x y hxy ↦ Set.disjoint_left.2 fun ω hx hy ↦ hxy (Subtype.ext ?_)
  refine List.ext_getElem (x.2.trans y.2.symm) fun i h₁ h₂ ↦ Option.some_injective _ ?_
  exact (hx ⟨i, h₁⟩).symm.trans (hy ⟨i, h₂⟩)

/-! ### Finite histories -/

/-- The symbols of a finite history before its first end symbol. -/
def histPrefix (n : ℕ) (h : Π _ : Iic n, Option α) : List α :=
  (List.ofFn fun i : Fin (n + 1) ↦ h ⟨i, mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).reduceOption

/-- The history through step `n` of a history through step `n + 1`. -/
def restr (n : ℕ) (h : Π _ : Iic (n + 1), Option α) : Π _ : Iic n, Option α :=
  Preorder.frestrictLe₂ (π := fun _ ↦ Option α) n.le_succ h

/-- The history through step `n` that spells `y` and then repeats `o`. -/
def histOf (n : ℕ) (y : List α) (o : Option α) : Π _ : Iic n, Option α :=
  fun i ↦ if h : i.1 < y.length then some y[i.1] else o

theorem histPrefix_histOf {n : ℕ} {y : List α} (hy : y.length = n) (a : α) :
    histPrefix n (histOf n y (some a)) = y ++ [a] := by
  have : (List.ofFn fun i : Fin (n + 1) ↦
      histOf n y (some a) ⟨i, mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩) = (y ++ [a]).map some := by
    refine List.ext_getElem (by simp [hy]) fun i h₁ h₂ ↦ ?_
    by_cases hi : i < y.length <;>
      simp [histOf, hi, List.getElem_append, List.getElem_ofFn, -List.ofFn_succ]
  rw [histPrefix, this, List.reduceOption, List.filterMap_map]
  simp

theorem restr_histOf {n : ℕ} {y : List α} (hy : y.length = n) (a : α) (o : Option α) :
    restr n (histOf (n + 1) (y ++ [a]) o) = histOf n y (some a) := by
  funext i
  have hi := mem_Iic.1 i.2
  by_cases h : i.1 < y.length
  · simp [restr, histOf, h]
    omega
  · have : i.1 = y.length := by omega
    simp [restr, histOf, this]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

@[measurability]
theorem measurableSet_prefixEvent (x : List α) : MeasurableSet (prefixEvent x) := by
  rw [prefixEvent, Set.ofPred_forall]
  exact .iInter fun i ↦ measurable_pi_apply (i : ℕ) (measurableSet_singleton _)

theorem measurableSet_apply_eq (n : ℕ) (o : Option α) :
    MeasurableSet {ω : ℕ → Option α | ω n = o} :=
  (measurableSet_singleton o).preimage (measurable_pi_apply n)

@[measurability]
theorem measurableSet_noEndBefore (n : ℕ) : MeasurableSet (noEndBefore (α := α) n) := by
  simp_rw [noEndBefore, Set.ofPred_forall, ← Option.ne_none_iff_isSome]
  exact .iInter fun k ↦ .iInter fun _ ↦
    ((measurableSet_singleton (none : Option α)).preimage (measurable_pi_apply k)).compl

/-! ### The trajectory measure -/

variable [Countable α] (M : AutoregressiveSequenceModel α)

/-- The next-symbol kernel as a function of the history through step `n`. -/
noncomputable def step (n : ℕ) : Kernel (Π _ : Iic n, Option α) (Option α) :=
  M.next.comap (histPrefix n) .of_discrete

instance (n : ℕ) : IsMarkovKernel (M.step n) := by unfold step; infer_instance

/-- The law of the infinite sequence of symbols and end symbols. -/
noncomputable def trajMeasure : Measure (ℕ → Option α) :=
  (Kernel.traj (X := fun _ ↦ Option α) M.step 0) ∘ₘ ((M.next []).map fun o _ ↦ o)

instance : IsProbabilityMeasure M.trajMeasure := by
  have : IsProbabilityMeasure ((M.next []).map fun o (_ : Iic 0) ↦ o) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance
  unfold trajMeasure; infer_instance

/-- The law of the history through step `n`. -/
noncomputable def histMeasure (n : ℕ) : Measure (Π _ : Iic n, Option α) :=
  M.trajMeasure.map (Preorder.frestrictLe (π := fun _ ↦ Option α) n)

theorem histMeasure_eq (n : ℕ) : M.histMeasure n =
    Kernel.partialTraj (X := fun _ ↦ Option α) M.step 0 n ∘ₘ ((M.next []).map fun o _ ↦ o) := by
  rw [histMeasure, trajMeasure, Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe]

theorem histMeasure_succ (n : ℕ) : M.histMeasure (n + 1) =
    Kernel.partialTraj (X := fun _ ↦ Option α) M.step n (n + 1) ∘ₘ M.histMeasure n := by
  rw [histMeasure_eq, histMeasure_eq, Measure.comp_assoc,
    ← Kernel.partialTraj_succ_eq_comp n.zero_le]

theorem partialTraj_succ_singleton (n : ℕ) (g : Π _ : Iic n, Option α)
    (h : Π _ : Iic (n + 1), Option α) :
    Kernel.partialTraj (X := fun _ ↦ Option α) M.step n (n + 1) g {h} =
      ({restr n h} : Set (Π _ : Iic n, Option α)).indicator
        (fun g ↦ M.step n g {h ⟨n + 1, by simp⟩}) g := by
  have hS : MeasurableSet (IicProdIoc (X := fun _ ↦ Option α) n (n + 1) ⁻¹' {h}) :=
    measurable_IicProdIoc (measurableSet_singleton _)
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply' _ (by fun_prop) _ (measurableSet_singleton _),
    Kernel.id_prod_apply' _ _ hS, Kernel.map_apply' _ (by fun_prop) _ (measurable_prodMk_left hS)]
  by_cases hg : g = restr n h
  · rw [Set.indicator_of_mem (by simpa using hg)]
    congr 1
    ext o
    subst hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · intro ho
      simpa [IicProdIoc, MeasurableEquiv.piSingleton] using
        congrFun ho ⟨n + 1, by simp⟩
    · rintro rfl
      ext i
      by_cases hi : i.1 ≤ n
      · simp [IicProdIoc, hi, restr]
      · have hi' : i.1 = n + 1 := by have := mem_Iic.1 i.2; omega
        obtain ⟨i, hi₂⟩ := i
        subst hi'
        simp [IicProdIoc, MeasurableEquiv.piSingleton]
  · rw [Set.indicator_of_notMem (by simpa using hg)]
    convert measure_empty (μ := M.step n g)
    refine Set.eq_empty_of_forall_notMem fun o ho ↦ hg ?_
    exact (congrFun (frestrictLe₂_comp_IicProdIoc (X := fun _ ↦ Option α) n.le_succ)
      (g, MeasurableEquiv.piSingleton (X := fun _ ↦ Option α) n o)).symm.trans
      (congrArg (restr n) (Set.mem_singleton_iff.1 ho))

theorem histMeasure_succ_singleton (n : ℕ) (h : Π _ : Iic (n + 1), Option α) :
    M.histMeasure (n + 1) {h} = M.histMeasure n {restr n h} *
      M.step n (restr n h) {h ⟨n + 1, by simp⟩} := by
  rw [histMeasure_succ, Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _)]
  simp_rw [partialTraj_succ_singleton]
  rw [lintegral_indicator (measurableSet_singleton _), lintegral_singleton, mul_comm]

/-- The histories that spell `y` and then `o` have probability the prefix probability of `y`
times the probability of `o` after it. -/
theorem histMeasure_histOf (n : ℕ) (y : List α) (hy : y.length = n) (o : Option α) :
    M.histMeasure n {histOf n y o} = M.prefixProb y * M.next y {o} := by
  induction n generalizing y o with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hy
    rw [histMeasure_eq, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_apply .of_discrete (measurableSet_singleton _), prefixProb_nil, one_mul]
    congr 1
    ext o'
    simp [histOf, funext_iff]
  | succ n ih =>
    rcases List.eq_nil_or_concat y with rfl | ⟨y, a, rfl⟩
    · simp at hy
    rw [List.concat_eq_append] at hy ⊢
    have hy' : y.length = n := by simpa using hy
    rw [histMeasure_succ_singleton, restr_histOf hy', ih y hy' (some a), prefixProb_concat]
    congr 2
    · exact congrArg M.next (histPrefix_histOf hy' a)
    · simp [histOf, hy']

/-- The sequences that begin with `y` and continue with `o` have the prefix probability of `y`
times the probability of `o` after it. -/
theorem trajMeasure_prefixEvent_inter (y : List α) (o : Option α) :
    M.trajMeasure (prefixEvent y ∩ {ω | ω y.length = o}) = M.prefixProb y * M.next y {o} := by
  rw [← M.histMeasure_histOf y.length y rfl o, histMeasure,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, prefixEvent, Set.mem_ofPred_eq, Set.mem_preimage,
    Set.mem_singleton_iff, funext_iff, histOf, Preorder.frestrictLe, Finset.restrict]
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · split_ifs with hi
    · exact h.1 ⟨i, hi⟩
    · rw [← h.2, show i.1 = y.length by have := mem_Iic.1 i.2; omega]
  · simpa [i.2] using h ⟨i, mem_Iic.2 i.2.le⟩
  · simpa using h ⟨y.length, mem_Iic.2 le_rfl⟩

/-- The sequences that begin with the symbols of `x` have its prefix probability. -/
theorem trajMeasure_prefixEvent (x : List α) : M.trajMeasure (prefixEvent x) = M.prefixProb x := by
  rcases List.eq_nil_or_concat x with rfl | ⟨y, a, rfl⟩
  · simp
  · rw [List.concat_eq_append, prefixEvent_concat, trajMeasure_prefixEvent_inter,
      prefixProb_concat]

/-- The sequences that spell `x` and then end have its string probability. -/
theorem trajMeasure_prefixEvent_inter_none (x : List α) :
    M.trajMeasure (prefixEvent x ∩ {ω | ω x.length = none}) = M.stringProb x :=
  M.trajMeasure_prefixEvent_inter x none

/-- The probability of no end symbol in the first `n` steps is the total prefix probability of the
strings of length `n`. -/
theorem trajMeasure_noEndBefore (n : ℕ) :
    M.trajMeasure (noEndBefore n) = ∑' x : {x : List α // x.length = n}, M.prefixProb x := by
  rw [noEndBefore_eq_iUnion, measure_iUnion (pairwise_disjoint_prefixEvent n) fun x ↦
    measurableSet_prefixEvent x.1]
  exact tsum_congr fun x ↦ M.trajMeasure_prefixEvent x

/-- The probability that the first end symbol is at step `n` is the total string probability of
the strings of length `n`. -/
theorem trajMeasure_noEndBefore_inter (n : ℕ) :
    M.trajMeasure (noEndBefore n ∩ {ω | ω n = none}) =
      ∑' x : {x : List α // x.length = n}, M.stringProb x := by
  rw [noEndBefore_eq_iUnion, Set.iUnion_inter, measure_iUnion
    (fun x y hxy ↦ (pairwise_disjoint_prefixEvent n hxy).mono Set.inter_subset_left
      Set.inter_subset_left)
    fun x ↦ (measurableSet_prefixEvent x.1).inter (measurableSet_apply_eq n none)]
  exact tsum_congr fun x ↦ by rw [← M.trajMeasure_prefixEvent_inter_none x, x.2]

end AutoregressiveSequenceModel
