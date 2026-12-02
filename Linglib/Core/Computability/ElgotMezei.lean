/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Linglib.Core.Computability.GeneralizedBimachine

/-!
# Elgot–Mezei composition and decomposition

A bimachine run over the output of a Mealy machine is again a bimachine, whose right automaton
carries the map from states of the Mealy machine to right states over the image of the suffix.
Conversely, every bimachine is a right-to-left Mealy pass after a left-to-right one, the first
marking each letter with its left state. So the bimachine-computable functions are closed under
composition and are the composites of the two Mealy passes.

The same holds one level up: a generalized bimachine run over the output of a subsequential
transducer is a generalized bimachine, every generalized bimachine is a right-subsequential pass
after a Mealy pass, and the functions of generalized bimachines are closed under composition and
are the composites of the two subsequential scans.

## Main definitions

* `Bimachine.comp`: a bimachine after a Mealy machine
* `Bimachine.leftPass`, `Bimachine.rightPass`: the two Mealy passes of a bimachine
* `GeneralizedBimachine.comp`: a generalized bimachine after a subsequential transducer
* `GeneralizedBimachine.rightScan`, `GeneralizedBimachine.rightPass`: the right-to-left pass of a
  generalized bimachine, before and after the final right block is placed

## Main results

* `Bimachine.run_comp`, `Bimachine.run_eq_comp`: composition and decomposition of bimachines
* `isBimachineComputable_iff_exists_comp`, `IsBimachineComputable.comp`: the
  bimachine-computable functions are the composites of two Mealy passes, and are closed under
  composition
* `GeneralizedBimachine.run_comp`, `GeneralizedBimachine.run_eq_comp`: composition and
  decomposition of generalized bimachines
* `isGeneralizedBimachineComputable_iff_exists_comp`, `IsGeneralizedBimachineComputable.comp`:
  the functions of generalized bimachines are the composites of the two subsequential scans, and
  are closed under composition

## Implementation notes

The composition is direct, through the map-valued right state, where Mihov and Schulz's composition
of two bimachines goes through a subset construction; two bimachines compose here by decomposing
the first. Sakarovitch's decomposition has `Q × A` and `Q` in its intermediate alphabet and a first
pass with a final function; marking with `L × α` alone keeps the first pass a Mealy machine, and the
second pass of a generalized bimachine then reads the final right block off the first marked
letter it meets, through `SubsequentialTransducer.prependOn`. The decomposition of a generalized
bimachine is thereby that of its underlying bimachine, with the blocks reversed and the two final
blocks added.

[UPSTREAM] candidate: `Mathlib.Computability.Bimachine`.

## References

* [elgot-mezei-1965]
* [eilenberg-1974]
* [reutenauer-schutzenberger-1991]
* [sakarovitch-2009]
* [mihov-schulz-2019]
-/

@[expose] public section

universe u v

variable {L R σ α β γ : Type*}

namespace Bimachine

/-! ### Composition with a Mealy machine -/

section Comp

variable (B : Bimachine L R β γ) (T : Mealy σ α β)

/-- `B.comp T` runs `B` over the output of `T`. Its left state is the state of `T` and the left
state of `B` over the output so far; its right state maps the state of `T` entering the suffix to
the right state of `B` over the image of that suffix. -/
@[simps]
def comp : Bimachine (σ × L) (σ → R) α γ where
  lInit := (T.start, B.lInit)
  lStep p a := (T.step p.1 a, B.lStep p.2 (T.output p.1 a))
  rInit _ := B.rInit
  rStep m a s := B.rStep (m (T.step s a)) (T.output s a)
  output p a m := B.output p.2 (T.output p.1 a) (m (T.step p.1 a))

@[simp] theorem lStateFrom_comp (p : σ × L) (xs : List α) :
    (B.comp T).lStateFrom p xs = (T.evalFrom p.1 xs, B.lStateFrom p.2 (T.runFrom p.1 xs)) := by
  induction xs generalizing p <;> simp [*]

@[simp] theorem rStateFrom_comp (m : σ → R) (xs : List α) (s : σ) :
    (B.comp T).rStateFrom m xs s = B.rStateFrom (m (T.evalFrom s xs)) (T.runFrom s xs) := by
  induction xs generalizing s <;> simp [*]

theorem runFrom_comp (p : σ × L) (xs : List α) (m : σ → R) :
    (B.comp T).runFrom p xs m = B.runFrom p.2 (T.runFrom p.1 xs) (m (T.evalFrom p.1 xs)) := by
  induction xs generalizing p <;> simp [*]

/-- The bimachine `B.comp T` computes the composite. -/
@[simp] theorem run_comp : (B.comp T).run = B.run ∘ T.run := by
  funext xs
  simp [run, runFrom_comp, Mealy.run]

end Comp

/-! ### Decomposition into two passes -/

section Decomposition

variable (B : Bimachine L R α β)

/-- The left-to-right pass of a bimachine marks each letter with the left state before it. -/
@[simps]
def leftPass : Mealy L α (L × α) where
  start := B.lInit
  step := B.lStep
  output l a := (l, a)

@[simp] theorem evalFrom_leftPass (l : L) (xs : List α) :
    B.leftPass.evalFrom l xs = B.lStateFrom l xs := rfl

/-- The right-to-left pass of a bimachine, reading letters marked by `leftPass`, runs the right
automaton and emits the output of each letter. -/
@[simps]
def rightPass : Mealy R (L × α) β where
  start := B.rInit
  step r p := B.rStep r p.2
  output r p := B.output p.1 p.2 r

@[simp] theorem evalFrom_rightPass (l : L) (r : R) (xs : List α) :
    B.rightPass.evalFrom r (B.leftPass.runFrom l xs).reverse = B.rStateFrom r xs := by
  induction xs generalizing l <;> simp [Mealy.evalFrom_append, *]

@[simp] theorem runFrom_rightPass (l : L) (r : R) (xs : List α) :
    B.rightPass.runFrom r (B.leftPass.runFrom l xs).reverse = (B.runFrom l xs r).reverse := by
  induction xs generalizing l <;> simp [Mealy.runFrom_append, *]

/-- A bimachine is its right-to-left pass after its left-to-right pass. -/
theorem run_eq_comp : B.run = B.rightPass.runRight ∘ B.leftPass.run := by
  funext xs
  simp [run, Mealy.runRight, Mealy.run]

/-- The left state over a word is read off the last letter of the left-to-right pass. -/
theorem getLast?_run_leftPass (xs : List α) :
    ((B.leftPass.run xs).getLast?.elim B.lInit fun p ↦ B.lStep p.1 p.2) = B.lState xs := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, a, rfl⟩ <;>
    simp [Mealy.run, Mealy.runFrom_append, lState, lStateFrom_append]

end Decomposition

end Bimachine

namespace GeneralizedBimachine

/-! ### Composition with a left-to-right scan -/

section Comp

variable (B : GeneralizedBimachine L R β γ) (T : SubsequentialTransducer σ α β)

/-- `B.comp T` runs `B` over the output of `T`. Its left state is the state of `T` and the left
state of `B` over the output so far; its right state maps the state of `T` entering the suffix to
the right state of `B` over the image of that suffix, `T`'s final output included. -/
def comp : GeneralizedBimachine (σ × L) (σ → R) α γ where
  lInit := (T.start, B.lInit)
  lStep p a := (T.step p.1 a, B.lStateFrom p.2 (T.output p.1 a))
  rInit s := B.rState (T.finalOutput s)
  rStep m a s := B.rStateFrom (m (T.step s a)) (T.output s a)
  output p a m := B.emitted p.2 (T.output p.1 a) (m (T.step p.1 a))
  finalLeft m := B.finalLeft (m T.start)
  finalRight p := B.emitted p.2 (T.finalOutput p.1) B.rInit
    ++ B.finalRight (B.lStateFrom p.2 (T.finalOutput p.1))

@[simp] theorem comp_lInit : (B.comp T).lInit = (T.start, B.lInit) := rfl
@[simp] theorem comp_lStep (p : σ × L) (a : α) :
    (B.comp T).lStep p a = (T.step p.1 a, B.lStateFrom p.2 (T.output p.1 a)) := rfl
@[simp] theorem comp_rInit (s : σ) : (B.comp T).rInit s = B.rState (T.finalOutput s) := rfl
@[simp] theorem comp_rStep (m : σ → R) (a : α) (s : σ) :
    (B.comp T).rStep m a s = B.rStateFrom (m (T.step s a)) (T.output s a) := rfl
@[simp] theorem comp_output (p : σ × L) (a : α) (m : σ → R) :
    (B.comp T).output p a m = B.emitted p.2 (T.output p.1 a) (m (T.step p.1 a)) := rfl
@[simp] theorem comp_finalLeft (m : σ → R) : (B.comp T).finalLeft m = B.finalLeft (m T.start) :=
  rfl
@[simp] theorem comp_finalRight (p : σ × L) : (B.comp T).finalRight p =
    B.emitted p.2 (T.finalOutput p.1) B.rInit
      ++ B.finalRight (B.lStateFrom p.2 (T.finalOutput p.1)) := rfl

@[simp] theorem lStateFrom_comp (p : σ × L) (xs : List α) :
    (B.comp T).lStateFrom p xs = (T.evalFrom p.1 xs, B.lStateFrom p.2 (T.emitted p.1 xs)) := by
  induction xs generalizing p <;> simp [Bimachine.lStateFrom_append, *]

@[simp] theorem rStateFrom_comp (m : σ → R) (xs : List α) (s : σ) :
    (B.comp T).rStateFrom m xs s = B.rStateFrom (m (T.evalFrom s xs)) (T.emitted s xs) := by
  induction xs generalizing s <;> simp [Bimachine.rStateFrom_append, *]

theorem emitted_comp (p : σ × L) (xs : List α) (m : σ → R) :
    (B.comp T).emitted p xs m = B.emitted p.2 (T.emitted p.1 xs) (m (T.evalFrom p.1 xs)) := by
  induction xs generalizing p <;> simp [emitted_append, *]

/-- The generalized bimachine `B.comp T` computes the composite. -/
@[simp] theorem run_comp : (B.comp T).run = B.run ∘ T.run := by
  funext xs
  simp [run, Bimachine.lState, Bimachine.rState, emitted_comp, SubsequentialTransducer.run,
    SubsequentialTransducer.runFrom, emitted_append, Bimachine.rStateFrom_append,
    Bimachine.lStateFrom_append]

end Comp

/-! ### Decomposition into two passes -/

section Decomposition

variable (B : GeneralizedBimachine L R α β)

/-- The right automaton of a generalized bimachine as a transducer on letters marked by
`Bimachine.leftPass`, emitting each block reversed and, at the end, the final left block. -/
@[simps toMealy finalOutput]
def rightScan : SubsequentialTransducer R (L × α) β where
  toMealy := B.rightPass.map List.reverse
  finalOutput r := (B.finalLeft r).reverse

/-- The right-to-left pass of a generalized bimachine is its right scan after the final right
block, which is read off the first marked letter it meets. -/
def rightPass : SubsequentialTransducer (Option R) (L × α) β :=
  B.rightScan.prependOn fun o ↦ (B.finalRight (o.elim B.lInit fun p ↦ B.lStep p.1 p.2)).reverse

theorem run_rightScan_reverse_run_leftPass (xs : List α) :
    B.rightScan.run (B.leftPass.run xs).reverse
      = (B.finalLeft (B.rState xs) ++ B.emitted B.lInit xs B.rInit).reverse := by
  simp [SubsequentialTransducer.run, SubsequentialTransducer.runFrom,
    SubsequentialTransducer.emitted, Mealy.run, emitted, Bimachine.rState, List.reverse_flatten]

/-- A generalized bimachine is its right-to-left pass after its left-to-right pass
([sakarovitch-2009] Prop. V.2.7). -/
theorem run_eq_comp : B.run = B.rightPass.runRight ∘ B.leftPass.run := by
  funext xs
  simp [run, rightPass, SubsequentialTransducer.runRight, run_rightScan_reverse_run_leftPass,
    B.getLast?_run_leftPass]

end Decomposition

end GeneralizedBimachine

/-! ### The bimachine-computable functions -/

section Classes

variable {f : List α → List β} {g : List β → List γ}

/-- A bimachine-computable function after a Mealy-computable one is bimachine-computable. -/
theorem IsBimachineComputable.comp_isMealyComputable (hg : IsBimachineComputable g)
    (hf : IsMealyComputable f) : IsBimachineComputable (g ∘ f) := by
  classical
  obtain ⟨_, _, _, _, B, rfl⟩ := hg
  obtain ⟨_, _, T, rfl⟩ := hf
  exact ⟨_, inferInstance, _, inferInstance, B.comp T, B.run_comp T⟩

/-- A bimachine-computable function after the mirror image of a Mealy-computable one is
bimachine-computable. -/
theorem IsBimachineComputable.comp_of_isMealyComputable_revConj (hg : IsBimachineComputable g)
    (hf : IsMealyComputable (List.revConj f)) : IsBimachineComputable (g ∘ f) := by
  have h := (hg.revConj.comp_isMealyComputable hf).revConj
  rwa [← List.revConj_comp, List.revConj_revConj] at h

/-- A function is bimachine-computable exactly when it is a right-to-left Mealy pass after a
left-to-right one, over some intermediate alphabet. -/
theorem isBimachineComputable_iff_exists_comp {α : Type u} {β : Type v} {f : List α → List β} :
    IsBimachineComputable f ↔ ∃ (Z : Type u) (h : List α → List Z) (k : List Z → List β),
      IsMealyComputable h ∧ IsMealyComputable (List.revConj k) ∧ k ∘ h = f :=
  ⟨fun ⟨_, _, _, _, B, hB⟩ ↦ ⟨_, _, _, B.leftPass.isMealyComputable,
      (List.revConj_revConj B.rightPass.run).symm ▸ B.rightPass.isMealyComputable,
      hB ▸ B.run_eq_comp.symm⟩,
    fun ⟨_, _, _, hh, hk, e⟩ ↦ e ▸
      (isBimachineComputable_revConj_iff.mp hk.isBimachineComputable).comp_isMealyComputable hh⟩

/-- The bimachine-computable functions are closed under composition. -/
theorem IsBimachineComputable.comp (hg : IsBimachineComputable g) (hf : IsBimachineComputable f) :
    IsBimachineComputable (g ∘ f) := by
  obtain ⟨_, h, k, hh, hk, rfl⟩ := isBimachineComputable_iff_exists_comp.mp hf
  rw [← Function.comp_assoc]
  exact (hg.comp_of_isMealyComputable_revConj hk).comp_isMealyComputable hh

/-! ### The functions of generalized bimachines -/

/-- A function of a generalized bimachine after a left-subsequential one is the function of a
generalized bimachine. -/
theorem IsGeneralizedBimachineComputable.comp_isLeftSubsequential
    (hg : IsGeneralizedBimachineComputable g) (hf : IsLeftSubsequential f) :
    IsGeneralizedBimachineComputable (g ∘ f) := by
  classical
  obtain ⟨_, _, _, _, B, rfl⟩ := hg
  obtain ⟨_, _, T, rfl⟩ := hf
  exact ⟨_, inferInstance, _, inferInstance, B.comp T, B.run_comp T⟩

/-- A function of a generalized bimachine after a right-subsequential one is the function of a
generalized bimachine. -/
theorem IsGeneralizedBimachineComputable.comp_isRightSubsequential
    (hg : IsGeneralizedBimachineComputable g) (hf : IsRightSubsequential f) :
    IsGeneralizedBimachineComputable (g ∘ f) := by
  rw [← isGeneralizedBimachineComputable_revConj_iff, List.revConj_comp]
  exact hg.revConj.comp_isLeftSubsequential hf

/-- The functions of generalized bimachines are closed under composition, the functional case of
the composition theorem of Elgot and Mezei ([sakarovitch-2009] Th. IV.1.4). -/
theorem IsGeneralizedBimachineComputable.comp (hg : IsGeneralizedBimachineComputable g)
    (hf : IsGeneralizedBimachineComputable f) : IsGeneralizedBimachineComputable (g ∘ f) := by
  obtain ⟨_, _, _, _, B, rfl⟩ := hf
  rw [B.run_eq_comp, ← Function.comp_assoc]
  exact (hg.comp_isRightSubsequential B.rightPass.isRightSubsequential).comp_isLeftSubsequential
    B.leftPass.isLeftSubsequential

/-- A function is computed by a generalized bimachine exactly when it is a right-subsequential
function after a left-subsequential one, over some intermediate alphabet, Elgot and Mezei's
decomposition ([sakarovitch-2009] Th. V.2.2, with Cor. V.2.5 for the converse). -/
theorem isGeneralizedBimachineComputable_iff_exists_comp {α : Type u} {β : Type v}
    {f : List α → List β} :
    IsGeneralizedBimachineComputable f ↔
      ∃ (Z : Type u) (h : List α → List Z) (k : List Z → List β),
        IsLeftSubsequential h ∧ IsRightSubsequential k ∧ k ∘ h = f :=
  ⟨fun ⟨_, _, _, _, B, hB⟩ ↦ ⟨_, _, _, B.leftPass.isLeftSubsequential,
      B.rightPass.isRightSubsequential, hB ▸ B.run_eq_comp.symm⟩,
    fun ⟨_, _, _, hh, hk, e⟩ ↦ e ▸
      hk.isGeneralizedBimachineComputable.comp hh.isGeneralizedBimachineComputable⟩

end Classes
