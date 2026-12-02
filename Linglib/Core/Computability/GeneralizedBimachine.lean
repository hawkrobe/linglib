/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.Bimachine
public import Linglib.Core.Computability.Subsequential

/-!
# Generalized bimachines

A generalized bimachine is a bimachine whose letters emit words, together with two final
functions that emit a block at either end of the output. For left states `L` and right states `R`,
with the automata acting on words as `l · u` and `v · r`, the output `ω : L → α → R → List β`
extends to words by `ω (l, u ++ v, r) = ω (l, u, v · r) ++ ω (l · u, v, r)`, and the machine
computes `w ↦ λ (w · r₀) ++ ω (l₀, w, r₀) ++ ρ (l₀ · w)`.

A generalized bimachine with one right state is a subsequential transducer preceded by a fixed
block, and reading one backwards exchanges its two automata. Composition is in `ElgotMezei.lean`.

## Main definitions

* `GeneralizedBimachine L R α β`: a `Bimachine L R α (List β)` with two final functions
* `GeneralizedBimachine.emitted`, `GeneralizedBimachine.run`: the output between two states, and
  the function computed
* `GeneralizedBimachine.reverse`: the mirror image
* `Bimachine.toGeneralizedBimachine`: a bimachine as a generalized one emitting singletons
* `GeneralizedBimachine.toSubsequentialTransducer`,
  `SubsequentialTransducer.toGeneralizedBimachine`: the passage between generalized bimachines
  with one right state and subsequential transducers
* `IsGeneralizedBimachineComputable`: the functions computed by finite machines

## Main results

* `GeneralizedBimachine.emitted_append`: the output over a concatenation
* `GeneralizedBimachine.run_reverse`: the mirror image computes the reverse conjugate
* `isLeftSubsequential_iff_exists_generalizedBimachine`,
  `isRightSubsequential_iff_exists_generalizedBimachine`: the subsequential functions of either
  scan are those of finite generalized bimachines with one state on the other side
* `isGeneralizedBimachineComputable_revConj_iff`: the class is closed under reverse conjugation

## Implementation notes

The definition is that of Reutenauer and Schützenberger, who call these machines bimachines; their
final functions give the empty word an arbitrary image and make the subsequential transducers the
case of one right state. Eilenberg's generalized bimachines are those with empty final functions.
They are the transducers of Schützenberger's semi-monomial representations, as Sakarovitch
observes.

[UPSTREAM] candidate: `Mathlib.Computability.Bimachine`.

## TODO

* The functions computed by finite generalized bimachines are the total rational functions, which
  needs Schützenberger's semi-monomial construction and rational relations as objects.

## References

* [schutzenberger-1961]
* [eilenberg-1974]
* [schutzenberger-1976]
* [reutenauer-schutzenberger-1991]
* [sakarovitch-2009]
-/

@[expose] public section

variable {L R α β : Type*}

/-- A generalized bimachine is a bimachine emitting a word at each letter, with two final
functions for the ends of the output. -/
@[ext]
structure GeneralizedBimachine (L R α β : Type*) extends Bimachine L R α (List β) where
  /-- The final left function emits the first block, from the right state over the whole word. -/
  finalLeft : R → List β := fun _ ↦ []
  /-- The final right function emits the last block, from the left state over the whole word. -/
  finalRight : L → List β := fun _ ↦ []

instance [Inhabited L] [Inhabited R] : Inhabited (GeneralizedBimachine L R α β) :=
  ⟨{ toBimachine := default }⟩

namespace GeneralizedBimachine

variable (B : GeneralizedBimachine L R α β)

/-- `B.emitted l xs r` is the output over `xs` between the left state `l` and the right state `r`,
the extension of the output function to words ([eilenberg-1974] (7.4) to (7.7),
[reutenauer-schutzenberger-1991] (5)). -/
def emitted (l : L) (xs : List α) (r : R) : List β := (B.runFrom l xs r).flatten

/-- `B.run` is the function `B` computes: the final left block, the letters, the final right block
([reutenauer-schutzenberger-1991] (6)). -/
def run (xs : List α) : List β :=
  B.finalLeft (B.rState xs) ++ B.emitted B.lInit xs B.rInit ++ B.finalRight (B.lState xs)

section
variable (l : L) (r : R) (x : α) (xs ys : List α)

@[simp] theorem emitted_nil : B.emitted l [] r = [] := rfl
@[simp] theorem emitted_cons :
    B.emitted l (x :: xs) r = B.output l x (B.rStateFrom r xs) ++ B.emitted (B.lStep l x) xs r :=
  rfl

theorem emitted_append : B.emitted l (xs ++ ys) r =
    B.emitted l xs (B.rStateFrom r ys) ++ B.emitted (B.lStateFrom l xs) ys r := by
  simp [emitted, Bimachine.runFrom_append]

end

/-! ### Reindexing along state equivalences -/

variable {L' R' : Type*}

/-- Lifts equivalences on the two state spaces to an equivalence on generalized bimachines. -/
@[simps apply_toBimachine apply_finalLeft apply_finalRight]
def reindex (eL : L ≃ L') (eR : R ≃ R') :
    GeneralizedBimachine L R α β ≃ GeneralizedBimachine L' R' α β where
  toFun B :=
    { Bimachine.reindex eL eR B.toBimachine with
      finalLeft := B.finalLeft ∘ eR.symm
      finalRight := B.finalRight ∘ eL.symm }
  invFun B :=
    { Bimachine.reindex eL.symm eR.symm B.toBimachine with
      finalLeft := B.finalLeft ∘ eR
      finalRight := B.finalRight ∘ eL }
  left_inv B := by ext <;> simp
  right_inv B := by ext <;> simp

@[simp] theorem emitted_reindex (eL : L ≃ L') (eR : R ≃ R') (l' : L') (xs : List α) (r' : R') :
    (reindex eL eR B).emitted l' xs r' = B.emitted (eL.symm l') xs (eR.symm r') := by
  simp [emitted]

@[simp] theorem run_reindex (eL : L ≃ L') (eR : R ≃ R') : (reindex eL eR B).run = B.run := by
  funext xs; simp [run, Bimachine.lState, Bimachine.rState]

/-! ### Reversal -/

/-- In the mirror image of `B` the two automata trade sides, as do the two final functions, and
each block is emitted reversed. -/
@[simps toBimachine finalLeft finalRight]
def reverse : GeneralizedBimachine R L α β where
  toBimachine := B.toBimachine.reverse.map List.reverse
  finalLeft l := (B.finalRight l).reverse
  finalRight r := (B.finalLeft r).reverse

@[simp] theorem reverse_reverse : B.reverse.reverse = B := by
  ext <;> simp [reverse]

@[simp] theorem emitted_reverse (r : R) (xs : List α) (l : L) :
    B.reverse.emitted r xs l = (B.emitted l xs.reverse r).reverse := by
  simp [emitted, List.reverse_flatten]

/-- The mirror machine computes the reverse conjugate. -/
@[simp] theorem run_reverse : B.reverse.run = List.revConj B.run :=
  funext fun xs ↦ by
    simp [run, Bimachine.rState, Bimachine.lState, List.revConj, List.append_assoc]

/-! ### One right state -/

/-- The left automaton of a generalized bimachine with the output read at the initial right state,
a subsequential transducer. When there is one right state the machine computes its function after
the block `B.finalLeft B.rInit`. -/
@[simps toMealy finalOutput]
def toSubsequentialTransducer : SubsequentialTransducer L α β where
  toMealy := B.toMealy
  finalOutput := B.finalRight

theorem emitted_toSubsequentialTransducer [Subsingleton R] (l : L) (xs : List α) (r : R) :
    B.toSubsequentialTransducer.emitted l xs = B.emitted l xs r :=
  congrArg List.flatten (B.runFrom_toMealy l xs r)

theorem run_eq_append_run_toSubsequentialTransducer [Subsingleton R] (xs : List α) :
    B.run xs = B.finalLeft B.rInit ++ B.toSubsequentialTransducer.run xs := by
  simp [run, Bimachine.lState, SubsequentialTransducer.run, SubsequentialTransducer.runFrom,
    B.emitted_toSubsequentialTransducer _ _ B.rInit, Subsingleton.elim (B.rState xs) B.rInit]

end GeneralizedBimachine

/-- A subsequential transducer as a generalized bimachine with one right state. -/
@[simps toBimachine finalLeft finalRight]
def SubsequentialTransducer.toGeneralizedBimachine {σ : Type*}
    (T : SubsequentialTransducer σ α β) : GeneralizedBimachine σ Unit α β where
  toBimachine := T.toMealy.toBimachine
  finalRight := T.finalOutput

namespace SubsequentialTransducer

variable {σ : Type*} (T : SubsequentialTransducer σ α β)

@[simp] theorem toSubsequentialTransducer_toGeneralizedBimachine :
    T.toGeneralizedBimachine.toSubsequentialTransducer = T := rfl

@[simp] theorem emitted_toGeneralizedBimachine (s : σ) (xs : List α) (r : Unit) :
    T.toGeneralizedBimachine.emitted s xs r = T.emitted s xs := by
  simp [GeneralizedBimachine.emitted, emitted]

@[simp] theorem run_toGeneralizedBimachine : T.toGeneralizedBimachine.run = T.run :=
  funext fun xs ↦ by simp [GeneralizedBimachine.run, Bimachine.lState, run, runFrom]

end SubsequentialTransducer

/-- A bimachine as a generalized bimachine emitting one symbol at each letter and nothing at the
ends. -/
@[simps toBimachine finalLeft finalRight]
def Bimachine.toGeneralizedBimachine (B : Bimachine L R α β) : GeneralizedBimachine L R α β where
  toBimachine := B.map fun b ↦ [b]

@[simp] theorem Bimachine.run_toGeneralizedBimachine (B : Bimachine L R α β) :
    B.toGeneralizedBimachine.run = B.run :=
  funext fun xs ↦ by
    simp [GeneralizedBimachine.run, GeneralizedBimachine.emitted, Bimachine.run,
      ← List.flatMap_def, List.flatMap_singleton']

/-! ### The class of computed functions -/

variable {f : List α → List β}

/-- Computability by a finite generalized bimachine: classically, the total rational
functions. -/
def IsGeneralizedBimachineComputable (f : List α → List β) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (R : Type) (_ : Fintype R) (B : GeneralizedBimachine L R α β),
    B.run = f

theorem GeneralizedBimachine.isGeneralizedBimachineComputable {L R : Type*} [Fintype L]
    [Fintype R] (B : GeneralizedBimachine L R α β) : IsGeneralizedBimachineComputable B.run :=
  ⟨Shrink L, inferInstance, Shrink R, inferInstance,
    GeneralizedBimachine.reindex (equivShrink.{0} L) (equivShrink.{0} R) B, B.run_reindex _ _⟩

/-- The reverse conjugate of a function computed by a generalized bimachine is one too. -/
protected theorem IsGeneralizedBimachineComputable.revConj
    (h : IsGeneralizedBimachineComputable f) :
    IsGeneralizedBimachineComputable (List.revConj f) :=
  have ⟨L, _, R, _, B, hB⟩ := h
  ⟨R, ‹_›, L, ‹_›, B.reverse, hB ▸ B.run_reverse⟩

@[simp] theorem isGeneralizedBimachineComputable_revConj_iff :
    IsGeneralizedBimachineComputable (List.revConj f) ↔ IsGeneralizedBimachineComputable f :=
  ⟨fun h ↦ List.revConj_revConj f ▸ h.revConj, .revConj⟩

theorem IsBimachineComputable.isGeneralizedBimachineComputable (h : IsBimachineComputable f) :
    IsGeneralizedBimachineComputable f :=
  have ⟨L, _, R, _, B, hB⟩ := h
  ⟨L, ‹_›, R, ‹_›, B.toGeneralizedBimachine, B.run_toGeneralizedBimachine.trans hB⟩

/-- A finite generalized bimachine with one right state computes a left-subsequential function. -/
theorem GeneralizedBimachine.isLeftSubsequential_run [Fintype L] [Subsingleton R]
    (B : GeneralizedBimachine L R α β) : IsLeftSubsequential B.run :=
  funext B.run_eq_append_run_toSubsequentialTransducer ▸
    B.toSubsequentialTransducer.isLeftSubsequential.const_append _

/-- A finite generalized bimachine with one left state computes a right-subsequential function. -/
theorem GeneralizedBimachine.isRightSubsequential_run [Fintype R] [Subsingleton L]
    (B : GeneralizedBimachine L R α β) : IsRightSubsequential B.run :=
  show IsLeftSubsequential (List.revConj B.run) from
    B.run_reverse ▸ B.reverse.isLeftSubsequential_run

/-- The left-subsequential functions are those of finite generalized bimachines with one right
state ([reutenauer-schutzenberger-1991] §4). -/
theorem isLeftSubsequential_iff_exists_generalizedBimachine :
    IsLeftSubsequential f ↔
      ∃ (L : Type) (_ : Fintype L) (B : GeneralizedBimachine L Unit α β), B.run = f :=
  ⟨fun ⟨σ, _, T, hT⟩ ↦ ⟨σ, ‹_›, T.toGeneralizedBimachine, T.run_toGeneralizedBimachine.trans hT⟩,
    fun ⟨_, _, B, hB⟩ ↦ hB ▸ B.isLeftSubsequential_run⟩

/-- The right-subsequential functions are those of finite generalized bimachines with one left
state. -/
theorem isRightSubsequential_iff_exists_generalizedBimachine :
    IsRightSubsequential f ↔
      ∃ (R : Type) (_ : Fintype R) (B : GeneralizedBimachine Unit R α β), B.run = f :=
  isLeftSubsequential_iff_exists_generalizedBimachine.trans
    ⟨fun ⟨L, _, B, hB⟩ ↦ ⟨L, ‹_›, B.reverse, by rw [B.run_reverse, hB, List.revConj_revConj]⟩,
      fun ⟨R, _, B, hB⟩ ↦ ⟨R, ‹_›, B.reverse, hB ▸ B.run_reverse⟩⟩

/-- A left-subsequential function is computed by a generalized bimachine with one right state. -/
theorem IsLeftSubsequential.isGeneralizedBimachineComputable (hf : IsLeftSubsequential f) :
    IsGeneralizedBimachineComputable f :=
  have ⟨_, _, T, hT⟩ := hf
  hT ▸ T.run_toGeneralizedBimachine ▸ T.toGeneralizedBimachine.isGeneralizedBimachineComputable

/-- A right-subsequential function is computed by a generalized bimachine. -/
theorem IsRightSubsequential.isGeneralizedBimachineComputable (hf : IsRightSubsequential f) :
    IsGeneralizedBimachineComputable f :=
  isGeneralizedBimachineComputable_revConj_iff.mp
    (IsLeftSubsequential.isGeneralizedBimachineComputable hf)
