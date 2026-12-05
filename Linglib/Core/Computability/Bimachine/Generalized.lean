/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.Bimachine.Basic
public import Linglib.Core.Computability.Subsequential

/-!
# Generalized bimachines

A generalized bimachine is a bimachine whose letters emit words, together with two final functions
which emit a block at either end of the output. The final left function reads the right state over
the whole word, and the final right function reads the left state over the whole word.

A generalized bimachine with one right state is a subsequential transducer preceded by a fixed
block, and reading a generalized bimachine backwards exchanges its two automata. Composition is in
`ElgotMezei.lean`.

## Main definitions

* `GeneralizedBimachine L R α β`: a `Bimachine L R α (List β)` with two final functions
* `GeneralizedBimachine.run B`: the function computed by the generalized bimachine `B`
* `GeneralizedBimachine.reverse B`: the mirror image of `B`
* `IsGeneralizedBimachineComputable f`: `f` is computed by some finite generalized bimachine

## Main theorems

* `GeneralizedBimachine.emitted_append`: the word emitted over `xs ++ ys` is the word emitted over
  `xs` followed by the word emitted over `ys`
* `GeneralizedBimachine.run_reverse`: the mirror image computes the reverse conjugate
* `isLeftSubsequential_iff_exists_generalizedBimachine`: the left-subsequential functions are those
  of finite generalized bimachines with one right state

## Implementation notes

The definition is that of Reutenauer and Schützenberger, who call these machines bimachines. Their
final functions give the empty word an arbitrary image and make the subsequential transducers the
case of one right state. Eilenberg's generalized bimachines are those with empty final functions.
They are the transducers of Schützenberger's semi-monomial representations, as Sakarovitch observes.

[UPSTREAM] candidate: `Mathlib.Computability.Bimachine`.

## TODO

* The functions computed by finite generalized bimachines are the total rational functions. This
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

/-- A generalized bimachine is a bimachine which emits a word at each letter, together with two
final functions (`finalLeft`, `finalRight`) for the two ends of the output. -/
@[ext]
structure GeneralizedBimachine (L R α β : Type*) extends Bimachine L R α (List β) where
    /-- The final left function gives the first block of the output, from the right state over the
  whole word. -/
  finalLeft : R → List β := fun _ ↦ []
    /-- The final right function gives the last block of the output, from the left state over the
  whole word. -/
  finalRight : L → List β := fun _ ↦ []

instance [Inhabited L] [Inhabited R] : Inhabited (GeneralizedBimachine L R α β) :=
  ⟨{ toBimachine := default }⟩

namespace GeneralizedBimachine

variable (B : GeneralizedBimachine L R α β)

-- [eilenberg-1974] (7.4) to (7.7), [reutenauer-schutzenberger-1991] (5)
/-- `B.emitted l xs r` is the word emitted over `xs` between the left state `l` and the right state
`r`. -/
def emitted (l : L) (xs : List α) (r : R) : List β := (B.runFrom l xs r).flatten

-- [reutenauer-schutzenberger-1991] (6)
/-- `B.run xs` is the output of `B` on the input `xs`: the final left block, the word emitted over
`xs`, and the final right block. -/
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

/-- `B.reverse` is the mirror image of `B`: the two automata and the two final functions are
exchanged, and each block is reversed. -/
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

/-- The mirror image of a generalized bimachine computes the reverse conjugate of its function. -/
@[simp] theorem run_reverse : B.reverse.run = List.revConj B.run :=
  funext fun xs ↦ by
    simp [run, Bimachine.rState, Bimachine.lState, List.revConj, List.append_assoc]

/-! ### One right state -/

/-- `B.toSubsequentialTransducer` is the subsequential transducer on the left automaton of `B` whose
output is that of `B` at the initial right state and whose final output is the final right function.
When `B` has one right state, `B` computes the function of this transducer preceded by the block
`B.finalLeft B.rInit`. -/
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

/-- `T.toGeneralizedBimachine` is the subsequential transducer `T` as a generalized bimachine with
one right state. -/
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

/-- `B.toGeneralizedBimachine` is the bimachine `B` as a generalized bimachine which emits one
symbol at each letter and nothing at the ends. -/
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

/-- `f` is computed by some finite generalized bimachine. -/
def IsGeneralizedBimachineComputable (f : List α → List β) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (R : Type) (_ : Fintype R) (B : GeneralizedBimachine L R α β),
    B.run = f

theorem GeneralizedBimachine.isGeneralizedBimachineComputable {L R : Type*} [Fintype L]
    [Fintype R] (B : GeneralizedBimachine L R α β) : IsGeneralizedBimachineComputable B.run :=
  ⟨Shrink L, inferInstance, Shrink R, inferInstance,
    GeneralizedBimachine.reindex (equivShrink.{0} L) (equivShrink.{0} R) B, B.run_reindex _ _⟩

/-- The reverse conjugate of a function computed by a generalized bimachine is computed by a
generalized bimachine. -/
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

theorem GeneralizedBimachine.isLeftSubsequential_run [Fintype L] [Subsingleton R]
    (B : GeneralizedBimachine L R α β) : IsLeftSubsequential B.run :=
  funext B.run_eq_append_run_toSubsequentialTransducer ▸
    B.toSubsequentialTransducer.isLeftSubsequential.const_append _

theorem GeneralizedBimachine.isRightSubsequential_run [Fintype R] [Subsingleton L]
    (B : GeneralizedBimachine L R α β) : IsRightSubsequential B.run :=
  show IsLeftSubsequential (List.revConj B.run) from
    B.run_reverse ▸ B.reverse.isLeftSubsequential_run

-- [reutenauer-schutzenberger-1991] §4
/-- The left-subsequential functions are those of finite generalized bimachines with one right
state. -/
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

theorem IsLeftSubsequential.isGeneralizedBimachineComputable (hf : IsLeftSubsequential f) :
    IsGeneralizedBimachineComputable f :=
  have ⟨_, _, T, hT⟩ := hf
  hT ▸ T.run_toGeneralizedBimachine ▸ T.toGeneralizedBimachine.isGeneralizedBimachineComputable

theorem IsRightSubsequential.isGeneralizedBimachineComputable (hf : IsRightSubsequential f) :
    IsGeneralizedBimachineComputable f :=
  isGeneralizedBimachineComputable_revConj_iff.mp
    (IsLeftSubsequential.isGeneralizedBimachineComputable hf)
