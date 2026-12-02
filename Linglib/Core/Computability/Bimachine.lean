/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.Mealy
public import Linglib.Core.Computability.Edge

/-!
# Bimachines

A bimachine reads its input in both directions. A left automaton scans the word from left to
right and a right automaton scans it from right to left, and each letter emits one symbol, which
depends on the left state before it and the right state after it. The function computed
preserves length: on the word `a₁ ⋯ aₙ`, output `i` is `ω (l₀ · a₁ ⋯ aᵢ₋₁, aᵢ, aᵢ₊₁ ⋯ aₙ · r₀)`,
for `ω` the output function and `l · u`, `v · r` the actions of words on the two kinds of state.

A bimachine with one right state is a Mealy machine, and reading a bimachine backwards exchanges
its two automata. Machines whose letters emit words are in `GeneralizedBimachine.lean`, and
composition is in `ElgotMezei.lean`.

## Main definitions

* `Bimachine L R α β`: a bimachine with left states `L`, right states `R`, input alphabet `α`
  and output alphabet `β`
* `Bimachine.runFrom`, `Bimachine.run`: the output between two states, and the function computed
* `Bimachine.map`: a bimachine with a function applied to each output symbol
* `Bimachine.reverse`, `Bimachine.reverseEquiv`: the mirror image of a bimachine
* `Mealy.toBimachine`, `Bimachine.toMealy`: the passage between Mealy machines and bimachines
  with one right state
* `IsBimachineComputable`: the functions computed by finite bimachines

## Main results

* `Bimachine.runFrom_append`: the output over a concatenation
* `Bimachine.getElem?_run`: the output by position
* `Bimachine.run_reverse`: the mirror image computes the reverse conjugate
* `isMealyComputable_iff_exists_bimachine`: the Mealy-computable functions are those of finite
  bimachines with one right state
* `isBimachineComputable_revConj_iff`: the class is closed under reverse conjugation

## Implementation notes

These are the bimachines of Eilenberg, whose output function is letter-valued; his are partial,
and every map here is total, so only his complete bimachines are modelled. Reutenauer and
Schützenberger give the name to the machines with word-valued output and two final functions,
Eilenberg's generalized bimachines, which are `GeneralizedBimachine` here. That structure extends
this one at the output alphabet `List β`, as `SubsequentialTransducer` extends `Mealy`.

The class existential pins state types at `Type`, as `Language.IsRegular` does;
`Bimachine.isBimachineComputable` reaches the class from state types in any universes through
`Shrink`.

[UPSTREAM] candidate: `Mathlib.Computability.Bimachine`.

## References

* [schutzenberger-1961]
* [eilenberg-1974]
* [reutenauer-schutzenberger-1991]
-/

@[expose] public section

variable {L R α β : Type*}

/-- A bimachine is a left automaton scanning left to right, a right automaton scanning right to
left, and an output function reading both states and the current symbol. -/
@[ext]
structure Bimachine (L R α β : Type*) where
  /-- The left automaton starts in this state. -/
  lInit : L
  /-- The left automaton steps on each symbol, scanning left to right. -/
  lStep : L → α → L
  /-- The right automaton starts in this state. -/
  rInit : R
  /-- The right automaton steps on each symbol, scanning right to left. -/
  rStep : R → α → R
  /-- A letter emits a symbol from the left state before it and the right state after it. -/
  output : L → α → R → β

instance [Inhabited L] [Inhabited R] [Inhabited β] : Inhabited (Bimachine L R α β) :=
  ⟨⟨default, fun _ _ ↦ default, default, fun _ _ ↦ default, fun _ _ _ ↦ default⟩⟩

namespace Bimachine

variable (B : Bimachine L R α β)

/-- `B.lStateFrom l xs` is the left state reached from `l` after scanning `xs`. -/
def lStateFrom (l : L) : List α → L := List.foldl B.lStep l

/-- `B.lState xs` is the left state after scanning `xs` left to right from the start. -/
def lState : List α → L := B.lStateFrom B.lInit

/-- `B.rStateFrom r xs` is the right state reached from `r` after scanning `xs` right to left. -/
def rStateFrom (r : R) (xs : List α) : R := xs.foldr (fun a r ↦ B.rStep r a) r

/-- `B.rState xs` is the right state after scanning `xs` right to left from the start. -/
def rState : List α → R := B.rStateFrom B.rInit

/-- `B.runFrom l xs r` is the output over `xs` between the left state `l` and the right
state `r`. -/
def runFrom : L → List α → R → List β
  | _, [], _ => []
  | l, x :: xs, r => B.output l x (B.rStateFrom r xs) :: runFrom (B.lStep l x) xs r

/-- `B.run` is the function `B` computes. -/
def run (xs : List α) : List β := B.runFrom B.lInit xs B.rInit

section
variable (l : L) (r : R) (x : α) (xs ys : List α)

@[simp] theorem lStateFrom_nil : B.lStateFrom l [] = l := rfl
@[simp] theorem lStateFrom_cons : B.lStateFrom l (x :: xs) = B.lStateFrom (B.lStep l x) xs := rfl
@[simp] theorem lState_nil : B.lState [] = B.lInit := rfl
@[simp] theorem rStateFrom_nil : B.rStateFrom r [] = r := rfl
@[simp] theorem rStateFrom_cons : B.rStateFrom r (x :: xs) = B.rStep (B.rStateFrom r xs) x := rfl
@[simp] theorem rState_nil : B.rState [] = B.rInit := rfl
@[simp] theorem rState_cons : B.rState (x :: xs) = B.rStep (B.rState xs) x := rfl

theorem lStateFrom_append : B.lStateFrom l (xs ++ ys) = B.lStateFrom (B.lStateFrom l xs) ys :=
  List.foldl_append

theorem rStateFrom_append : B.rStateFrom r (xs ++ ys) = B.rStateFrom (B.rStateFrom r ys) xs :=
  List.foldr_append

theorem lState_append : B.lState (xs ++ ys) = B.lStateFrom (B.lState xs) ys :=
  B.lStateFrom_append _ xs ys

@[simp] theorem runFrom_nil : B.runFrom l [] r = [] := rfl
@[simp] theorem runFrom_cons :
    B.runFrom l (x :: xs) r = B.output l x (B.rStateFrom r xs) :: B.runFrom (B.lStep l x) xs r :=
  rfl

@[simp] theorem run_nil : B.run [] = [] := rfl

theorem runFrom_append : B.runFrom l (xs ++ ys) r =
    B.runFrom l xs (B.rStateFrom r ys) ++ B.runFrom (B.lStateFrom l xs) ys r := by
  induction xs generalizing l <;> simp [rStateFrom_append, *]

@[simp] theorem length_runFrom : (B.runFrom l xs r).length = xs.length := by
  induction xs generalizing l <;> simp [*]

@[simp] theorem length_run : (B.run xs).length = xs.length := B.length_runFrom ..

theorem getElem?_runFrom (i : ℕ) : (B.runFrom l xs r)[i]? = xs[i]?.map fun a ↦
    B.output (B.lStateFrom l (xs.take i)) a (B.rStateFrom r (xs.drop (i + 1))) := by
  induction xs generalizing l i <;> cases i <;> simp [*]

/-- Output `i` reads the left state over the letters before position `i` and the right state over
those after it. -/
theorem getElem?_run (i : ℕ) : (B.run xs)[i]? = xs[i]?.map fun a ↦
    B.output (B.lState (xs.take i)) a (B.rState (xs.drop (i + 1))) :=
  B.getElem?_runFrom ..

end

/-! ### Maps of the output alphabet -/

section Map

variable {γ : Type*} (g : β → γ)

/-- `B.map g` applies `g` to each symbol `B` emits. -/
@[simps]
def map : Bimachine L R α γ where
  lInit := B.lInit
  lStep := B.lStep
  rInit := B.rInit
  rStep := B.rStep
  output l a r := g (B.output l a r)

@[simp] theorem lStateFrom_map (l : L) (xs : List α) :
    (B.map g).lStateFrom l xs = B.lStateFrom l xs := rfl

@[simp] theorem rStateFrom_map (r : R) (xs : List α) :
    (B.map g).rStateFrom r xs = B.rStateFrom r xs := rfl

@[simp] theorem runFrom_map (l : L) (xs : List α) (r : R) :
    (B.map g).runFrom l xs r = (B.runFrom l xs r).map g := by
  induction xs generalizing l <;> simp [*]

@[simp] theorem run_map (xs : List α) : (B.map g).run xs = (B.run xs).map g :=
  B.runFrom_map ..

end Map

/-! ### Reindexing along state equivalences -/

variable {L' R' : Type*}

/-- Lifts equivalences on the two state spaces to an equivalence on bimachines. -/
@[simps apply_lInit apply_lStep apply_rInit apply_rStep apply_output]
def reindex (eL : L ≃ L') (eR : R ≃ R') : Bimachine L R α β ≃ Bimachine L' R' α β where
  toFun B :=
    { lInit := eL B.lInit
      lStep := fun l a ↦ eL (B.lStep (eL.symm l) a)
      rInit := eR B.rInit
      rStep := fun r a ↦ eR (B.rStep (eR.symm r) a)
      output := fun l a r ↦ B.output (eL.symm l) a (eR.symm r) }
  invFun B :=
    { lInit := eL.symm B.lInit
      lStep := fun l a ↦ eL.symm (B.lStep (eL l) a)
      rInit := eR.symm B.rInit
      rStep := fun r a ↦ eR.symm (B.rStep (eR r) a)
      output := fun l a r ↦ B.output (eL l) a (eR r) }
  left_inv B := by simp
  right_inv B := by simp

@[simp] theorem reindex_refl : reindex (Equiv.refl L) (Equiv.refl R) B = B := rfl

@[simp] theorem symm_reindex (eL : L ≃ L') (eR : R ≃ R') :
    (reindex (α := α) (β := β) eL eR).symm = reindex eL.symm eR.symm :=
  rfl

@[simp] theorem lStateFrom_reindex (eL : L ≃ L') (eR : R ≃ R') (l' : L') (xs : List α) :
    (reindex eL eR B).lStateFrom l' xs = eL (B.lStateFrom (eL.symm l') xs) := by
  induction xs generalizing l' <;> simp [*]

@[simp] theorem lState_reindex (eL : L ≃ L') (eR : R ≃ R') (xs : List α) :
    (reindex eL eR B).lState xs = eL (B.lState xs) := by
  simp [lState]

@[simp] theorem rStateFrom_reindex (eL : L ≃ L') (eR : R ≃ R') (r' : R') (xs : List α) :
    (reindex eL eR B).rStateFrom r' xs = eR (B.rStateFrom (eR.symm r') xs) := by
  induction xs <;> simp [*]

@[simp] theorem rState_reindex (eL : L ≃ L') (eR : R ≃ R') (xs : List α) :
    (reindex eL eR B).rState xs = eR (B.rState xs) := by
  simp [rState]

@[simp] theorem runFrom_reindex (eL : L ≃ L') (eR : R ≃ R') (l' : L') (xs : List α) (r' : R') :
    (reindex eL eR B).runFrom l' xs r' = B.runFrom (eL.symm l') xs (eR.symm r') := by
  induction xs generalizing l' <;> simp [*]

@[simp] theorem run_reindex (eL : L ≃ L') (eR : R ≃ R') : (reindex eL eR B).run = B.run := by
  funext xs; simp [run]

/-! ### Reversal

Read backwards, a bimachine is again a bimachine: the two automata trade sides. The mirror
computes the reverse conjugate, so the bimachine-computable functions are closed under
`List.revConj`. -/

/-- In the mirror image of `B` the right automaton scans left to right and the left one right to
left. -/
@[simps]
def reverse : Bimachine R L α β where
  lInit := B.rInit
  lStep := B.rStep
  rInit := B.lInit
  rStep := B.lStep
  output r a l := B.output l a r

@[simp] theorem reverse_reverse : B.reverse.reverse = B := rfl

/-- Reversal is an equivalence between the bimachines on `L` and `R` and those on `R` and `L`. -/
@[simps]
def reverseEquiv : Bimachine L R α β ≃ Bimachine R L α β where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse

@[simp] theorem symm_reverseEquiv :
    (reverseEquiv (L := L) (R := R) (α := α) (β := β)).symm = reverseEquiv :=
  rfl

@[simp] theorem lStateFrom_reverse (r : R) (xs : List α) :
    B.reverse.lStateFrom r xs = B.rStateFrom r xs.reverse := by
  induction xs generalizing r <;> simp [rStateFrom_append, *]

@[simp] theorem rStateFrom_reverse (l : L) (xs : List α) :
    B.reverse.rStateFrom l xs = B.lStateFrom l xs.reverse := by
  induction xs <;> simp [lStateFrom_append, *]

@[simp] theorem runFrom_reverse (r : R) (xs : List α) (l : L) :
    B.reverse.runFrom r xs l = (B.runFrom l xs.reverse r).reverse := by
  induction xs generalizing r <;> simp [runFrom_append, *]

/-- The mirror bimachine computes the reverse conjugate. -/
@[simp] theorem run_reverse : B.reverse.run = List.revConj B.run :=
  funext fun xs ↦ by simp [run, List.revConj]

theorem map_reverse {γ : Type*} (g : β → γ) : (B.map g).reverse = B.reverse.map g := rfl

/-! ### One right state -/

/-- The left automaton of a bimachine with the output read at the initial right state, a Mealy
machine. It computes the same function when there is one right state. -/
@[simps]
def toMealy : Mealy L α β where
  start := B.lInit
  step := B.lStep
  output l a := B.output l a B.rInit

@[simp] theorem evalFrom_toMealy (l : L) (xs : List α) :
    B.toMealy.evalFrom l xs = B.lStateFrom l xs := rfl

theorem runFrom_toMealy [Subsingleton R] (l : L) (xs : List α) (r : R) :
    B.toMealy.runFrom l xs = B.runFrom l xs r := by
  induction xs generalizing l <;> simp [Subsingleton.elim (B.rStateFrom r _) B.rInit, *]

theorem run_toMealy [Subsingleton R] : B.toMealy.run = B.run :=
  funext fun xs ↦ B.runFrom_toMealy B.lInit xs B.rInit

end Bimachine

namespace Mealy

variable {σ : Type*} (T : Mealy σ α β)

/-- A Mealy machine as a bimachine with one right state. -/
@[simps]
def toBimachine : Bimachine σ Unit α β where
  lInit := T.start
  lStep := T.step
  rInit := ()
  rStep _ _ := ()
  output s a _ := T.output s a

@[simp] theorem toMealy_toBimachine : T.toBimachine.toMealy = T := rfl

@[simp] theorem lStateFrom_toBimachine (s : σ) (xs : List α) :
    T.toBimachine.lStateFrom s xs = T.evalFrom s xs := rfl

@[simp] theorem runFrom_toBimachine (s : σ) (xs : List α) (r : Unit) :
    T.toBimachine.runFrom s xs r = T.runFrom s xs :=
  (T.toBimachine.runFrom_toMealy s xs r).symm

@[simp] theorem run_toBimachine : T.toBimachine.run = T.run :=
  funext fun xs ↦ T.runFrom_toBimachine T.start xs ()

end Mealy

/-! ### The bimachine-computable class -/

variable {f : List α → List β}

/-- Computability by a finite bimachine. Such a function preserves length. -/
def IsBimachineComputable (f : List α → List β) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (R : Type) (_ : Fintype R) (B : Bimachine L R α β),
    B.run = f

theorem Bimachine.isBimachineComputable {L R : Type*} [Fintype L] [Fintype R]
    (B : Bimachine L R α β) : IsBimachineComputable B.run :=
  ⟨Shrink L, inferInstance, Shrink R, inferInstance,
    Bimachine.reindex (equivShrink.{0} L) (equivShrink.{0} R) B, B.run_reindex _ _⟩

theorem IsBimachineComputable.length_eq (h : IsBimachineComputable f) (x : List α) :
    (f x).length = x.length :=
  have ⟨_, _, _, _, B, hB⟩ := h
  hB ▸ B.length_run x

/-- The reverse conjugate of a bimachine-computable function is bimachine-computable. -/
protected theorem IsBimachineComputable.revConj (h : IsBimachineComputable f) :
    IsBimachineComputable (List.revConj f) :=
  have ⟨L, _, R, _, B, hB⟩ := h
  ⟨R, ‹_›, L, ‹_›, B.reverse, hB ▸ B.run_reverse⟩

@[simp] theorem isBimachineComputable_revConj_iff :
    IsBimachineComputable (List.revConj f) ↔ IsBimachineComputable f :=
  ⟨fun h ↦ List.revConj_revConj f ▸ h.revConj, .revConj⟩

/-- A finite bimachine with one right state computes a Mealy-computable function. -/
theorem Bimachine.isMealyComputable_run [Fintype L] [Subsingleton R] (B : Bimachine L R α β) :
    IsMealyComputable B.run :=
  B.run_toMealy ▸ B.toMealy.isMealyComputable

/-- The Mealy-computable functions are those of finite bimachines with one right state. -/
theorem isMealyComputable_iff_exists_bimachine :
    IsMealyComputable f ↔ ∃ (L : Type) (_ : Fintype L) (B : Bimachine L Unit α β), B.run = f :=
  ⟨fun ⟨σ, _, T, hT⟩ ↦ ⟨σ, ‹_›, T.toBimachine, T.run_toBimachine.trans hT⟩,
    fun ⟨_, _, B, hB⟩ ↦ hB ▸ B.isMealyComputable_run⟩

theorem IsMealyComputable.isBimachineComputable (h : IsMealyComputable f) :
    IsBimachineComputable f :=
  have ⟨_, _, T, hT⟩ := h
  hT ▸ T.run_toBimachine ▸ T.toBimachine.isBimachineComputable
