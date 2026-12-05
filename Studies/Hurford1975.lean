/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.Nat.Hyperoperation
public import Mathlib.Data.Set.Basic

/-!
# Hurford (1975): The Linguistic Theory of Numerals

This file formalizes the deep structures of Hurford's numeral grammar and their interpretation.
A NUMBER is *one* or a PHRASE, optionally followed by another NUMBER, and denotes the sum of its
parts. A PHRASE is a NUMBER followed by an M and denotes their product. An M is *ten*, or a
NUMBER followed by an M, which denotes the second raised to the power of the first, so that
*hundred* is `[two ten]` and [the Ms denote the powers of ten](##M.range_value). A digit is a
tally of marks.

The three rules of interpretation are one operation, CALCULATE, at three depths. At depth `d` it
starts from the second value `y` and applies itself at depth `d - 1` to the running value and `y`,
as many times as the first value `x` at depth 1 and `x - 1` times above; at depth 0 it adds a
mark. For positive values [it is the hyperoperation](##calculate_eq_hyperoperation) of level `d`
at every depth, and so addition at a NUMBER, multiplication at a PHRASE and exponentiation at
an M.

## Implementation notes

The first constituent of a NUMBER, a mark or a PHRASE, is a `Summand`, a category the grammar
does not name. The only lexical M is *ten*, as in the grammar of English. CALCULATE takes a sign as its first argument,
which is `+` throughout the interpretation of these structures and is left out here. Above depth
1 the procedure counts its first value down to one, and at zero, which no constituent has for a
value, `calculate` returns the second value.

## References

* [hurford-1975]
-/

@[expose] public section

namespace Hurford1975

/-! ### The phrase-structure categories -/

mutual
/-- A NUMBER is *one* or a PHRASE, optionally followed by another NUMBER, rule (2a) of
[hurford-1975], p. 19. -/
inductive Number where
  /-- *one* or a PHRASE alone is a NUMBER. -/
  | single (s : Summand) : Number
  /-- *one* or a PHRASE followed by a NUMBER is a NUMBER, as in *twenty-three*. -/
  | cons (s : Summand) (rest : Number) : Number
  deriving DecidableEq, Repr

/-- The first constituent of a NUMBER is *one* or a PHRASE. -/
inductive Summand where
  /-- *one*, a single mark. -/
  | one : Summand
  /-- A PHRASE. -/
  | phrase (p : Phrase) : Summand
  deriving DecidableEq, Repr

/-- A PHRASE is a NUMBER followed by an M, as in *two hundred*, rule (2b). -/
inductive Phrase where
  | mk (n : Number) (m : M) : Phrase
  deriving DecidableEq, Repr

/-- An M is *ten* or a NUMBER followed by an M, as *hundred* is `[two ten]`, rule (2c). -/
inductive M where
  /-- *ten*, a row of ten marks. -/
  | ten : M
  /-- A NUMBER followed by an M is an M. -/
  | mk (n : Number) (m : M) : M
  deriving DecidableEq, Repr
end

/-! ### The projection rules -/

mutual
/-- The value of a NUMBER is the sum of its immediate constituents, (23) of [hurford-1975],
pp. 29–30. -/
def Number.value : Number → ℕ
  | .single s => s.value
  | .cons s rest => s.value + rest.value

/-- The value of *one* is 1 and that of a PHRASE its own. -/
def Summand.value : Summand → ℕ
  | .one => 1
  | .phrase p => p.value

/-- The value of a PHRASE is the product of its immediate constituents. -/
def Phrase.value : Phrase → ℕ
  | .mk n m => n.value * m.value

/-- The value of an M is its second constituent raised to the power of its first. -/
def M.value : M → ℕ
  | .ten => 10
  | .mk n m => m.value ^ n.value
end

/-! ### Values -/

theorem M.value_pos : ∀ m : M, 0 < m.value
  | .ten => by decide
  | .mk _ m => Nat.pow_pos m.value_pos

mutual
theorem Number.value_pos : ∀ n : Number, 0 < n.value
  | .single s => s.value_pos
  | .cons s _ => Nat.add_pos_left s.value_pos _

theorem Summand.value_pos : ∀ s : Summand, 0 < s.value
  | .one => Nat.one_pos
  | .phrase p => p.value_pos

theorem Phrase.value_pos : ∀ p : Phrase, 0 < p.value
  | .mk n m => Nat.mul_pos n.value_pos m.value_pos
end

/-! ### One operation at three depths

The convention (28) of [hurford-1975], p. 34, gives a NUMBER depth 1, a PHRASE depth 2 and an M
depth 3, and the single projection rule (29) values a node of depth `d` whose immediate
constituents have the values `x` and `y` as CALCULATE of `d`, `x` and `y`. -/

/-- `calculate d x y` is CALCULATE, (26) of [hurford-1975], p. 32, at depth `d` on the values `x`
and `y`. At depth 0 it adds a mark to `x`. Above, it starts from `y` and replaces the running
value `z` by `calculate (d - 1) z y`, `x` times at depth 1 and `x - 1` times at greater depth. -/
def calculate : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x + 1
  | 1, x, y => (fun z ↦ calculate 0 z y)^[x] y
  | d + 2, x, y => (fun z ↦ calculate (d + 1) z y)^[x - 1] y

@[simp] theorem calculate_zero (x y : ℕ) : calculate 0 x y = x + 1 := rfl

@[simp] theorem calculate_one (x y : ℕ) : calculate 1 x y = y + x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have h : calculate 1 (x + 1) y = calculate 1 x y + 1 := Function.iterate_succ_apply' ..
    omega

@[simp] theorem calculate_add_two_one (d y : ℕ) : calculate (d + 2) 1 y = y := rfl

theorem calculate_add_two_add_two (d x y : ℕ) :
    calculate (d + 2) (x + 2) y = calculate (d + 1) (calculate (d + 2) (x + 1) y) y :=
  Function.iterate_succ_apply' ..

/-- On positive values CALCULATE at a positive depth `d` is the hyperoperation of level `d`,
with the first value as the count. -/
theorem calculate_eq_hyperoperation {d x y : ℕ} (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    calculate d x y = hyperoperation d y x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hx
  clear hd hx
  induction d generalizing x with
  | zero => rw [calculate_one, hyperoperation_one]
  | succ d ih =>
    induction x with
    | zero => exact (hyperoperation_ge_two_eq_self d y).symm
    | succ x ihx =>
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (hyperoperation_ge_two_ne_zero d hy x)
      exact (calculate_add_two_add_two d x y).trans <|
        (congrArg (calculate (d + 1) · y) (ihx.trans hj)).trans <| (ih j).trans <|
          (congrArg (hyperoperation (d + 1) y) hj).symm.trans
            (hyperoperation_recursion (d + 1) y (x + 1)).symm

-- The hypothesis on the second value is needed from depth 4.
example : calculate 4 2 0 = 0 ∧ hyperoperation 4 0 2 = 1 :=
  ⟨by decide, (hyperoperation_ge_four_zero 0 2).trans (ite_eq_left ⟨1, rfl⟩)⟩

/-- The value of a NUMBER is CALCULATE at depth 1 of the values of its constituents, which is
their sum. -/
theorem Number.value_cons_eq_calculate (s : Summand) (rest : Number) :
    (cons s rest).value = calculate 1 s.value rest.value := by
  rw [calculate_one, value, add_comm]

/-- The value of a PHRASE is CALCULATE at depth 2 of the values of its constituents, which is
their product. -/
theorem Phrase.value_mk_eq_calculate (n : Number) (m : M) :
    (mk n m).value = calculate 2 n.value m.value := by
  rw [calculate_eq_hyperoperation (by decide) n.value_pos.ne' m.value_pos.ne',
    hyperoperation_two, value, mul_comm]

/-- The value of an M is CALCULATE at depth 3 of the values of its constituents, the second
raised to the power of the first. -/
theorem M.value_mk_eq_calculate (n : Number) (m : M) :
    (mk n m).value = calculate 3 n.value m.value := by
  rw [calculate_eq_hyperoperation (by decide) n.value_pos.ne' m.value_pos.ne',
    hyperoperation_three, value]

/-! ### Digits and powers of ten -/

/-- `tally n` is the NUMBER `[one [one ... one]]` of `n + 1` marks, the structure of the digits
*one* to *nine* ([hurford-1975], p. 23). -/
def Number.tally : ℕ → Number
  | 0 => .single .one
  | n + 1 => .cons .one (tally n)

@[simp] theorem Number.value_tally (n : ℕ) : (tally n).value = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tally, value, Summand.value, ih, add_comm]

theorem Number.range_value : Set.range value = {n | 0 < n} := by
  ext n
  refine ⟨fun ⟨e, he⟩ ↦ he ▸ e.value_pos, fun hn ↦ ⟨tally (n - 1), ?_⟩⟩
  simp only [value_tally]
  exact Nat.sub_add_cancel hn

/-- `tenPow k` is the M of value `10 ^ (k + 1)`, *ten* or `[k + 1 ten]`. -/
def M.tenPow : ℕ → M
  | 0 => .ten
  | k + 1 => .mk (.tally (k + 1)) .ten

@[simp] theorem M.value_tenPow (k : ℕ) : (tenPow k).value = 10 ^ (k + 1) := by
  cases k with
  | zero => rfl
  | succ k => simp [tenPow, value]

theorem M.exists_value_eq : ∀ m : M, ∃ k, m.value = 10 ^ (k + 1)
  | .ten => ⟨0, rfl⟩
  | .mk n m => by
    obtain ⟨k, hk⟩ := m.exists_value_eq
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero n.value_pos.ne'
    exact ⟨k + (k + 1) * j, by rw [value, hk, hj, ← pow_mul, Nat.mul_succ]; congr 1; ac_rfl⟩

/-- The values of the Ms are the positive powers of ten, so that 100, 1,000 and 1,000,000 need
no place in the terminal vocabulary ([hurford-1975], p. 22). -/
theorem M.range_value : Set.range value = {n | ∃ k, n = 10 ^ (k + 1)} := by
  ext n
  exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.exists_value_eq, fun ⟨k, hk⟩ ↦ ⟨tenPow k, hk ▸ value_tenPow k⟩⟩

/-! ### The structures of the book -/

/-- The structure (20) of [hurford-1975], p. 29, underlying *twenty three*. -/
def twentyThree : Number := .cons (.phrase ⟨.tally 1, .ten⟩) (.tally 2)

/-- The structure (22) of [hurford-1975], p. 29, underlying *thousand*, `[three ten]`. -/
def thousand : M := .tenPow 2

/-- The structure (8) of [hurford-1975], p. 23, underlying *one thousand, one hundred and twenty
one*. -/
def oneThousandOneHundredTwentyOne : Number :=
  .cons (.phrase ⟨.tally 0, thousand⟩) <| .cons (.phrase ⟨.tally 0, .tenPow 1⟩) <|
    .cons (.phrase ⟨.tally 1, .ten⟩) (.tally 0)

theorem value_twentyThree : twentyThree.value = 23 := by decide

theorem value_thousand : thousand.value = 1000 := by decide

theorem value_oneThousandOneHundredTwentyOne : oneThousandOneHundredTwentyOne.value = 1121 := by
  decide

-- (27), p. 33: three squared, computed at depth 3.
example : calculate 3 2 3 = 9 := by decide

end Hurford1975
