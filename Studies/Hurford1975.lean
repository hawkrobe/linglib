/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Nat.Hyperoperation
public import Mathlib.Data.Set.Basic

/-!
# Hurford (1975): The Linguistic Theory of Numerals

This file formalizes the deep structures of Hurford's numeral grammar and their interpretation.
A NUMBER is *one* or a PHRASE, optionally followed by another NUMBER, and denotes the sum of its
parts. A PHRASE is a NUMBER followed by an M and denotes their product. An M is a lexical base
such as *ten*, or a NUMBER followed by an M, and denotes the second raised to the power of the
first, so that *hundred* is `[two ten]`. A digit is a tally of marks.

The three rules of interpretation are one operation, CALCULATE, at three depths. At depth `d` it
starts from the second value `y` and applies itself at depth `d - 1` to the running value and `y`,
as many times as the first value `x` at depth 1 and `x - 1` times above; at depth 0 it adds a
mark. For positive values [it is the hyperoperation](##calculate_eq_hyperoperation) of level `d`
at every depth, and so addition at a NUMBER, multiplication at a PHRASE and exponentiation at
an M.

## Implementation notes

A base is a row of any number of marks above one. CALCULATE takes a sign as its first argument,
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
  /-- *one*, a single mark, is a NUMBER. -/
  | one : Number
  /-- *one* followed by a NUMBER is a NUMBER. -/
  | oneAnd (rest : Number) : Number
  /-- A PHRASE is a NUMBER. -/
  | phrase (p : Phrase) : Number
  /-- A PHRASE followed by a NUMBER is a NUMBER, as in *twenty-three*. -/
  | phraseAnd (p : Phrase) (rest : Number) : Number
  deriving DecidableEq, Repr

/-- A PHRASE is a NUMBER followed by an M, as in *two hundred*, rule (2b). -/
inductive Phrase where
  | mk (n : Number) (m : M) : Phrase
  deriving DecidableEq, Repr

/-- An M is a lexical base or a NUMBER followed by an M, as *hundred* is `[two ten]`, rule (2c). -/
inductive M where
  /-- A lexical base is a row of `b` marks, *ten* in English and 2, 5 or 20 in some other
  languages ([hurford-1975], p. 21). -/
  | base (b : ℕ) (hb : 1 < b := by decide) : M
  /-- A NUMBER followed by an M is an M. -/
  | mk (n : Number) (m : M) : M
  deriving DecidableEq, Repr
end

/-! ### The projection rules -/

mutual
/-- The value of a NUMBER is the sum of its immediate constituents, (23) of [hurford-1975],
pp. 29–30. -/
def Number.value : Number → ℕ
  | .one => 1
  | .oneAnd rest => 1 + rest.value
  | .phrase p => p.value
  | .phraseAnd p rest => p.value + rest.value

/-- The value of a PHRASE is the product of its immediate constituents. -/
def Phrase.value : Phrase → ℕ
  | .mk n m => n.value * m.value

/-- The value of an M is its second constituent raised to the power of its first. -/
def M.value : M → ℕ
  | .base b _ => b
  | .mk n m => m.value ^ n.value
end

/-- *ten* is the base of ten marks. -/
def M.ten : M := .base 10

@[simp] theorem M.value_ten : M.ten.value = 10 := rfl

/-! ### Values -/

theorem M.value_pos : ∀ m : M, 0 < m.value
  | .base _ hb => Nat.zero_lt_of_lt hb
  | .mk _ m => Nat.pow_pos m.value_pos

mutual
theorem Number.value_pos : ∀ n : Number, 0 < n.value
  | .one => Nat.one_pos
  | .oneAnd _ => Nat.add_pos_left Nat.one_pos _
  | .phrase p => p.value_pos
  | .phraseAnd p _ => Nat.add_pos_left p.value_pos _

theorem Phrase.value_pos : ∀ p : Phrase, 0 < p.value
  | .mk n m => Nat.mul_pos n.value_pos m.value_pos
end

theorem M.one_lt_value : ∀ m : M, 1 < m.value
  | .base _ hb => hb
  | .mk n m => m.one_lt_value.trans_le (Nat.le_self_pow n.value_pos.ne' _)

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

theorem hyperoperation_add_two_ne_zero (n : ℕ) {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    hyperoperation (n + 2) m (k + 1) ≠ 0 := by
  induction n generalizing k with
  | zero => rw [hyperoperation_two]; exact Nat.mul_ne_zero hm k.succ_ne_zero
  | succ n ih =>
    induction k with
    | zero => rwa [hyperoperation_ge_two_eq_self]
    | succ k ihk =>
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero ihk
      rw [hyperoperation_recursion, hj]
      exact ih j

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
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (hyperoperation_add_two_ne_zero d hy x)
      exact (calculate_add_two_add_two d x y).trans <|
        (congrArg (calculate (d + 1) · y) (ihx.trans hj)).trans <| (ih j).trans <|
          (congrArg (hyperoperation (d + 1) y) hj).symm.trans
            (hyperoperation_recursion (d + 1) y (x + 1)).symm

-- The hypothesis on the second value is needed from depth 4.
example : calculate 4 2 0 = 0 ∧ hyperoperation 4 0 2 = 1 :=
  ⟨by decide, (hyperoperation_ge_four_zero 0 2).trans (ite_eq_left ⟨1, rfl⟩)⟩

theorem Number.value_oneAnd_eq_calculate (rest : Number) :
    (oneAnd rest).value = calculate 1 1 rest.value := by
  rw [calculate_one, value, add_comm]

/-- The value of a NUMBER is CALCULATE at depth 1 of the values of its constituents, which is
their sum. -/
theorem Number.value_phraseAnd_eq_calculate (p : Phrase) (rest : Number) :
    (phraseAnd p rest).value = calculate 1 p.value rest.value := by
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
  | 0 => .one
  | n + 1 => .oneAnd (tally n)

@[simp] theorem Number.value_tally (n : ℕ) : (tally n).value = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tally, value, ih, add_comm]

theorem Number.range_value : Set.range value = {n | 0 < n} := by
  ext n
  refine ⟨fun ⟨e, he⟩ ↦ he ▸ e.value_pos, fun hn ↦ ⟨tally (n - 1), ?_⟩⟩
  simp only [value_tally]
  exact Nat.sub_add_cancel hn

/-- `tenPow k` is the M of value `10 ^ (k + 1)`, *ten* or `[k + 1 ten]`, *thousand* being
`[three ten]` ([hurford-1975], p. 23). -/
def M.tenPow : ℕ → M
  | 0 => .ten
  | k + 1 => .mk (.tally (k + 1)) .ten

@[simp] theorem M.value_tenPow (k : ℕ) : (tenPow k).value = 10 ^ (k + 1) := by
  cases k with
  | zero => rfl
  | succ k => simp [tenPow, value]

/-! ### The structures of the book -/

/-- The structure (20) of [hurford-1975], p. 29, underlying *twenty three*. -/
def twentyThree : Number := .phraseAnd ⟨.tally 1, .ten⟩ (.tally 2)

/-- The structure (8) of [hurford-1975], p. 23, underlying *one thousand, one hundred and twenty
one*. -/
def oneThousandOneHundredTwentyOne : Number :=
  .phraseAnd ⟨.one, .mk (.tally 2) .ten⟩ <|
    .phraseAnd ⟨.one, .mk (.tally 1) .ten⟩ <| .phraseAnd ⟨.tally 1, .ten⟩ .one

theorem value_twentyThree : twentyThree.value = 23 := by decide

theorem value_oneThousandOneHundredTwentyOne : oneThousandOneHundredTwentyOne.value = 1121 := by
  decide

-- (27), p. 33: three squared, computed at depth 3.
example : calculate 3 2 3 = 9 := by decide

end Hurford1975
