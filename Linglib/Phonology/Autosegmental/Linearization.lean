/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.GroupTheory.FreeGroup.FreeMonoid
public import Linglib.Phonology.Autosegmental.Basic

/-!
# Linear encodings of autosegmental representations

A linear encoding writes each autosegmental representation as a single string. Kornai calls it
invertible when distinct representations receive distinct strings, and compositional when the
string of a concatenation is the concatenation of the strings, `E (X * Y) = E X * E Y`. On a
single tier the word itself is such an encoding. Wiebe showed that no linear encoding is both
once one tier carries two labels and another tier carries a third. A label alone on one tier and
a label alone on another tier commute under concatenation, since they share no tier, so a
compositional encoding sends them to commuting strings. In a free monoid, two strings that
commute with one nonempty string commute with each other, so the encoding sends the two orders of
two labels on one tier to the same string.

Kornai's scanning code gives up a little of each property instead. It reads two tiers as the
tapes of a coder that starts at their first positions. At each pair of positions it records `1`
if they are associated and `0` if not. It then advances the other tape if one tape is at its end,
and otherwise the lower tape if a line leaves the upper position further on, the upper tape if a
line leaves the lower position further on, and both tapes otherwise, recording `b` or `t` when
it advances one tape alone. Between tiers whose lines
do not cross, the code determines the lengths of the two words and the lines between them. The
code of a product is the concatenation of the codes when the last positions of the left factor
are associated; without that association the scan of the product can fall out of step at the
boundary, and the code is not compositional even between tiers whose lines do not cross.

## Main definitions

* `ScanSymbol`: the letters `0`, `1`, `t` and `b` of the scanning code.
* `scanFrom m n L x y`: the scanning code of a relation `L` between the positions below `m` and
  the positions below `n`, read from positions `x` and `y`.
* `AR.scanningCode X i j`: the scanning code of the lines of `X` from tier `i` to tier `j`.

## Main results

* `AR.wordHom_injective`: on a single tier, the word is an injective monoid homomorphism.
* `AR.not_injective_mulHom_freeMonoid`: no multiplicative map from representations to strings
  is injective.
* `AR.scanningCode_eq_iff`: between tiers whose lines do not cross, two representations have the
  same scanning code exactly when they have words of the same lengths and the same lines.
* `AR.scanningCode_mul`: the scanning code of a product whose left factor ends in an association
  is the concatenation of the codes of the factors.
* `AR.not_forall_scanningCode_mul`: without that condition the scanning code is not compositional.

## Implementation notes

An encoding is a multiplicative map `AR τ →ₙ* FreeMonoid α`, with no condition on the empty
representation, as Wiebe defines compositionality.

The coder is defined on a relation between two initial segments of `ℕ`, so that the code of a
factor of a product is the code of the product's relation inside the factor's positions. Kornai's
coder starts at the first positions of both tapes, so the code says nothing about a
representation with an empty tier. Lines can continue from both scanned positions only when two
lines cross, a case Kornai's coder leaves open; the definition then advances the lower tape.

## References

* [kornai-1995]
* [wiebe-1992]
-/

@[expose] public section

namespace Autosegmental

/-- The letters of the scanning code: `zero` and `one` record whether the scanned positions are
associated, `top` and `bottom` that the coder advanced the upper or the lower tape alone. -/
inductive ScanSymbol
  | zero
  | one
  | top
  | bottom
  deriving DecidableEq

/-- The scanning code of the relation `L` between the positions below `m` and the positions below
`n`, read from positions `x` and `y`: whether `L x y` holds, then the code from the next pair of
positions. Once one position is at its end the other advances; otherwise the lower position
advances if a line leaves `x` further on, the upper position if a line leaves `y` further on,
and both if neither. -/
def scanFrom (m n : ℕ) (L : ℕ → ℕ → Prop) [DecidableRel L] (x y : ℕ) : List ScanSymbol :=
  (if L x y then .one else .zero) ::
    if hx : x + 1 < m then
      if hy : y + 1 < n then
        if ∃ q < n, y < q ∧ L x q then .bottom :: scanFrom m n L x (y + 1)
        else if ∃ p < m, x < p ∧ L p y then .top :: scanFrom m n L (x + 1) y
        else scanFrom m n L (x + 1) (y + 1)
      else .top :: scanFrom m n L (x + 1) y
    else if hy : y + 1 < n then .bottom :: scanFrom m n L x (y + 1)
    else []
termination_by (m - x) + (n - y)

variable {m n : ℕ} {L L' : ℕ → ℕ → Prop} [DecidableRel L] [DecidableRel L']

theorem head?_scanFrom (x y : ℕ) :
    (scanFrom m n L x y).head? = some (if L x y then .one else .zero) := by
  rw [scanFrom]; rfl

theorem scanFrom_ne_nil (x y : ℕ) : scanFrom m n L x y ≠ [] := fun h ↦ by
  simpa [h] using head?_scanFrom (m := m) (n := n) (L := L) x y

theorem cons_ne_scanFrom {s : ScanSymbol} (hs : s = .top ∨ s = .bottom) (c : List ScanSymbol)
    (x y : ℕ) : s :: c ≠ scanFrom m n L x y := fun h ↦ by
  have := congrArg List.head? h
  rw [head?_scanFrom] at this
  rcases hs with rfl | rfl <;> split_ifs at this <;> simp at this

/-- Shifting the positions of a relation does not change its scanning code. -/
theorem scanFrom_add (a b : ℕ) (h : ∀ p < m, ∀ q < n, (L (a + p) (b + q) ↔ L' p q)) {x y : ℕ}
    (hx : x < m) (hy : y < n) :
    scanFrom (a + m) (b + n) L (a + x) (b + y) = scanFrom m n L' x y := by
  induction hk : (m - x) + (n - y) using Nat.strong_induction_on generalizing x y with
  | _ k ih =>
  conv_lhs => rw [scanFrom]
  conv_rhs => rw [scanFrom]
  simp only [h x hx y hy]
  congr 1
  have eb : b + y + 1 = b + (y + 1) := by omega
  have ea : a + x + 1 = a + (x + 1) := by omega
  by_cases hx1 : x + 1 < m <;> by_cases hy1 : y + 1 < n
  · have ihb := ih ((m - x) + (n - (y + 1))) (by omega) hx hy1 rfl
    have iht := ih ((m - (x + 1)) + (n - y)) (by omega) hx1 hy rfl
    have ihd := ih ((m - (x + 1)) + (n - (y + 1))) (by omega) hx1 hy1 rfl
    rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left hx1, dite_eq_left hy1]
    have e1 : (∃ q < b + n, b + y < q ∧ L (a + x) q) ↔ ∃ q < n, y < q ∧ L' x q := by
      constructor
      · rintro ⟨q, hq, hyq, hl⟩
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ q by omega)
        exact ⟨q, by omega, by omega, (h x hx q (by omega)).1 hl⟩
      · rintro ⟨q, hq, hyq, hl⟩
        exact ⟨b + q, by omega, by omega, (h x hx q hq).2 hl⟩
    have e2 : (∃ p < a + m, a + x < p ∧ L p (b + y)) ↔ ∃ p < m, x < p ∧ L' p y := by
      constructor
      · rintro ⟨p, hp, hxp, hl⟩
        obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ p by omega)
        exact ⟨p, by omega, by omega, (h p (by omega) y hy).1 hl⟩
      · rintro ⟨p, hp, hxp, hl⟩
        exact ⟨a + p, by omega, by omega, (h p hp y hy).2 hl⟩
    simp only [e1, e2]
    split_ifs
    · rw [eb, ihb]
    · rw [ea, iht]
    · rw [ea, eb, ihd]
  · rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left hx1, dite_eq_right hy1,
      ea, ih ((m - (x + 1)) + (n - y)) (by omega) hx1 hy rfl]
  · rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right hx1, dite_eq_left hy1,
      eb, ih ((m - x) + (n - (y + 1))) (by omega) hx hy1 rfl]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right hx1, dite_eq_right hy1]

theorem scanFrom_congr (h : ∀ p < m, ∀ q < n, (L p q ↔ L' p q)) {x y : ℕ} (hx : x < m)
    (hy : y < n) : scanFrom m n L x y = scanFrom m n L' x y := by
  simpa using scanFrom_add 0 0 (by simpa using h) hx hy

/-- If the relation associates the last positions `m` and `n` of an initial box and relates no
position inside the box to one outside it, the code of the whole is the code of the box followed
by the code from the next pair of positions. -/
theorem scanFrom_append {M N : ℕ} (hM : m + 1 < M) (hN : n + 1 < N) (hL : L m n)
    (hsep : ∀ p q, L p q → (p ≤ m ↔ q ≤ n)) {x y : ℕ} (hx : x ≤ m) (hy : y ≤ n) :
    scanFrom M N L x y = scanFrom (m + 1) (n + 1) L x y ++ scanFrom M N L (m + 1) (n + 1) := by
  induction hk : (m - x) + (n - y) using Nat.strong_induction_on generalizing x y with
  | _ k ih =>
  conv_lhs => rw [scanFrom]
  conv_rhs => arg 1; rw [scanFrom]
  rw [dite_eq_left (show x + 1 < M by omega), dite_eq_left (show y + 1 < N by omega)]
  by_cases hxm : x + 1 < m + 1 <;> by_cases hyn : y + 1 < n + 1
  · have ihb := ih ((m - x) + (n - (y + 1))) (by omega) hx (show y + 1 ≤ n by omega) rfl
    have iht := ih ((m - (x + 1)) + (n - y)) (by omega) (show x + 1 ≤ m by omega) hy rfl
    have ihd := ih ((m - (x + 1)) + (n - (y + 1))) (by omega) (show x + 1 ≤ m by omega)
      (show y + 1 ≤ n by omega) rfl
    have e1 : (∃ q < N, y < q ∧ L x q) ↔ ∃ q < n + 1, y < q ∧ L x q :=
      ⟨fun ⟨q, _, hyq, hl⟩ ↦ ⟨q, by have := (hsep x q hl).1 (by omega); omega, hyq, hl⟩,
        fun ⟨q, _, hyq, hl⟩ ↦ ⟨q, by omega, hyq, hl⟩⟩
    have e2 : (∃ p < M, x < p ∧ L p y) ↔ ∃ p < m + 1, x < p ∧ L p y :=
      ⟨fun ⟨p, _, hxp, hl⟩ ↦ ⟨p, by have := (hsep p y hl).2 (by omega); omega, hxp, hl⟩,
        fun ⟨p, _, hxp, hl⟩ ↦ ⟨p, by omega, hxp, hl⟩⟩
    rw [dite_eq_left hxm, dite_eq_left hyn]
    simp only [e1, e2]
    split_ifs <;> simp only [List.cons_append, List.cons.injEq, true_and] <;> assumption
  · obtain rfl : y = n := by omega
    have hxm' : x < m := by omega
    have iht := ih ((m - (x + 1)) + (y - y)) (by omega) (show x + 1 ≤ m by omega) le_rfl rfl
    have e1 : ¬ ∃ q < N, y < q ∧ L x q := fun ⟨q, _, hyq, hl⟩ ↦
      absurd ((hsep x q hl).1 (by omega)) (by omega)
    rw [dite_eq_left hxm, dite_eq_right hyn, ite_eq_right e1,
      ite_eq_left (show ∃ p < M, x < p ∧ L p y from ⟨m, Nat.lt_of_succ_lt hM, hxm', hL⟩)]
    simpa only [List.cons_append, List.cons.injEq, true_and]
  · obtain rfl : x = m := by omega
    have hyn' : y < n := by omega
    have ihb := ih ((x - x) + (n - (y + 1))) (by omega) le_rfl (show y + 1 ≤ n by omega) rfl
    rw [dite_eq_right hxm, dite_eq_left hyn,
      ite_eq_left (show ∃ q < N, y < q ∧ L x q from ⟨n, Nat.lt_of_succ_lt hN, hyn', hL⟩)]
    simpa only [List.cons_append, List.cons.injEq, true_and]
  · obtain rfl : x = m := by omega
    obtain rfl : y = n := by omega
    have e1 : ¬ ∃ q < N, y < q ∧ L x q := fun ⟨q, _, hyq, hl⟩ ↦
      absurd ((hsep x q hl).1 le_rfl) (by omega)
    have e2 : ¬ ∃ p < M, x < p ∧ L p y := fun ⟨p, _, hxp, hl⟩ ↦
      absurd ((hsep p y hl).2 le_rfl) (by omega)
    rw [dite_eq_right hxm, dite_eq_right hyn, ite_eq_right e1, ite_eq_right e2]
    rfl

/-- After the scanned pair, a relation that obeys the No-Crossing Constraint inside its box is
either finished, or the coder advances one or both positions past cells it does not relate. -/
private theorem scanFrom_eq_cons (hL : ∀ ⦃p q p' q'⦄, L p q → L p' q' → p < p' → q ≤ q')
    (hb : ∀ p q, L p q → p < m ∧ q < n) {x y : ℕ} (hx : x < m) (hy : y < n) :
    ∃ t, scanFrom m n L x y = (if L x y then .one else .zero) :: t ∧
      (t = [] ∧ m = x + 1 ∧ n = y + 1 ∨
        y + 1 < n ∧ (∀ p, x < p → ¬ L p y) ∧ t = .bottom :: scanFrom m n L x (y + 1) ∨
        x + 1 < m ∧ (∀ q, y < q → ¬ L x q) ∧ t = .top :: scanFrom m n L (x + 1) y ∨
        x + 1 < m ∧ y + 1 < n ∧ (∀ p, x < p → ¬ L p y) ∧ (∀ q, y < q → ¬ L x q) ∧
          t = scanFrom m n L (x + 1) (y + 1)) := by
  rw [scanFrom]
  refine ⟨_, rfl, ?_⟩
  by_cases hx1 : x + 1 < m <;> by_cases hy1 : y + 1 < n
  · rw [dite_eq_left hx1, dite_eq_left hy1]
    split_ifs with h1 h2
    · obtain ⟨q, -, hyq, hq⟩ := h1
      exact .inr <| .inl ⟨hy1, fun p hxp hp ↦ absurd (hL hq hp hxp) (by omega), rfl⟩
    · exact .inr <| .inr <| .inl ⟨hx1, fun q hyq hq ↦ h1 ⟨q, (hb x q hq).2, hyq, hq⟩, rfl⟩
    · exact .inr <| .inr <| .inr ⟨hx1, hy1, fun p hxp hp ↦ h2 ⟨p, (hb p y hp).1, hxp, hp⟩,
        fun q hyq hq ↦ h1 ⟨q, (hb x q hq).2, hyq, hq⟩, rfl⟩
  · rw [dite_eq_left hx1, dite_eq_right hy1]
    exact .inr <| .inr <| .inl ⟨hx1, fun q hyq hq ↦ absurd (hb x q hq).2 (by omega), rfl⟩
  · rw [dite_eq_right hx1, dite_eq_left hy1]
    exact .inr <| .inl ⟨hy1, fun p hxp hp ↦ absurd (hb p y hp).1 (by omega), rfl⟩
  · rw [dite_eq_right hx1, dite_eq_right hy1]
    exact .inl ⟨rfl, by omega, by omega⟩

private theorem ite_scanSymbol_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then ScanSymbol.one else .zero) = if Q then .one else .zero) : P ↔ Q := by
  split_ifs at h <;> simp_all

/-- Two relations that obey the No-Crossing Constraint inside their boxes and have the same
scanning code from a pair of positions have the same box and relate the same positions from
there on. -/
theorem scanFrom_inj {m' n' : ℕ} (hL : ∀ ⦃p q p' q'⦄, L p q → L p' q' → p < p' → q ≤ q')
    (hL' : ∀ ⦃p q p' q'⦄, L' p q → L' p' q' → p < p' → q ≤ q')
    (hb : ∀ p q, L p q → p < m ∧ q < n) (hb' : ∀ p q, L' p q → p < m' ∧ q < n') {x y : ℕ}
    (hx : x < m) (hy : y < n) (hx' : x < m') (hy' : y < n')
    (h : scanFrom m n L x y = scanFrom m' n' L' x y) :
    m = m' ∧ n = n' ∧ ∀ p q, x ≤ p → y ≤ q → (L p q ↔ L' p q) := by
  induction hk : (m - x) + (n - y) using Nat.strong_induction_on generalizing x y with
  | _ k ih =>
  obtain ⟨t, ht, hc⟩ := scanFrom_eq_cons hL hb hx hy
  obtain ⟨t', ht', hc'⟩ := scanFrom_eq_cons hL' hb' hx' hy'
  rw [ht, ht', List.cons.injEq] at h
  obtain ⟨hbit, rfl⟩ := h
  have hxy := ite_scanSymbol_iff hbit
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨hy1, hp, rfl⟩ | ⟨hx1, hq, rfl⟩ | ⟨hx1, hy1, hp, hq, rfl⟩ <;>
  rcases hc' with ⟨he, rfl, rfl⟩ | ⟨hy1', hp', he⟩ | ⟨hx1', hq', he⟩ |
    ⟨hx1', hy1', hp', hq', he⟩
  · refine ⟨rfl, rfl, fun p q hxp hyq ↦ ?_⟩
    rcases hxp.eq_or_lt with rfl | hxp
    · rcases hyq.eq_or_lt with rfl | hyq
      · exact hxy
      · exact iff_of_false (fun h ↦ absurd (hb _ _ h).2 (by omega))
          fun h ↦ absurd (hb' _ _ h).2 (by omega)
    · exact iff_of_false (fun h ↦ absurd (hb _ _ h).1 (by omega))
        fun h ↦ absurd (hb' _ _ h).1 (by omega)
  · simp at he
  · simp at he
  · exact (scanFrom_ne_nil _ _ he.symm).elim
  · simp at he
  · obtain ⟨rfl, rfl, hag⟩ := ih _ (by omega) hx hy1 hx' hy1' (List.cons.inj he).2 rfl
    refine ⟨rfl, rfl, fun p q hxp hyq ↦ ?_⟩
    rcases hyq.eq_or_lt with rfl | hyq
    · rcases hxp.eq_or_lt with rfl | hxp
      exacts [hxy, iff_of_false (hp p hxp) (hp' p hxp)]
    · exact hag p q hxp hyq
  · simp at he
  · exact (cons_ne_scanFrom (.inr rfl) _ _ _ he).elim
  · simp at he
  · simp at he
  · obtain ⟨rfl, rfl, hag⟩ := ih _ (by omega) hx1 hy hx1' hy' (List.cons.inj he).2 rfl
    refine ⟨rfl, rfl, fun p q hxp hyq ↦ ?_⟩
    rcases hxp.eq_or_lt with rfl | hxp
    · rcases hyq.eq_or_lt with rfl | hyq
      exacts [hxy, iff_of_false (hq q hyq) (hq' q hyq)]
    · exact hag p q hxp hyq
  · exact (cons_ne_scanFrom (.inl rfl) _ _ _ he).elim
  · exact (scanFrom_ne_nil _ _ he).elim
  · exact (cons_ne_scanFrom (.inr rfl) _ _ _ he.symm).elim
  · exact (cons_ne_scanFrom (.inl rfl) _ _ _ he.symm).elim
  · obtain ⟨rfl, rfl, hag⟩ := ih _ (by omega) hx1 hy1 hx1' hy1' he rfl
    refine ⟨rfl, rfl, fun p q hxp hyq ↦ ?_⟩
    rcases hxp.eq_or_lt with rfl | hxp
    · rcases hyq.eq_or_lt with rfl | hyq
      exacts [hxy, iff_of_false (hq q hyq) (hq' q hyq)]
    · rcases hyq.eq_or_lt with rfl | hyq
      exacts [iff_of_false (hp p hxp) (hp' p hxp), hag p q hxp hyq]

namespace AR

variable {ι : Type*} {τ : ι → Type*}

/-- On a single tier, a representation is determined by its word. -/
theorem wordHom_injective [Subsingleton ι] (i : ι) : Function.Injective (wordHom (τ := τ) i) :=
  fun X Y h ↦ ext (funext fun k ↦ Subsingleton.elim i k ▸ congrArg FreeMonoid.toList h)
    fun k l p q ↦ by simp [Subsingleton.elim l k, Link, lines_self]

/-- No multiplicative map from representations to strings is injective when one tier carries two
labels and another tier a third. -/
theorem not_injective_mulHom_freeMonoid {α : Type*} (f : AR τ →ₙ* FreeMonoid α) {i j : ι}
    (hij : i ≠ j) {x y : τ i} (hxy : x ≠ y) (z : τ j) : ¬ Function.Injective f := by
  classical
  intro hf
  let single (k : ι) (a : τ k) : AR τ := ofWords (Function.update (fun _ ↦ []) k [a])
  have word_single (k : ι) (a : τ k) : (single k a).word k = [a] := by simp [single]
  have support_single (k : ι) (a : τ k) : (single k a).support = {k} := by
    ext l
    rcases eq_or_ne l k with rfl | h
    · simp [word_single]
    · simp [single, h]
  have hcomm {a : τ i} : Commute (single i a) (single j z) :=
    commute_of_disjoint_support <| by
      rw [support_single, support_single]
      exact Set.disjoint_singleton.2 hij
  have hfz : f (single j z) ≠ 1 := fun h ↦ by
    have := congrArg (fun X ↦ ((X : AR τ).word j).length)
      (hf (show f (single j z * single j z) = f (single j z) by rw [map_mul, h, one_mul]))
    simp [word_single] at this
  have hxy' := congrArg (fun X ↦ (X : AR τ).word i) <| hf <| show
      f (single i x * single i y) = f (single i y * single i x) by
    rw [map_mul, map_mul]
    exact (FreeMonoid.commute_trans (hcomm.map f) (hcomm.symm.map f) hfz).eq
  simp [word_single] at hxy'
  exact hxy hxy'.1

/-- The scanning code of the lines of `X` from tier `i` to tier `j`, read from the first
positions of both tiers. -/
def scanningCode (X : AR τ) (i j : ι) : List ScanSymbol :=
  scanFrom (X.word i).length (X.word j).length (X.Link i j) 0 0

variable {X Y : AR τ} {i j : ι}

/-- Between tiers whose lines do not cross, two representations have the same scanning code
exactly when they have words of the same lengths and the same lines. -/
theorem scanningCode_eq_iff (hX : X.NoCrossing) (hY : Y.NoCrossing) (hXi : X.word i ≠ [])
    (hXj : X.word j ≠ []) (hYi : Y.word i ≠ []) (hYj : Y.word j ≠ []) :
    X.scanningCode i j = Y.scanningCode i j ↔
      (X.word i).length = (Y.word i).length ∧ (X.word j).length = (Y.word j).length ∧
        ∀ p q, X.Link i j p q ↔ Y.Link i j p q := by
  have hXi' := List.length_pos_iff.2 hXi
  have hXj' := List.length_pos_iff.2 hXj
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := scanFrom_inj (isNonCrossing_lines_iff.1 (hX i j))
      (isNonCrossing_lines_iff.1 (hY i j)) (fun _ _ h ↦ ⟨h.lt_left, h.lt_right⟩)
      (fun _ _ h ↦ ⟨h.lt_left, h.lt_right⟩) hXi' hXj' (List.length_pos_iff.2 hYi)
      (List.length_pos_iff.2 hYj) h
    exact ⟨h₁, h₂, fun p q ↦ h₃ p q (Nat.zero_le _) (Nat.zero_le _)⟩
  · unfold scanningCode
    rw [← h₁, ← h₂]
    exact scanFrom_congr (fun p _ q _ ↦ h₃ p q) hXi' hXj'

/-- The scanning code of a product whose left factor associates its last positions is the
concatenation of the codes of the factors. -/
theorem scanningCode_mul (hYi : Y.word i ≠ []) (hYj : Y.word j ≠ [])
    (h : X.Link i j ((X.word i).length - 1) ((X.word j).length - 1)) :
    (X * Y).scanningCode i j = X.scanningCode i j ++ Y.scanningCode i j := by
  have hi := h.lt_left
  have hj := h.lt_right
  have hYi' := List.length_pos_iff.2 hYi
  have hYj' := List.length_pos_iff.2 hYj
  obtain ⟨m, hm⟩ : ∃ m, (X.word i).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, (X.word j).length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have hsep : ∀ p q, (X * Y).Link i j p q → (p ≤ m ↔ q ≤ n) := fun p q hpq ↦ by
    rcases (link_mul i j p q).1 hpq with h | ⟨hp, hq, -⟩
    · have := h.lt_left; have := h.lt_right; omega
    · omega
  have hL : (X * Y).Link i j m n := (link_mul i j m n).2 (.inl (by simpa [hm, hn] using h))
  unfold scanningCode
  rw [scanFrom_append (m := m) (n := n) (by simp; omega) (by simp; omega) hL hsep (Nat.zero_le _)
    (Nat.zero_le _), ← hm, ← hn]
  congr 1
  · refine scanFrom_congr (fun p hp q hq ↦ ?_) (by omega) (by omega)
    rw [link_mul]
    exact or_iff_left fun ⟨h, _⟩ ↦ by omega
  · have := scanFrom_add (L := (X * Y).Link i j) (L' := Y.Link i j) (X.word i).length
      (X.word j).length (fun p _ q _ ↦ by
        rw [link_mul]
        simp [show ¬ X.Link i j ((X.word i).length + p) ((X.word j).length + q) from
          fun h ↦ by have := h.lt_left; omega]) (x := 0) (y := 0) hYi' hYj'
    simpa using this

/-- Without an association at the end of the left factor, the scanning code is not compositional,
even between tiers whose lines do not cross. -/
theorem not_forall_scanningCode_mul [DecidableEq ι] (hij : i ≠ j) (a : τ i) (b : τ j) :
    ¬ ∀ X Y : AR τ, X.NoCrossing → Y.NoCrossing →
      (X * Y).scanningCode i j = X.scanningCode i j ++ Y.scanningCode i j := by
  let E : AR τ := fromRel (Function.update (Function.update (fun _ ↦ []) i [a, a]) j [b, b])
    fun i' j' p q ↦ i' = i ∧ j' = j ∧ p = 1 ∧ q = 0
  have hwi : E.word i = [a, a] := by
    rw [word_fromRel, Function.update_of_ne hij, Function.update_self]
  have hwj : E.word j = [b, b] := by rw [word_fromRel, Function.update_self]
  have hE : ∀ p q, E.Link i j p q ↔ p = 1 ∧ q = 0 := fun p q ↦ by
    simp only [E, link_fromRel, Function.update_of_ne hij, Function.update_self,
      List.length_cons, List.length_nil]
    simp only [hij, hij.symm, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    omega
  have hEnc : E.NoCrossing := fun i' j' ↦ isNonCrossing_lines_iff.2 fun p q p' q' h h' hlt ↦ by
    simp only [E, link_fromRel] at h h'
    grind
  have h1 : E.scanningCode i j = scanFrom 2 2 (fun p q ↦ p = 1 ∧ q = 0) 0 0 := by
    unfold scanningCode
    rw [hwi, hwj]
    exact scanFrom_congr (fun p _ q _ ↦ hE p q) (Nat.succ_pos _) (Nat.succ_pos _)
  have h2 : (E * E).scanningCode i j =
      scanFrom 4 4 (fun p q ↦ p = 1 ∧ q = 0 ∨ p = 3 ∧ q = 2) 0 0 := by
    unfold scanningCode
    simp only [word_mul, hwi, hwj, List.length_append, List.length_cons, List.length_nil]
    refine scanFrom_congr (fun p _ q _ ↦ ?_) (Nat.succ_pos _) (Nat.succ_pos _)
    rw [link_mul, hE, hwi, hwj]
    simp only [List.length_cons, List.length_nil, hE]
    omega
  intro h
  have := h E E hEnc hEnc
  rw [h1, h2] at this
  simp [scanFrom] at this

end AR

end Autosegmental
