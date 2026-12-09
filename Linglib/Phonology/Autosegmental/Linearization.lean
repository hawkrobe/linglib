/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.GroupTheory.FreeGroup.FreeMonoid
public import Linglib.Phonology.Autosegmental.TwoTier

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

Kornai's triple code adds the labels of the tiers. Each `0` or `1` of the scanning code becomes a
triple: the label of the upper tape, the bit, and the label of the lower tape, with a blank in
place of the label of a tape the coder did not advance to reach that pair. The letters `t` and `b`
become the blanks. The scanning code and the two words are read back from the triple code by
homomorphisms of free monoids, so the triple code inherits both properties of the scanning code.
On the representations whose lines do not cross and whose last positions are associated, which
form a subsemigroup, it is a multiplicative map into a free monoid, and on two tiers it is
injective there. The representations Wiebe's argument uses, a single label on one tier, lie
outside this subsemigroup.

## Main definitions

* `ScanSymbol`: the letters `0`, `1`, `t` and `b` of the scanning code.
* `scanFrom m n L x y`: the scanning code of a relation `L` between the positions below `m` and
  the positions below `n`, read from positions `x` and `y`.
* `AR.scanningCode X i j`: the scanning code of the lines of `X` from tier `i` to tier `j`.
* `ScanTriple`: the letters of the triple code.
* `ScanTriple.ofScan c u v`: the triples of the scanning code `c` labelled from the words `u`
  and `v`.
* `AR.tripleCode X i j`: the triple code of tiers `i` and `j` of `X`.
* `AR.linkedAtEnd i j`: the subsemigroup of representations whose lines do not cross and whose
  last positions on tiers `i` and `j` are associated.
* `AR.tripleCodeHom i j`: the triple code as a multiplicative map on that subsemigroup.

## Main results

* `AR.wordHom_injective`: on a single tier, the word is an injective monoid homomorphism.
* `AR.not_injective_mulHom_freeMonoid`: no multiplicative map from representations to strings
  is injective.
* `AR.scanningCode_eq_iff`: between tiers whose lines do not cross, two representations have the
  same scanning code exactly when they have words of the same lengths and the same lines.
* `AR.scanningCode_mul`: the scanning code of a product whose left factor ends in an association
  is the concatenation of the codes of the factors.
* `AR.not_forall_scanningCode_mul`: without that condition the scanning code is not compositional.
* `AR.filterMap_top_tripleCode`, `AR.filterMap_bottom_tripleCode`,
  `AR.flatMap_toScan_tripleCode`: the two words and the scanning code are read back from the
  triple code.
* `AR.tripleCode_mul`: the triple code is compositional where the scanning code is.
* `AR.tripleCodeHom_injective`: on two tiers, the triple code is injective on representations
  whose lines do not cross and whose last positions are associated.

## Implementation notes

An encoding is a multiplicative map `AR τ →ₙ* FreeMonoid α`, with no condition on the empty
representation, as Wiebe defines compositionality.

The coder is defined on a relation between two initial segments of `ℕ`, so that the code of a
factor of a product is the code of the product's relation inside the factor's positions. Kornai's
coder starts at the first positions of both tapes, so the code says nothing about a
representation with an empty tier. Lines can continue from both scanned positions only when two
lines cross, a case Kornai's coder leaves open; the definition then advances the lower tape.

The triple code is defined from the scanning code, as Kornai obtains it, by a transducer that
reads the scanning code and the two words. Its compositionality then follows from the scanning
code's and from the fact that the transducer reads a concatenation piece by piece once it reads
the first piece exactly. A triple is a structure with named fields rather than a product
`Option α × Bool × Option β`.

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

theorem scanFrom_eq_cons_tail (x y : ℕ) :
    scanFrom m n L x y = (if L x y then .one else .zero) :: (scanFrom m n L x y).tail :=
  (List.cons_head?_tail (head?_scanFrom x y)).symm

theorem tail_scanFrom (x y : ℕ) :
    (scanFrom m n L x y).tail =
      if x + 1 < m then
        if y + 1 < n then
          if ∃ q < n, y < q ∧ L x q then .bottom :: scanFrom m n L x (y + 1)
          else if ∃ p < m, x < p ∧ L p y then .top :: scanFrom m n L (x + 1) y
          else scanFrom m n L (x + 1) (y + 1)
        else .top :: scanFrom m n L (x + 1) y
      else if y + 1 < n then .bottom :: scanFrom m n L x (y + 1)
      else [] := by
  rw [scanFrom, List.tail_cons]
  simp only [dite_eq_ite]

/-- A letter of the triple code: the label of the upper tape if the coder advanced it to reach the
scanned pair, whether the pair is associated, and the label of the lower tape if the coder advanced
it. -/
structure ScanTriple (α β : Type*) where
  /-- The label of the upper tape, or a blank. -/
  top : Option α
  /-- Whether the scanned positions are associated. -/
  linked : Bool
  /-- The label of the lower tape, or a blank. -/
  bottom : Option β
  deriving DecidableEq

namespace ScanTriple

variable {α β : Type*}

/-- The triples of a scanning code labelled from the words `u` and `v`: each `0` or `1` takes the
next label of each tape the coder advanced to reach it, and a blank for the other tape when the
preceding letter is `t` or `b`. -/
def ofScan : List ScanSymbol → List α → List β → List (ScanTriple α β)
  | .top :: s :: c, a :: u, v => ⟨some a, s = .one, none⟩ :: ofScan c u v
  | .bottom :: s :: c, u, b :: v => ⟨none, s = .one, some b⟩ :: ofScan c u v
  | .one :: c, a :: u, b :: v => ⟨some a, true, some b⟩ :: ofScan c u v
  | .zero :: c, a :: u, b :: v => ⟨some a, false, some b⟩ :: ofScan c u v
  | _, _, _ => []

/-- The part of the scanning code a triple encodes: its bit, preceded by `t` or `b` when one of
its labels is blank. -/
def toScan (t : ScanTriple α β) : List ScanSymbol :=
  match t.top, t.bottom with
  | some _, none => [.top, if t.linked then .one else .zero]
  | none, some _ => [.bottom, if t.linked then .one else .zero]
  | _, _ => [if t.linked then .one else .zero]

/-- Once the transducer reads a scanning code and two words exactly, it reads their
concatenations with further codes and words piece by piece. -/
theorem ofScan_append {c c' : List ScanSymbol} {u u' : List α} {v v' : List β}
    (hc : (ofScan c u v).flatMap toScan = c) (hu : (ofScan c u v).filterMap top = u)
    (hv : (ofScan c u v).filterMap bottom = v) :
    ofScan (c ++ c') (u ++ u') (v ++ v') = ofScan c u v ++ ofScan c' u' v' := by
  fun_induction ofScan c u v
  case case5 => subst hc hu hv; simp
  all_goals
    rename_i ih
    simp only [ofScan, List.flatMap_cons, List.filterMap_cons, toScan, List.cons_append,
      List.nil_append, List.cons.injEq, true_and] at hc hu hv ⊢
    exact ih hc.2 hu hv

theorem ofScan_bit (P : Prop) [Decidable P] (c : List ScanSymbol) (a : α) (u : List α) (b : β)
    (v : List β) :
    ofScan ((if P then .one else .zero) :: c) (a :: u) (b :: v) =
      ⟨some a, decide P, some b⟩ :: ofScan c u v := by
  split_ifs <;> simp [ofScan, *]

end ScanTriple

open ScanTriple

/-- The transducer reads the scanning code after its first pair exactly, given one label for each
remaining position of each tape. -/
theorem ofScan_tail_scanFrom {α β : Type*} {u : List α} {v : List β} {x y : ℕ}
    (hu : x + u.length + 1 = m) (hv : y + v.length + 1 = n) :
    (ofScan (scanFrom m n L x y).tail u v).flatMap toScan = (scanFrom m n L x y).tail ∧
      (ofScan (scanFrom m n L x y).tail u v).filterMap top = u ∧
      (ofScan (scanFrom m n L x y).tail u v).filterMap bottom = v := by
  induction hk : u.length + v.length using Nat.strong_induction_on generalizing x y u v with
  | _ k ih =>
  have down (hy : y + 1 < n) :
      (ofScan (.bottom :: scanFrom m n L x (y + 1)) u v).flatMap toScan =
          .bottom :: scanFrom m n L x (y + 1) ∧
        (ofScan (.bottom :: scanFrom m n L x (y + 1)) u v).filterMap top = u ∧
        (ofScan (.bottom :: scanFrom m n L x (y + 1)) u v).filterMap bottom = v := by
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil (show v ≠ [] by rintro rfl; simp at hv; omega)
    simp only [List.length_cons] at hv hk
    obtain ⟨h₁, h₂, h₃⟩ := ih (u.length + v.length) (by omega) (x := x) (y := y + 1) hu
      (by omega) rfl
    rw [scanFrom_eq_cons_tail x (y + 1)]
    simp only [ofScan, List.flatMap_cons, List.filterMap_cons, toScan, h₁, h₂, h₃]
    split_ifs <;> simp_all
  have up (hx : x + 1 < m) :
      (ofScan (.top :: scanFrom m n L (x + 1) y) u v).flatMap toScan =
          .top :: scanFrom m n L (x + 1) y ∧
        (ofScan (.top :: scanFrom m n L (x + 1) y) u v).filterMap top = u ∧
        (ofScan (.top :: scanFrom m n L (x + 1) y) u v).filterMap bottom = v := by
    obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by rintro rfl; simp at hu; omega)
    simp only [List.length_cons] at hu hk
    obtain ⟨h₁, h₂, h₃⟩ := ih (u.length + v.length) (by omega) (x := x + 1) (y := y) (by omega)
      hv rfl
    rw [scanFrom_eq_cons_tail (x + 1) y]
    simp only [ofScan, List.flatMap_cons, List.filterMap_cons, toScan, h₁, h₂, h₃]
    split_ifs <;> simp_all
  have both (hx : x + 1 < m) (hy : y + 1 < n) :
      (ofScan (scanFrom m n L (x + 1) (y + 1)) u v).flatMap toScan =
          scanFrom m n L (x + 1) (y + 1) ∧
        (ofScan (scanFrom m n L (x + 1) (y + 1)) u v).filterMap top = u ∧
        (ofScan (scanFrom m n L (x + 1) (y + 1)) u v).filterMap bottom = v := by
    obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by rintro rfl; simp at hu; omega)
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil (show v ≠ [] by rintro rfl; simp at hv; omega)
    simp only [List.length_cons] at hu hv hk
    obtain ⟨h₁, h₂, h₃⟩ := ih (u.length + v.length) (by omega) (x := x + 1) (y := y + 1)
      (by omega) (by omega) rfl
    rw [scanFrom_eq_cons_tail (x + 1) (y + 1), ofScan_bit]
    simp only [List.flatMap_cons, List.filterMap_cons, toScan, h₁, h₂, h₃]
    split_ifs <;> simp_all
  rw [tail_scanFrom]
  split_ifs with h₁ h₂ h₃ h₄ h₂
  · exact down h₂
  · exact up h₁
  · exact both h₁ h₂
  · exact up h₁
  · exact down h₂
  · obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [ofScan]

namespace AR

section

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

/-- The triple code of tiers `i` and `j` of `X`: its scanning code labelled from the two words. -/
def tripleCode (X : AR τ) (i j : ι) : List (ScanTriple (τ i) (τ j)) :=
  ofScan (X.scanningCode i j) (X.word i) (X.word j)

private theorem tripleCode_decode (hi : X.word i ≠ []) (hj : X.word j ≠ []) :
    (X.tripleCode i j).flatMap toScan = X.scanningCode i j ∧
      (X.tripleCode i j).filterMap top = X.word i ∧
      (X.tripleCode i j).filterMap bottom = X.word j := by
  obtain ⟨a, u, hu⟩ := List.exists_cons_of_ne_nil hi
  obtain ⟨b, v, hv⟩ := List.exists_cons_of_ne_nil hj
  have hu' : 0 + u.length + 1 = (X.word i).length := by simp [hu]
  have hv' : 0 + v.length + 1 = (X.word j).length := by simp [hv]
  obtain ⟨h₁, h₂, h₃⟩ := ofScan_tail_scanFrom (L := X.Link i j) hu' hv'
  unfold tripleCode scanningCode
  rw [scanFrom_eq_cons_tail, hu, hv, ofScan_bit]
  simp only [List.flatMap_cons, List.filterMap_cons, toScan, ← hu, ← hv, h₁, h₂, h₃]
  split_ifs <;> simp_all

/-- The scanning code is read back from the triple code. -/
theorem flatMap_toScan_tripleCode (hi : X.word i ≠ []) (hj : X.word j ≠ []) :
    (X.tripleCode i j).flatMap toScan = X.scanningCode i j :=
  (tripleCode_decode hi hj).1

/-- The word of the upper tier is read back from the triple code. -/
theorem filterMap_top_tripleCode (hi : X.word i ≠ []) (hj : X.word j ≠ []) :
    (X.tripleCode i j).filterMap top = X.word i :=
  (tripleCode_decode hi hj).2.1

/-- The word of the lower tier is read back from the triple code. -/
theorem filterMap_bottom_tripleCode (hi : X.word i ≠ []) (hj : X.word j ≠ []) :
    (X.tripleCode i j).filterMap bottom = X.word j :=
  (tripleCode_decode hi hj).2.2

/-- The triple code of a product whose left factor associates its last positions is the
concatenation of the codes of the factors. -/
theorem tripleCode_mul (hYi : Y.word i ≠ []) (hYj : Y.word j ≠ [])
    (h : X.Link i j ((X.word i).length - 1) ((X.word j).length - 1)) :
    (X * Y).tripleCode i j = X.tripleCode i j ++ Y.tripleCode i j := by
  have hi : X.word i ≠ [] := List.length_pos_iff.1 (by have := h.lt_left; omega)
  have hj : X.word j ≠ [] := List.length_pos_iff.1 (by have := h.lt_right; omega)
  obtain ⟨h₁, h₂, h₃⟩ := tripleCode_decode hi hj
  unfold tripleCode at *
  rw [scanningCode_mul hYi hYj h, word_mul, word_mul]
  exact ofScan_append h₁ h₂ h₃

/-- The representations whose lines do not cross and whose last positions on tiers `i` and `j`
are associated, a subsemigroup. -/
def linkedAtEnd (i j : ι) : Subsemigroup (AR τ) where
  carrier := {X | X.NoCrossing ∧ X.Link i j ((X.word i).length - 1) ((X.word j).length - 1)}
  mul_mem' {X Y} hX hY := by
    have hi := hY.2.lt_left
    have hj := hY.2.lt_right
    refine ⟨hX.1.mul hY.1, (link_mul i j _ _).2 (.inr ⟨?_, ?_, ?_⟩)⟩ <;>
      simp only [word_mul, List.length_append]
    · omega
    · omega
    · rw [Nat.add_sub_assoc (by omega), Nat.add_sub_cancel_left, Nat.add_sub_assoc (by omega),
        Nat.add_sub_cancel_left]
      exact hY.2

/-- The triple code of tiers `i` and `j` as a multiplicative map on the representations that
end in an association between them. -/
def tripleCodeHom (i j : ι) :
    linkedAtEnd (τ := τ) i j →ₙ* FreeMonoid (ScanTriple (τ i) (τ j)) where
  toFun X := FreeMonoid.ofList ((X : AR τ).tripleCode i j)
  map_mul' X Y := by
    have hi := Y.2.2.lt_left
    have hj := Y.2.2.lt_right
    show FreeMonoid.ofList ((X * Y : AR τ).tripleCode i j) = _
    rw [tripleCode_mul (List.length_pos_iff.1 (by omega)) (List.length_pos_iff.1 (by omega)) X.2.2]
    rfl

@[simp] theorem tripleCodeHom_apply (X : linkedAtEnd (τ := τ) i j) :
    tripleCodeHom i j X = FreeMonoid.ofList ((X : AR τ).tripleCode i j) := rfl

end

open Tier in
/-- On two tiers, the triple code is injective on the representations whose lines do not cross
and whose last positions are associated. -/
theorem tripleCodeHom_injective {τ : Tier → Type*} :
    Function.Injective (tripleCodeHom (τ := τ) upper lower) := by
  rintro ⟨X, hX, hXl⟩ ⟨Y, hY, hYl⟩ h
  have h : X.tripleCode upper lower = Y.tripleCode upper lower := congrArg FreeMonoid.toList h
  have hXu : X.word upper ≠ [] := List.length_pos_iff.1 (by have := hXl.lt_left; omega)
  have hXd : X.word lower ≠ [] := List.length_pos_iff.1 (by have := hXl.lt_right; omega)
  have hYu : Y.word upper ≠ [] := List.length_pos_iff.1 (by have := hYl.lt_left; omega)
  have hYd : Y.word lower ≠ [] := List.length_pos_iff.1 (by have := hYl.lt_right; omega)
  have hs : X.scanningCode upper lower = Y.scanningCode upper lower := by
    rw [← flatMap_toScan_tripleCode hXu hXd, h, flatMap_toScan_tripleCode hYu hYd]
  refine Subtype.ext <| ext_of_upper_lower ?_ ?_
    ((scanningCode_eq_iff hX hY hXu hXd hYu hYd).1 hs).2.2
  · rw [← filterMap_top_tripleCode hXu hXd, h, filterMap_top_tripleCode hYu hYd]
  · rw [← filterMap_bottom_tripleCode hXu hXd, h, filterMap_bottom_tripleCode hYu hYd]

end AR

end Autosegmental
