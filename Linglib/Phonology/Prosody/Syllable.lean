module

public import Mathlib.Data.PNat.Defs
public import Linglib.Phonology.Segmental.Basic

/-!
# Syllables

This file defines nucleus-headed syllables. A nucleus-headed syllable is an onset over a spine
of morae whose first mora is the nucleus, and its weight is its number of morae.

## Main definitions

* `Syllable`: a nucleus-headed syllable, with an `onset`, the `nucleus` that bears its first
  mora, and the `tail` of further morae.
* `Syllable.moraCount`, `weight`: the number of morae and the weight.
* `Syllable.ofVowel`: the open syllable of a short vowel.
* `Syllable.Weight`, `Yield`: a mora count, and the weight profile of a string of syllables.

## Implementation notes

* A `Syllable` is the special case of a syllable of a `MoraicForm` in which the nucleus bears
  the first mora, so that every syllable is at least light. [vasquez-aguilar-etal-2026] shows
  that a language need not observe it: in Shiwilu a syllable whose nucleus is the interior vowel
  takes its only mora from its coda.
* `Syllable.Weight` is `Nat`, the mora count, and `Weight.light`, `heavy`, and `superheavy`
  name one, two, and three morae.

## TODO

* Read `Syllable` off the syllables of a `MoraicForm` that the nucleus heads, and its weight off
  `MoraicForm.weight`.

## References

* [L. M. Hyman, *A Theory of Phonological Weight* (1985)][hyman-1985]
* [B. Hayes, *Compensatory Lengthening in Moraic Phonology* (1989)][hayes-1989]
* [J. J. McCarthy and A. Prince, *Prosodic Morphology: Constraint Interaction and
  Satisfaction* (1993)][mccarthy-prince-1993]
* [H. Dolatian, *Computational Locality of Cyclic Phonology in Armenian* (2020)][dolatian-2020]
* [A. Vásquez-Aguilar, M. K. Gordon, A. Katsika and S. Th. Gries, *Moraicity, gemination and
  syllable well-formedness in Shiwilu* (2026)][vasquez-aguilar-etal-2026]
-/

@[expose] public section

namespace Prosody

open Phonology (Segment)

/-! ### Syllables -/

/-- A nucleus-headed syllable: a non-moraic `onset`, the `nucleus`, which bears the first mora,
and the `tail` of further morae, those of a long vowel and of a moraic coda, each given by the
melody it dominates. -/
structure Syllable where
  /-- The non-moraic onset melody. -/
  onset : List Segment
  /-- The nucleus, the melody of the first mora. -/
  nucleus : List Segment
  /-- The melodies of the further morae. -/
  tail : List (List Segment)
  deriving DecidableEq

namespace Syllable

/-- Syllable weight is the mora count; `Weight.light`, `heavy`, and `superheavy` name one, two,
and three morae. -/
abbrev Weight := Nat

namespace Weight
abbrev light : Weight := 1
abbrev heavy : Weight := 2
abbrev superheavy : Weight := 3
end Weight

/-- The number of morae: the nucleus mora and the tail. -/
def moraCount (σ : Syllable) : Nat := σ.tail.length + 1

/-- The weight of a syllable, its mora count: the weight units of [hyman-1985] and the morae of
[hayes-1989]. -/
abbrev weight (σ : Syllable) : Weight := σ.moraCount

theorem moraCount_pos (σ : Syllable) : 0 < σ.moraCount := Nat.succ_pos _

/-- The open syllable of an onset and a short vowel has one mora. -/
def ofVowel (onset : List Segment) (v : Segment) : Syllable := ⟨onset, [v], []⟩

@[simp] theorem moraCount_ofVowel (onset : List Segment) (v : Segment) :
    (ofVowel onset v).moraCount = 1 := rfl

end Syllable

/-! ### Yields -/

/-- A *yield* is the string of syllable weights of a prosodic structure, the unparsed input or
    the leaves of a prosodic `Tree`. Unlike a prosodic word, which is a headed constituent, a
    yield has no head and no constituency. -/
abbrev Yield := List Syllable.Weight

namespace Yield

/-- The total mora count of a yield. -/
def moraCount (y : Yield) : Nat := y.sum

end Yield

end Prosody
