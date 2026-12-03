/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Harmony.Pattern
public import Linglib.Phonology.Subregular.Stringset.Agree

/-!
# The language of a harmony pattern

The harmonic words of a harmony pattern form a tier-based strictly 2-local language, whose
grammar has the pattern's tier and forbids the pairs on it that are not licit. That language is
strictly piecewise exactly when the licit pairs are transitive on the tier. It is so when every
segment on the tier participates, and it is not when a segment that is not an undergoer can stand
between two participating segments of different values, which is the sense in which strictly
piecewise grammars describe harmony without blocking and tier-based ones describe both.

## Main definitions

* `Phonology.Harmony.Pattern.toTierStrictlyLocalGrammar`: the grammar a pattern presents.
* `Phonology.Harmony.Pattern.project`: the tier value of a segment.

## Main results

* `Phonology.Harmony.Pattern.mem_toTierStrictlyLocalGrammar_language`: the language of the
  grammar is the set of harmonic words.
* `Phonology.Harmony.Pattern.isStrictlyPiecewise_iff`: the harmonic words are strictly piecewise
  exactly when the licit pairs are transitive on the tier.
* `Phonology.Harmony.Pattern.not_isStrictlyPiecewise_of_not_isUndergoer`: a pattern with a
  blocker between two participating segments of different values is not strictly piecewise.
* `Phonology.Harmony.Pattern.harmonic_iff_map_project_mem`: when every segment on the tier
  participates with a value, a word is harmonic exactly when the list of its tier values is in
  the agreement language.

## References

* [aksenova-rawski-graf-heinz-2024]
-/

@[expose] public section

namespace Phonology.Harmony

universe u v

variable {α : Type u} {V : Type v}

open Subregular TierStrictlyLocalGrammar

/-- The tier-based strictly 2-local grammar that a pattern presents has the pattern's tier and
forbids the pairs that are not licit. -/
def Pattern.toTierStrictlyLocalGrammar (p : Pattern α V) : TierStrictlyLocalGrammar α :=
  ofForbiddenPairs (¬ p.Licit · ·) p.OnTier

/-- The language of the grammar a pattern presents is the set of its harmonic words. -/
theorem Pattern.mem_toTierStrictlyLocalGrammar_language (p : Pattern α V) (w : List α) :
    w ∈ p.toTierStrictlyLocalGrammar.language 2 ↔ p.Harmonic w := by
  simp only [Pattern.toTierStrictlyLocalGrammar, mem_ofForbiddenPairs_language_iff,
    Pattern.Harmonic, Pattern.tier, not_not]

theorem Pattern.isTierStrictlyLocal (p : Pattern α V) :
    (p.toTierStrictlyLocalGrammar.language 2).IsTierStrictlyLocal 2 :=
  ⟨_, rfl⟩

/-- The harmonic words of a pattern are strictly piecewise exactly when the licit pairs are
transitive on the tier. -/
theorem Pattern.isStrictlyPiecewise_iff (p : Pattern α V) {k : ℕ} (hk : 2 ≤ k) :
    (p.toTierStrictlyLocalGrammar.language 2).IsStrictlyPiecewise k ↔
      ∀ a b c, p.OnTier a → p.OnTier b → p.OnTier c → p.Licit a b → p.Licit b c → p.Licit a c := by
  simpa only [Pattern.toTierStrictlyLocalGrammar, not_not] using
    ofForbiddenPairs_language_isStrictlyPiecewise_iff (R := (¬ p.Licit · ·)) (p := p.OnTier) hk

/-- Harmony without blocking is strictly piecewise: when every segment on the tier participates,
agreement of adjacent tier segments is agreement of all of them. -/
theorem Pattern.isStrictlyPiecewise_of_participates (p : Pattern α V)
    (h : ∀ s, p.OnTier s → p.Participates s) :
    (p.toTierStrictlyLocalGrammar.language 2).IsStrictlyPiecewise 2 :=
  (p.isStrictlyPiecewise_iff le_rfl).2 fun a b c ha hb hc hab hbc ↦ by
    rw [p.licit_iff_of_participates (h a ha) (h b hb)] at hab
    rw [p.licit_iff_of_participates (h b hb) (h c hc)] at hbc
    exact (p.licit_iff_of_participates (h a ha) (h c hc)).2 (hab.trans hbc)

/-- Harmony with blocking is not strictly piecewise: a segment `b` on the tier that is not an
undergoer, and whose value if it is a trigger is that of the participating `c`, may stand between
`c` and a participating `a` of another value, and without it the two are incompatible. -/
theorem Pattern.not_isStrictlyPiecewise_of_not_isUndergoer (p : Pattern α V) {a b c : α}
    (hta : p.OnTier a) (htb : p.OnTier b) (htc : p.OnTier c) (ha : p.Participates a)
    (hb : ¬ p.IsUndergoer b) (hc : p.Participates c)
    (hbc : p.IsTrigger b → p.value b = p.value c) (hac : p.value a ≠ p.value c) {k : ℕ}
    (hk : 2 ≤ k) : ¬ (p.toTierStrictlyLocalGrammar.language 2).IsStrictlyPiecewise k := fun h ↦ by
  have ht := (p.isStrictlyPiecewise_iff hk).1 h
  rcases hd : p.direction with _ | _
  · rw [Pattern.licit_eq_compatible hd] at ht
    exact hac ((Pattern.licit_eq_compatible hd ▸ p.licit_iff_of_participates ha hc).1
      (ht a b c hta htb htc (fun _ hu ↦ absurd hu hb) fun h _ ↦ hbc h))
  · rw [Pattern.licit_eq_flip_compatible hd] at ht
    exact hac ((Pattern.licit_eq_flip_compatible hd ▸ p.licit_iff_of_participates hc ha).1
      (ht c b a htc htb hta (fun h _ ↦ hbc h) fun _ hu ↦ absurd hu hb)).symm

/-- The tier value of a segment is its harmonic value on the tier and nothing off it. -/
def Pattern.project (p : Pattern α V) (s : α) : Option V :=
  if p.OnTier s then p.value s else none

/-- When every segment on the tier participates with a value, the harmonic words are the inverse
image, under the tier projection, of agreement among the values. -/
theorem Pattern.harmonic_iff_map_project_mem [DecidableEq V] (p : Pattern α V)
    (hp : ∀ s, p.OnTier s → p.Participates s ∧ (p.value s).isSome)
    (w : List α) :
    p.Harmonic w ↔ w.map p.project ∈ (agree (·.isSome)).language 2 := by
  have hproj : ∀ s, p.OnTier s → p.project s = p.value s := fun s hs ↦ ite_eq_left hs
  rw [← p.mem_toTierStrictlyLocalGrammar_language, agree, map_mem_ofForbiddenPairs_language_iff]
  refine Eq.to_iff (congrArg (w ∈ ·) (ofForbiddenPairs_language_congr (fun s ↦ ?_)
    fun s t hs ht ↦ ?_))
  · by_cases hs : p.OnTier s
    · simp [hproj s hs, (hp s hs).2, hs]
    · simp [Pattern.project, hs]
  · simp [p.licit_iff_of_participates (hp s hs).1 (hp t ht).1, hproj s hs, hproj t ht]

end Phonology.Harmony
