/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.Edge
public import Linglib.Phonology.Subregular.Stringset.Agree

/-!
# Harmony patterns

A harmony pattern assigns to each segment a harmonic value and one of four roles. A participating
segment takes the value of the segment before it and passes its own on. A transparent segment is
skipped. An opaque segment does not take a value and imposes its own on what follows. An icy
target takes a value and passes none on. The tier of a word is the list of its segments that are
not transparent, and a word is harmonic when every two adjacent segments of its tier, read in the
direction of spreading, are compatible: their values are equal, unless the later one is opaque or
the earlier one is an icy target.

The harmonic words of a pattern form a tier-based strictly 2-local language, whose grammar
forbids the incompatible pairs on the tier. That language is strictly piecewise exactly when
compatibility is transitive on the tier. It is so when every segment on the tier participates,
and it is not when an opaque segment can stand between two participating segments of different
values, which is the sense in which strictly piecewise grammars describe harmony without
blocking and tier-based ones describe both.

## Main definitions

* `Phonology.Harmony.Participation`: the four roles.
* `Phonology.Harmony.Pattern`: a valuation, an assignment of roles and a direction.
* `Phonology.Harmony.Pattern.Harmonic`: the harmonic words of a pattern.
* `Phonology.Harmony.Pattern.toTierStrictlyLocalGrammar`: the grammar a pattern presents.

## Main results

* `Phonology.Harmony.Pattern.mem_toTierStrictlyLocalGrammar_language`: the language of the
  grammar is the set of harmonic words.
* `Phonology.Harmony.Pattern.harmonic_insert_transparent`: inserting a transparent segment
  changes nothing.
* `Phonology.Harmony.Pattern.isStrictlyPiecewise_iff`: the harmonic words are strictly piecewise
  exactly when the licit pairs are transitive on the tier.
* `Phonology.Harmony.Pattern.not_isStrictlyPiecewise_of_opaque`: a pattern with an opaque segment
  that agrees with one participating segment and not with another is not strictly piecewise.
* `Phonology.Harmony.Pattern.harmonic_iff_map_project_mem`: when every segment on the tier
  participates with a value, a word is harmonic exactly when the list of its tier values is in
  the agreement language.

## Implementation notes

Roles are assigned to segments, so a pattern cannot make a segment's role depend on its
neighbours. Parasitic harmony, in which trigger and target must both lie in a subclass of the
vowels, and the low vowels of Yakut, which block rounding after a high vowel only, are
forbidden-pair grammars with a relation of their own. An opaque segment imposes a value; a
segment that interrupts agreement without imposing one is not among the roles. The domain of a
harmony, the choice between root control and a dominant value, and spreading outward from the
root in both directions are not represented.

## References

* [ritter-vanderhulst-2024-themes]
* [aksenova-rawski-graf-heinz-2024]
* [jurgec-2011]
-/

@[expose] public section

namespace Phonology.Harmony

universe u v

variable {α : Type u} {V : Type v}

/-- The role of a segment in a harmony. -/
inductive Participation where
  /-- Takes the value of the segment before it and passes its own on. -/
  | participating
  /-- Skipped. -/
  | transparent
  /-- Takes no value and imposes its own on what follows. -/
  | opaque
  /-- Takes a value and passes none on. -/
  | icyTarget
  deriving DecidableEq, Repr

/-- The direction in which the harmonic value spreads. -/
inductive Direction where
  | rightward
  | leftward
  deriving DecidableEq, Repr

/-- The edge from which a word is read so that the value spreads from earlier segments to later
ones. -/
def Direction.scanEdge : Direction → Edge
  | .rightward => .left
  | .leftward => .right

/-- A harmony pattern over segments `α` with harmonic values in `V` consists of a valuation, an
assignment of roles and a direction of spreading. -/
structure Pattern (α : Type u) (V : Type v) where
  /-- The harmonic value of a segment, `none` for a segment without one. For an opaque segment
  it is the value imposed on what follows, which need not be the segment's phonetic value. -/
  value : α → Option V
  /-- The role of a segment. -/
  participation : α → Participation
  /-- The direction of spreading. -/
  direction : Direction

/-- A segment is on the tier unless it is transparent. -/
def Pattern.OnTier (p : Pattern α V) (s : α) : Prop :=
  p.participation s ≠ .transparent

instance (p : Pattern α V) : DecidablePred p.OnTier := fun s ↦ by
  unfold Pattern.OnTier; infer_instance

/-- The tier of a word is the list of its segments on the tier. -/
def Pattern.tier (p : Pattern α V) (w : List α) : List α :=
  w.filter fun s ↦ decide (p.OnTier s)

@[simp] theorem Pattern.tier_nil (p : Pattern α V) : p.tier [] = [] := rfl

theorem Pattern.tier_reverse (p : Pattern α V) (w : List α) :
    p.tier w.reverse = (p.tier w).reverse :=
  List.filter_reverse ..

theorem Pattern.tier_cons_of_onTier (p : Pattern α V) {x : α} (h : p.OnTier x) (w : List α) :
    p.tier (x :: w) = x :: p.tier w :=
  List.filter_cons_of_pos (decide_eq_true h)

theorem Pattern.tier_cons_of_not_onTier (p : Pattern α V) {x : α} (h : ¬ p.OnTier x)
    (w : List α) : p.tier (x :: w) = p.tier w :=
  List.filter_cons_of_neg (decide_eq_true_iff.not.mpr h)

/-- The segment `b` is compatible with the segment `a` before it, in the direction of spreading,
when their values are equal, or `b` is opaque and takes no value, or `a` is an icy target and
passes none on. -/
def Pattern.Compatible (p : Pattern α V) (a b : α) : Prop :=
  p.participation a = .icyTarget ∨ p.participation b = .opaque ∨
    p.value a = p.value b

instance [DecidableEq V] (p : Pattern α V) : DecidableRel p.Compatible :=
  fun a b ↦ by unfold Pattern.Compatible; infer_instance

/-- The pair `a b`, in word order, is licit when its members are compatible read in the direction
of spreading, which is right to left in a leftward pattern. -/
def Pattern.Licit (p : Pattern α V) (a b : α) : Prop :=
  match p.direction.scanEdge with
  | .left => p.Compatible a b
  | .right => p.Compatible b a

instance [DecidableEq V] (p : Pattern α V) : DecidableRel p.Licit :=
  fun a b ↦ by unfold Pattern.Licit; split <;> infer_instance

theorem Pattern.licit_eq_compatible {p : Pattern α V} (h : p.direction.scanEdge = .left) :
    p.Licit = p.Compatible := by
  funext a b; simp [Pattern.Licit, h]

theorem Pattern.licit_eq_flip_compatible {p : Pattern α V} (h : p.direction.scanEdge = .right) :
    p.Licit = flip p.Compatible := by
  funext a b; simp [Pattern.Licit, h, flip]

theorem Pattern.licit_iff_of_participating (p : Pattern α V) {a b : α}
    (ha : p.participation a = .participating) (hb : p.participation b = .participating) :
    p.Licit a b ↔ p.value a = p.value b := by
  unfold Pattern.Licit Pattern.Compatible
  split <;> simp [ha, hb, eq_comm]

/-- A word is harmonic when every two adjacent segments of its tier form a licit pair. -/
def Pattern.Harmonic (p : Pattern α V) (w : List α) : Prop :=
  (p.tier w).IsChain p.Licit

instance [DecidableEq V] (p : Pattern α V) (w : List α) :
    Decidable (p.Harmonic w) := by
  unfold Pattern.Harmonic; infer_instance

theorem Pattern.harmonic_iff_isChain_orient (p : Pattern α V) (w : List α) :
    p.Harmonic w ↔ (p.tier (p.direction.scanEdge.orient w)).IsChain p.Compatible := by
  rcases h : p.direction.scanEdge with _ | _
  · rw [Pattern.Harmonic, Pattern.licit_eq_compatible h, Edge.orient_left]
  · rw [Pattern.Harmonic, Pattern.licit_eq_flip_compatible h, Edge.orient_right,
      p.tier_reverse, List.isChain_reverse]
    rfl

/-- Inserting a transparent segment does not change whether a word is harmonic. -/
theorem Pattern.harmonic_insert_transparent {p : Pattern α V} {t : α}
    (w₁ w₂ : List α) (ht : p.participation t = .transparent) :
    p.Harmonic (w₁ ++ t :: w₂) ↔ p.Harmonic (w₁ ++ w₂) := by
  unfold Pattern.Harmonic Pattern.tier
  simp [List.filter_append, Pattern.OnTier, ht]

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

theorem Pattern.onTier_of_participating {p : Pattern α V} {s : α}
    (h : p.participation s = .participating) : p.OnTier s := by
  simp [Pattern.OnTier, h]

/-- Harmony without blocking is strictly piecewise: when every segment on the tier participates,
agreement of adjacent tier segments is agreement of all of them. -/
theorem Pattern.isStrictlyPiecewise_of_participating (p : Pattern α V)
    (h : ∀ s, p.OnTier s → p.participation s = .participating) :
    (p.toTierStrictlyLocalGrammar.language 2).IsStrictlyPiecewise 2 :=
  (p.isStrictlyPiecewise_iff le_rfl).2 fun a b c ha hb hc hab hbc ↦ by
    rw [p.licit_iff_of_participating (h a ha) (h b hb)] at hab
    rw [p.licit_iff_of_participating (h b hb) (h c hc)] at hbc
    exact (p.licit_iff_of_participating (h a ha) (h c hc)).2 (hab.trans hbc)

/-- Harmony with blocking is not strictly piecewise: an opaque segment `b` whose value agrees
with the participating `c` and not with the participating `a` may stand between them, and
without it the two are incompatible. -/
theorem Pattern.not_isStrictlyPiecewise_of_opaque (p : Pattern α V) {a b c : α}
    (ha : p.participation a = .participating) (hb : p.participation b = .opaque)
    (hc : p.participation c = .participating) (hbc : p.value b = p.value c)
    (hac : p.value a ≠ p.value c) {k : ℕ} (hk : 2 ≤ k) :
    ¬ (p.toTierStrictlyLocalGrammar.language 2).IsStrictlyPiecewise k := fun h ↦ by
  have ht := (p.isStrictlyPiecewise_iff hk).1 h
  have hta := Pattern.onTier_of_participating ha
  have htb : p.OnTier b := by simp [Pattern.OnTier, hb]
  have htc := Pattern.onTier_of_participating hc
  rcases hd : p.direction.scanEdge with _ | _
  · rw [Pattern.licit_eq_compatible hd] at ht
    exact hac ((Pattern.licit_eq_compatible hd ▸ p.licit_iff_of_participating ha hc).1
      (ht a b c hta htb htc (.inr (.inl hb)) (.inr (.inr hbc))))
  · rw [Pattern.licit_eq_flip_compatible hd] at ht
    exact hac ((Pattern.licit_eq_flip_compatible hd ▸ p.licit_iff_of_participating hc ha).1
      (ht c b a htc htb hta (.inr (.inr hbc)) (.inr (.inl hb)))).symm

/-- The tier value of a segment is its harmonic value on the tier and nothing off it. -/
def Pattern.project (p : Pattern α V) (s : α) : Option V :=
  if p.OnTier s then p.value s else none

/-- When every segment on the tier participates with a value, the harmonic words are the inverse
image, under the tier projection, of agreement among the values. -/
theorem Pattern.harmonic_iff_map_project_mem [DecidableEq V] (p : Pattern α V)
    (hp : ∀ s, p.OnTier s → p.participation s = .participating ∧ (p.value s).isSome)
    (w : List α) :
    p.Harmonic w ↔ w.map p.project ∈ (agree (·.isSome)).language 2 := by
  have hproj : ∀ s, p.OnTier s → p.project s = p.value s := fun s hs ↦ ite_eq_left hs
  rw [← p.mem_toTierStrictlyLocalGrammar_language, agree, map_mem_ofForbiddenPairs_language_iff]
  refine Eq.to_iff (congrArg (w ∈ ·) (ofForbiddenPairs_language_congr (fun s ↦ ?_)
    fun s t hs ht ↦ ?_))
  · by_cases hs : p.OnTier s
    · simp [hproj s hs, (hp s hs).2, hs]
    · simp [Pattern.project, hs]
  · simp [p.licit_iff_of_participating (hp s hs).1 (hp t ht).1, hproj s hs, hproj t ht]

end Phonology.Harmony
