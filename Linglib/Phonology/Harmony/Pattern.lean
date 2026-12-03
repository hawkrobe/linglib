/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.Chain
public import Linglib.Core.Computability.Edge

/-!
# Harmony patterns

A harmony pattern consists of a valuation of the segments, a tier, the triggers and the
undergoers on it, and a direction of spreading. A trigger passes its value on to the next segment
of the tier, and an undergoer takes the value of the segment before it. A word is harmonic when
every two adjacent segments of its tier, read in the direction of spreading, are compatible: if
the earlier is a trigger and the later an undergoer, their values are equal.

The familiar roles are the four combinations on the tier together with its complement. A
participating segment is a trigger and an undergoer. An opaque segment is a trigger only, and
imposes its value on what follows. An icy target is an undergoer only, and passes no value on.
A segment on the tier that is neither interrupts agreement, and a segment off the tier is
transparent.

## Main definitions

* `Phonology.Harmony.Pattern`: a valuation, a tier, its triggers and undergoers, and an edge.
* `Phonology.Harmony.Pattern.Harmonic`: the harmonic words of a pattern.

## Main results

* `Phonology.Harmony.Pattern.harmonic_iff_isChain_orient`: a word is harmonic exactly when its
  tier, read from the pattern's edge, is a chain of compatible pairs.
* `Phonology.Harmony.Pattern.harmonic_insert_transparent`: inserting a transparent segment
  changes nothing.

## Implementation notes

The tier, the triggers and the undergoers are sets of segments, so a pattern cannot make a
segment's role depend on its neighbours. Parasitic harmony, in which trigger and target must both
lie in a subclass of the vowels, and the low vowels of Yakut, which block rounding after a high
vowel only, are forbidden-pair grammars with a relation of their own. The value of an opaque
segment is the value it imposes, which need not be its phonetic value. The domain of a harmony,
the choice between root control and a dominant value, and spreading outward from the root in
both directions are not represented.

## References

* [ritter-vanderhulst-2024-themes]
* [aksenova-rawski-graf-heinz-2024]
* [jurgec-2011]
-/

@[expose] public section

namespace Phonology.Harmony

universe u v

variable {α : Type u} {V : Type v}

/-- A harmony pattern over segments `α` with harmonic values in `V` consists of a valuation, a
tier, the triggers and the undergoers, and the edge from which a word is read. -/
structure Pattern (α : Type u) (V : Type v) where
  /-- The harmonic value of a segment, `none` for a segment without one. -/
  value : α → Option V
  /-- The segments on the tier; a segment off it is transparent. -/
  OnTier : α → Prop
  [decOnTier : DecidablePred OnTier]
  /-- The triggers, which pass their value on to the next segment of the tier. -/
  IsTrigger : α → Prop
  [decTrigger : DecidablePred IsTrigger]
  /-- The undergoers, which take the value of the segment before them on the tier. -/
  IsUndergoer : α → Prop
  [decUndergoer : DecidablePred IsUndergoer]
  /-- The edge from which a word is read, so that the value spreads from earlier segments to
  later ones: the left edge when it spreads rightward. -/
  direction : Edge

attribute [instance] Pattern.decOnTier Pattern.decTrigger Pattern.decUndergoer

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
when their values are equal if `a` is a trigger and `b` an undergoer. -/
def Pattern.Compatible (p : Pattern α V) (a b : α) : Prop :=
  p.IsTrigger a → p.IsUndergoer b → p.value a = p.value b

instance [DecidableEq V] (p : Pattern α V) : DecidableRel p.Compatible :=
  fun a b ↦ by unfold Pattern.Compatible; infer_instance

/-- A segment participates when it is both a trigger and an undergoer. -/
def Pattern.Participates (p : Pattern α V) (s : α) : Prop :=
  p.IsTrigger s ∧ p.IsUndergoer s

/-- The pair `a b`, in word order, is licit when its members are compatible read in the direction
of spreading, which is right to left when the word is read from the right edge. -/
def Pattern.Licit (p : Pattern α V) (a b : α) : Prop :=
  match p.direction with
  | .left => p.Compatible a b
  | .right => p.Compatible b a

instance [DecidableEq V] (p : Pattern α V) : DecidableRel p.Licit :=
  fun a b ↦ by unfold Pattern.Licit; split <;> infer_instance

theorem Pattern.licit_eq_compatible {p : Pattern α V} (h : p.direction = .left) :
    p.Licit = p.Compatible := by
  funext a b; simp [Pattern.Licit, h]

theorem Pattern.licit_eq_flip_compatible {p : Pattern α V} (h : p.direction = .right) :
    p.Licit = flip p.Compatible := by
  funext a b; simp [Pattern.Licit, h, flip]

theorem Pattern.licit_iff_of_participates (p : Pattern α V) {a b : α}
    (ha : p.Participates a) (hb : p.Participates b) : p.Licit a b ↔ p.value a = p.value b := by
  unfold Pattern.Licit Pattern.Compatible
  split
  · exact ⟨fun h ↦ h ha.1 hb.2, fun h _ _ ↦ h⟩
  · exact ⟨fun h ↦ (h hb.1 ha.2).symm, fun h _ _ ↦ h.symm⟩

/-- A word is harmonic when every two adjacent segments of its tier form a licit pair. -/
def Pattern.Harmonic (p : Pattern α V) (w : List α) : Prop :=
  (p.tier w).IsChain p.Licit

instance [DecidableEq V] (p : Pattern α V) (w : List α) :
    Decidable (p.Harmonic w) := by
  unfold Pattern.Harmonic; infer_instance

theorem Pattern.harmonic_iff_isChain_orient (p : Pattern α V) (w : List α) :
    p.Harmonic w ↔ (p.tier (p.direction.orient w)).IsChain p.Compatible := by
  rcases h : p.direction with _ | _
  · rw [Pattern.Harmonic, Pattern.licit_eq_compatible h, Edge.orient_left]
  · rw [Pattern.Harmonic, Pattern.licit_eq_flip_compatible h, Edge.orient_right,
      p.tier_reverse, List.isChain_reverse]
    rfl

/-- Inserting a transparent segment does not change whether a word is harmonic. -/
theorem Pattern.harmonic_insert_transparent {p : Pattern α V} {t : α}
    (w₁ w₂ : List α) (ht : ¬ p.OnTier t) :
    p.Harmonic (w₁ ++ t :: w₂) ↔ p.Harmonic (w₁ ++ w₂) := by
  unfold Pattern.Harmonic Pattern.tier
  simp [List.filter_append, ht]

end Phonology.Harmony
