module

public import Linglib.Languages.Turkish.Phonology
public import Linglib.Phonology.Segmental.Basic
public import Linglib.Phonology.SearchCopy.Basic

/-!
# Bale & Reiss 2018: feature deletion and feature filling

A segment is a consistent set of valued features, and a rule changes a segment by one of two
operations. Deletion subtracts a set of valued features. Insertion unifies the segment with a
set of valued features: the unification of two sets is their union when the union is consistent
and is undefined otherwise, and a segment whose unification with the inserted set is undefined
is mapped to itself. A rule that changes a value, written with an arrow, is the deletion of the
old value followed by the insertion of the new one.

Insertion without a preceding deletion is feature filling. Filling one value into a segment
leaves the segment unchanged when it has either value of the feature, and so a rule that fills a
value into a natural class has the effect of a rule that sets the value on the members of the
class that lack one. A rule therefore need not refer to the absence of a value. Turkish has
root-final /t/ and /d/ that do not alternate and a stop that is [d] in onsets and [t] in codas.
The alternating stop is /D/, with no value for [voice]; every natural class that contains it
contains /t/ and /d/, and filling [+voice] or [−voice] into the three changes /D/ alone.

Vowel harmony is the same operation with the value found by a search: every vowel searches
leftward for the first segment bearing a value for the harmonic feature and is filled with it.
On every string of Turkish segments this rule for [back] computes what the fronting harmony of
the Turkish phonology does, whose targets are the vowels with no value for [back].

## Implementation notes

The operations are stated on one segment; the environment of a rule is not modelled. The
Turkish segments are those of the Turkish phonology, where /D/ has the values that /t/ and /d/
share.

The search stops at the first segment with a value for the feature, whatever the segment. The
Turkish consonants have values for [round], so the rule for [round] is not compared with the
rounding harmony of the Turkish phonology, which searches among the vowels.

## TODO

Rules on strings with their environments and Greek-letter variables are not formalized.

## References

* [bale-reiss-2018]
-/

@[expose] public section

namespace BaleReiss2018

open Phonology Segment

variable {s c : Segment} {f : Feature} {v : Bool}

/-- The matrix with one value. -/
local notation "⟪" f ", " v "⟫" => Segment.setFeature (⊥ : Segment) f v

/-- (470): the unification of two segments is the segment with the values of both, and is
undefined when they are distinct. -/
def unify (s c : Segment) : Option Segment := if Distinct s c then none else some (s.or c)

/-- (475): filling `c` into a segment unifies them, and leaves the segment unchanged when the
unification is undefined. -/
def fill (c s : Segment) : Segment := (unify s c).getD s

theorem unify_eq_some_iff {u : Segment} : unify s c = some u ↔ ¬ Distinct s c ∧ s.or c = u := by
  unfold unify
  split_ifs with h <;> simp [h]

theorem isLUB_of_unify_eq_some {u : Segment} (h : unify s c = some u) :
    IsLUB ({s, c} : Set Segment) u :=
  let ⟨hd, hu⟩ := unify_eq_some_iff.1 h
  hu ▸ isLUB_or hd

theorem fill_of_distinct (h : Distinct s c) : fill c s = s := by simp [fill, unify, h]

theorem fill_of_not_distinct (h : ¬ Distinct s c) : fill c s = s.or c := by
  simp [fill, unify, h]

/-- Filling one value into a segment is the change in which the segment's own values win. -/
theorem fill_setFeature_bot (f : Feature) (v : Bool) (s : Segment) :
    fill ⟪f, v⟫ s = s.or ⟪f, v⟫ := by
  by_cases h : Distinct s ⟪f, v⟫
  · rw [fill_of_distinct h]
    have hs : s f = some (!v) := distinct_setFeature_bot.1 h.symm
    refine ext' fun g ↦ ?_
    obtain rfl | hg := eq_or_ne f g
    · simp [hs]
    · simp [setFeature_apply_of_ne hg]
  · exact fill_of_not_distinct h

theorem fill_setFeature_bot_of_eq_none (h : s f = none) : fill ⟪f, v⟫ s = s.setFeature f v := by
  rw [fill_setFeature_bot]
  refine ext' fun g ↦ ?_
  obtain rfl | hg := eq_or_ne f g
  · simp [h]
  · simp [setFeature_apply_of_ne hg]

theorem fill_setFeature_bot_of_ne_none (h : s f ≠ none) : fill ⟪f, v⟫ s = s := by
  rw [fill_setFeature_bot]
  refine ext' fun g ↦ ?_
  obtain rfl | hg := eq_or_ne f g
  · rcases hs : s f with _ | w
    · exact absurd hs h
    · simp [hs]
  · simp [setFeature_apply_of_ne hg]

theorem fill_setFeature_bot_eq_self_iff : fill ⟪f, v⟫ s = s ↔ s f ≠ none := by
  refine ⟨fun h hs ↦ ?_, fill_setFeature_bot_of_ne_none⟩
  have := congrArg (· f) (fill_setFeature_bot_of_eq_none (v := v) hs ▸ h)
  simp [hs] at this

/-- Deleting one value of a feature and then filling in the other sets the feature to the
other value, as the rule with an arrow does. -/
theorem fill_sdiff_setFeature_bot (f : Feature) (v : Bool) (s : Segment) :
    fill ⟪f, v⟫ (s \ ⟪f, !v⟫) = s.setFeature f v := by
  rw [fill_setFeature_bot]
  refine ext' fun g ↦ ?_
  obtain rfl | hg := eq_or_ne f g
  · rcases hs : s f with _ | w
    · simp [sdiff_apply, hs]
    · obtain rfl | rfl : w = v ∨ w = !v := by cases w <;> cases v <;> simp
      · simp [sdiff_apply, hs]
      · simp [sdiff_apply, hs]
  · have hb (w : Bool) : (⟪f, w⟫ : Segment) g = none := by simp [setFeature_apply_of_ne hg]
    by_cases h : s g = none <;> simp [sdiff_apply, hb, h, setFeature_apply_of_ne hg]

/-- A rule that fills a value into a natural class has the effect of a rule that sets the
value on the members of the class that have no value for the feature. -/
theorem ite_le_fill_setFeature_bot (c s : Segment) (f : Feature) (v : Bool) :
    (if c ≤ s then fill ⟪f, v⟫ s else s) =
      if c ≤ s ∧ s f = none then s.setFeature f v else s := by
  by_cases hc : c ≤ s <;> by_cases hs : s f = none <;>
    simp [hc, hs, fill_setFeature_bot_of_eq_none, fill_setFeature_bot_of_ne_none]

/-! ### Search and copy -/

/-- (532): each segment of the natural class `c` searches leftward for the first segment that
bears a value for `f`, and is filled with that value. -/
def harmony (f : Feature) (c : Segment) : SearchCopy Segment where
  tier s := s f ≠ none
  IsTarget s := c ≤ s
  IsSource _ _ := True
  value s := s f
  write v s := fill ⟪f, v⟫ s
  write_value _ _ _ h := fill_setFeature_bot_of_ne_none (by simp [h])

section Fronting

open Turkish.Phonology Harmony

private abbrev H : SearchCopy Segment := harmony .back ⟪.syllabic, true⟫

private abbrev F : SearchCopy Segment := fronting.searchCopy

private theorem found_H (s : Segment) (q : Option Segment) :
    H.found s q = q.bind (· .back) := by
  cases q <;> simp [SearchCopy.found, harmony]

private theorem found_F (s : Segment) (q : Option Segment) :
    F.found s q = q.bind (· .back) := by
  cases q <;> simp [SearchCopy.found, fronting, System.mk', System.ofFeature, System.searchCopy]

private theorem emit_eq {q q' : Option Segment} (hq : q.bind (· .back) = q'.bind (· .back))
    (s : Segment) : H.emit q s = F.emit q' s := by
  simp only [SearchCopy.emit, SearchCopy.copied, found_H, found_F, hq]
  rcases q'.bind (· .back) with _ | v
  · simp [harmony, fronting, System.mk', System.ofFeature, System.searchCopy]
  · by_cases hs : s .syllabic = some true <;> by_cases hb : s .back = none <;>
      simp [harmony, fronting, System.mk', System.ofFeature, System.searchCopy, hs, hb,
        fill_setFeature_bot_of_eq_none, fill_setFeature_bot_of_ne_none]

private theorem back_emit_F {s : Segment} (hs : s .syllabic = some true) (hb : s .back = none)
    (q : Option Segment) : (F.emit q s) .back = q.bind (· .back) := by
  simp only [SearchCopy.emit, SearchCopy.copied, found_F]
  rcases q.bind (· .back) with _ | v <;>
    simp [fronting, System.mk', System.ofFeature, System.searchCopy, hs, hb]

private theorem bind_step {q q' : Option Segment} (hq : q.bind (· .back) = q'.bind (· .back))
    (s : Segment) :
    (H.toMealy.step q s).bind (· .back) = (F.toMealy.step q' s).bind (· .back) := by
  have hH : H.tier s ↔ s .back ≠ none := Iff.rfl
  have hF : F.tier s ↔ s .back ≠ none ∨ s .syllabic = some true := by
    simp only [fronting, System.mk', System.ofFeature, System.searchCopy]
    tauto
  rw [SearchCopy.toMealy_step, SearchCopy.toMealy_step]
  by_cases hb : s .back = none <;> by_cases hs : s .syllabic = some true
  · rw [ite_eq_right fun h ↦ hH.1 h hb, ite_eq_left (hF.2 (.inr hs))]
    simpa [back_emit_F hs hb] using hq
  · rw [ite_eq_right fun h ↦ hH.1 h hb, ite_eq_right fun h ↦ (hF.1 h).elim (· hb) hs]
    exact hq
  · rw [ite_eq_left (hH.2 hb), ite_eq_left (hF.2 (.inl hb)), emit_eq hq s]
  · rw [ite_eq_left (hH.2 hb), ite_eq_left (hF.2 (.inl hb)), emit_eq hq s]

private theorem runFrom_eq {q q' : Option Segment} (hq : q.bind (· .back) = q'.bind (· .back))
    (w : List Segment) : H.toMealy.runFrom q w = F.toMealy.runFrom q' w := by
  induction w generalizing q q' with
  | nil => rfl
  | cons s w ih =>
    rw [Mealy.runFrom_cons, Mealy.runFrom_cons, SearchCopy.toMealy_output,
      SearchCopy.toMealy_output, emit_eq hq s, ih (bind_step hq s)]

/-- The rule in which every vowel searches for the first segment bearing a value for [back]
and is filled with it computes, on every string, what Turkish fronting harmony does, in which
the vowels with no value for [back] take the value of the vowel or palatal lateral before
them. -/
theorem apply_harmony_back_eq_fronting (w : List Segment) :
    (harmony .back ⟪.syllabic, true⟫).apply w = fronting.searchCopy.apply w := by
  rw [SearchCopy.apply_eq_scan _ rfl, SearchCopy.apply_eq_scan _ rfl]
  exact runFrom_eq rfl w

-- (534)
theorem apply_harmony_back_öçlerin :
    (harmony .back ⟪.syllabic, true⟫).apply [ö, ç, l, A, r, I, n] =
      [ö, ç, l, e, r, I.setFeature .back false, n] := by
  decide

end Fronting

/-! ### Turkish /t/, /d/ and /D/ -/

section Turkish

open Turkish.Phonology

-- (503)
theorem le_t_and_le_d_of_le_D (h : c ≤ D) : c ≤ t ∧ c ≤ d :=
  ⟨h.trans inf_le_left, h.trans inf_le_right⟩

theorem not_distinct_D : ¬ Distinct D t ∧ ¬ Distinct D d ∧ Distinct t d := by decide

/-- (505): filling [+voice] makes /D/ a /d/ and changes neither /d/ nor /t/. -/
theorem fill_voice_true :
    fill ⟪.voice, true⟫ D = d ∧ fill ⟪.voice, true⟫ d = d ∧ fill ⟪.voice, true⟫ t = t := by
  decide

-- (506)
theorem fill_voice_false :
    fill ⟪.voice, false⟫ D = t ∧ fill ⟪.voice, false⟫ t = t ∧ fill ⟪.voice, false⟫ d = d := by
  decide

end Turkish

end BaleReiss2018
