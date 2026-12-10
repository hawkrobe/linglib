module

public import Studies.Hawkins1994
public import Linglib.Data.Statistics.Sheehan2017b

/-!
# Sheehan (2017b): The Final-over-Final Condition and Processing

The final-over-final condition bans a head-final phrase over a head-initial one. A head over a
phrase comes in four orders, by the directions of the upper and the lower head. A valuation of the
four orders, such as a processing score or a count of languages, prefers harmony if it values
each consistent order above each disharmonic one, and shows a final-over-final effect if it
values the final-over-initial order below its mirror image, the initial-over-final order.

Hawkins's left-to-right ratio of constituents to words has both properties exactly when the lower
head has a complement, so under Early Immediate Constituents a preference for harmony holds if and
only if the final-over-final effect does. For a complement of $m$ words the ratio separates the two
disharmonic orders by $m / (2 (m + 1))$, which grows with $m$. The plain ratio of constituents to
words is the same for an order and its mirror image: it prefers harmony and shows no
final-over-final effect. The counts of languages, of genera and of families by the positions of
polar question particles and complementizers show the effect without the preference.

## Implementation notes

* The trees of the chapter's examples enter through Hawkins's Mother Node Construction. The
  chapter's English words replace those of Hawkins's examples.
* The chapter's biconditional is about cross-linguistic frequencies. It is stated for the scores;
  the step to frequencies is Hawkins's prediction that orders are as frequent as their scores
  rank them, stated as the consistency of the ranking at a complement length with the counts.
* In the table of particles and complementizers the complementizer is the upper head and the
  particle the lower one, so an initial complementizer over a final particle is the inverse of
  the final-over-final order.
* The preference for harmony is the strict one, over both consistent orders; the chapter
  compares the initial-over-final order with each.
* Sheehan's three chapters of the book are lettered here by title (adverbs, processing, the
  head-final filter).

## TODO

* Cecchetto's account, on which a backward dependency is phrase-bound, and Sheehan's objections
  to it need a model of Agree and selection.
* The articles counterexample prints no counts, and the chapter's table of verb and adposition
  orders is not reproducible from WALS (14 and 41 languages against the printed 12 and 38).
* The linearization parameter set by the parser and the analogy with Onset Maximization are
  prose.

## References

* [sheehan-2017b]
* [hawkins-1994]
* [hawkins-2004]
-/

@[expose] public section

namespace Sheehan2017b

open Hawkins1994 PhraseStructure

/-! ### Examples (6) to (9) -/

section Examples

open PhraseStructure.Tree (node terminal)

/-- (6): *go to school*. -/
def ex6 : PhraseStructure.Tree Cat String :=
  node .V [terminal .V "go", node .P [terminal .P "to", node .N [terminal .N "school"]]]

/-- (7): *school to go*. -/
def ex7 : PhraseStructure.Tree Cat String :=
  node .V [node .P [node .N [terminal .N "school"], terminal .P "to"], terminal .V "go"]

/-- (8): *go the shops to*. -/
def ex8 : PhraseStructure.Tree Cat String :=
  node .V [terminal .V "go",
    node .P [node .N [terminal .Det "the", terminal .N "shops"], terminal .P "to"]]

/-- (9): *to the shops go*. -/
def ex9 : PhraseStructure.Tree Cat String :=
  node .V [node .P [terminal .P "to", node .N [terminal .Det "the", terminal .N "shops"]],
    terminal .V "go"]

/-- (6)–(9), pp. 81–82: the verb phrases of (6) and (7) are consistent and score 100%; (8), the
verb before a postpositional phrase, scores 75%, and (9), a prepositional phrase before the
verb, 42%. -/
theorem ex6_to_ex9 :
    ics ex6 = some (binary .headInitial .headInitial 1) ∧
      ics ex7 = some (binary .headFinal .headFinal 1) ∧
      ics ex8 = some (binary .headInitial .headFinal 2) ∧
      ics ex9 = some (binary .headFinal .headInitial 2) ∧
      leftToRight (binary .headInitial .headInitial 1) = 1 ∧
      leftToRight (binary .headFinal .headFinal 1) = 1 ∧
      leftToRight (binary .headInitial .headFinal 2) = 3 / 4 ∧
      leftToRight (binary .headFinal .headInitial 2) = 5 / 12 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    leftToRight_binary_consistent _ _, leftToRight_binary_consistent _ _, ?_, ?_⟩
  · rw [leftToRight_initial_final]; norm_num
  · rw [leftToRight_final_initial]; norm_num

end Examples

/-! ### Harmony and the final-over-final effect -/

section Valuation

variable {α : Type*} [Preorder α] {v : HeadDirection → HeadDirection → α}

/-- A valuation of the four orders of a head over a phrase, by the directions of the upper and
the lower head, prefers harmony if it values each consistent order above each disharmonic one. -/
def PrefersHarmony (v : HeadDirection → HeadDirection → α) : Prop :=
  ∀ top bottom d, top ≠ bottom → v top bottom < v d d

/-- A valuation of the four orders of a head over a phrase shows a final-over-final effect if it
values the final-over-initial order below the initial-over-final one. -/
def FinalOverFinalEffect (v : HeadDirection → HeadDirection → α) : Prop :=
  v .headFinal .headInitial < v .headInitial .headFinal

instance [DecidableLT α] : Decidable (PrefersHarmony v) :=
  inferInstanceAs (Decidable (∀ top bottom d, top ≠ bottom → v top bottom < v d d))

instance [DecidableLT α] : Decidable (FinalOverFinalEffect v) :=
  inferInstanceAs (Decidable (v .headFinal .headInitial < v .headInitial .headFinal))

-- a valuation blind to the direction of reading shows no effect
theorem not_finalOverFinalEffect_of_swap
    (h : ∀ top bottom, v top.swap bottom.swap = v top bottom) : ¬ FinalOverFinalEffect v :=
  fun hv ↦ lt_irrefl _ (hv.trans_eq (h .headFinal .headInitial))

end Valuation

theorem prefersHarmony_leftToRight_iff {m : ℕ} :
    PrefersHarmony (fun top bottom ↦ leftToRight (binary top bottom m)) ↔ 0 < m := by
  refine ⟨fun h ↦ Nat.pos_of_ne_zero ?_, fun hm top bottom d hne ↦ ?_⟩
  · rintro rfl
    have := h .headInitial .headFinal .headInitial (by decide)
    simp only [binary_zero, lt_self_iff_false] at this
  · have h := leftToRight_binary_lt hm d
    cases top <;> cases bottom
    exacts [absurd rfl hne, h.2.1, h.1.trans h.2.1, absurd rfl hne]

theorem finalOverFinalEffect_leftToRight_iff {m : ℕ} :
    FinalOverFinalEffect (fun top bottom ↦ leftToRight (binary top bottom m)) ↔ 0 < m := by
  refine ⟨fun h ↦ Nat.pos_of_ne_zero ?_, fun hm ↦ (leftToRight_binary_lt hm .headInitial).1⟩
  rintro rfl
  simp only [FinalOverFinalEffect, binary_zero, lt_self_iff_false] at h

/-- (10), p. 83: under Early Immediate Constituents the consistent orders of a head over a phrase
are preferred to the disharmonic ones if and only if the initial-over-final order is preferred to
the final-over-initial one. -/
theorem prefersHarmony_iff_finalOverFinalEffect (m : ℕ) :
    PrefersHarmony (fun top bottom ↦ leftToRight (binary top bottom m)) ↔
      FinalOverFinalEffect (fun top bottom ↦ leftToRight (binary top bottom m)) :=
  prefersHarmony_leftToRight_iff.trans finalOverFinalEffect_leftToRight_iff.symm

theorem leftToRight_sub_leftToRight (m : ℕ) :
    leftToRight (binary .headInitial .headFinal m) -
      leftToRight (binary .headFinal .headInitial m) = m / (2 * (m + 1)) := by
  rw [show binary .headFinal .headInitial m = mirror (binary .headInitial .headFinal m) from rfl,
    binary, phrase, leftToRight_pair_sub_mirror]
  field_simp
  ring

-- pp. 83, 86: the skew grows with the weight of the complement
theorem strictMono_leftToRight_sub :
    StrictMono fun m : ℕ ↦ leftToRight (binary .headInitial .headFinal m) -
      leftToRight (binary .headFinal .headInitial m) := by
  intro a b hab
  simp only [leftToRight_sub_leftToRight]
  have hab : (a : ℚ) < b := by exact_mod_cast hab
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Note 1, p. 352: the plain ratio of constituents to words prefers harmony exactly when the
lower head has a complement, and never shows a final-over-final effect. -/
theorem prefersHarmony_icToWord_iff {m : ℕ} :
    (PrefersHarmony (fun top bottom ↦ icToWord (binary top bottom m)) ↔ 0 < m) ∧
      ¬ FinalOverFinalEffect fun top bottom ↦ icToWord (binary top bottom m) := by
  refine ⟨⟨fun h ↦ Nat.pos_of_ne_zero ?_, fun hm top bottom d hne ↦ ?_⟩,
    not_finalOverFinalEffect_of_swap fun top bottom ↦ by rw [binary_swap, icToWord_mirror]⟩
  · rintro rfl
    have := h .headInitial .headFinal .headInitial (by decide)
    simp only [binary_zero, lt_self_iff_false] at this
  · obtain rfl : bottom = top.swap := by
      cases top <;> cases bottom <;> first | rfl | exact absurd rfl hne
    have hm : (0 : ℚ) < m := by exact_mod_cast hm
    change icToWord _ < icToWord _
    rw [icToWord_binary_swap, icToWord_binary_consistent, div_lt_one (by positivity)]
    linarith

/-! ### Polar question particles and complementizers, Table 5.2 -/

/-- The position a head direction gives a head. -/
def position : HeadDirection → Position
  | .headInitial => .initial
  | .headFinal => .final

/-- The count `f` of Table 5.2 for the complementizer in direction `top` over the particle in
direction `bottom`. -/
def count (f : PolarityComplementizer → ℕ) (top bottom : HeadDirection) : ℕ :=
  f (polarityComplementizer (position bottom) (position top))

/-- Table 5.2, p. 92: counted in languages, in genera and in families, the orders of
complementizer and polar question particle show a final-over-final effect and no preference for
harmony. -/
theorem finalOverFinalEffect_count :
    ∀ f ∈ [PolarityComplementizer.languages, PolarityComplementizer.genera,
        PolarityComplementizer.families],
      FinalOverFinalEffect (count f) ∧ ¬ PrefersHarmony (count f) := by
  decide

-- p. 92: the initial-over-final order has more languages and genera than either consistent order
theorem count_lt_count_initial_final (d : HeadDirection) :
    count PolarityComplementizer.languages d d <
        count PolarityComplementizer.languages .headInitial .headFinal ∧
      count PolarityComplementizer.genera d d <
        count PolarityComplementizer.genera .headInitial .headFinal := by
  cases d <;> decide

/-- Table 5.2, p. 92: Early Immediate Constituents ranks the four orders consistently with their
counts of languages only at a lower head without a complement, where all four orders score
alike. -/
theorem forall_leftToRight_lt_imp_count_le_iff {m : ℕ} :
    (∀ a b c d, leftToRight (binary a b m) < leftToRight (binary c d m) →
        count PolarityComplementizer.languages a b ≤ count PolarityComplementizer.languages c d) ↔
      m = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hm
    have hlt := (leftToRight_binary_lt (Nat.pos_of_ne_zero hm) .headInitial).2.1
    exact absurd (h _ _ _ _ hlt) (by decide)
  · rintro rfl a b c d h
    rw [binary_zero, binary_zero] at h
    exact absurd h (lt_irrefl _)

end Sheehan2017b
