module

public import Studies.Casali1997
public import Linglib.Data.Hiatus.Mkochi2021

/-!
# Mkochi (2021): V2 elision in root-suffix hiatus contexts in Malawian CiTonga

Mkochi reports that Malawian CiTonga, a Bantu language of Malawi, resolves hiatus within the verb
stem by eliding the second vowel. It does so between a verb root that ends in a non-high vowel and
a suffix, where Casali derives the elision from the prominence of the root, and also between two
suffixes and between two enclitics, where neither vowel is in a root. Mkochi argues that Casali's
account does not extend to these junctures, and attributes the pattern instead to the prosodic
stem, within which hiatus is resolved by eliding the second vowel; the paper leaves the formal
statement of that proposal open.

Against Casali's constraints the reports
[divide by the kind of juncture](##exists_mem_optimal_iff_rootSuffix): some ranking elides the
second vowel between a root and a suffix, and none does between two suffixes or two enclitics
whose first vowel begins no morph. Between two suffixes or enclitics the ranking in fact plays no
part, since [every ranking selects the same elisions](##optimal_of_bound_after), read off the
shapes of the two morphs. The first vowel elides where the first morph has more than its vowel,
as between two final-vowel suffixes and between two enclitics, so that the second vowel can elide
[only after a morph of one vowel](##exists_mem_optimal_second_iff_length_eq_one).
That is the shape of the applicative before a final vowel once its liquid has deleted, where both
morphs are a single vowel: the two elisions then violate the same constraints, and no ranking
chooses between them. Read instead on its underlying form *el*, with the liquid deleted by both
candidates, the applicative [loses its own vowel under every ranking](##optimal_marksWithLiquid),
the opposite of the reported elision of the final vowel.

## Implementation notes

* A juncture is a form segmented into morphs as they stand where the vowels meet. Before a final
  vowel the hiatus arises once the liquid of the applicative *el* has deleted, and the applicative
  is read as the vowel that remains, as the paper's intermediate forms segment it.
  `marksWithLiquid` reads the same juncture on the underlying form, where the applicative is a
  vowel and a liquid and each candidate deletes the liquid with one of the two vowels.
* The rows record the junctures by the kinds of Casali's survey, at which the first vowel begins
  no morph, so the applicative before a final vowel is of none of them.
* A root that ends in a high vowel resolves the hiatus by turning that vowel into a glide, a
  repair the substrate does not define.

## TODO

* The paper's forms are not rows. PHOIBLE has no inventory of Malawian CiTonga from which to
  transcribe them, so the contexts of the examples are given by their shapes alone.

## References

* [mkochi-2021]
* [casali-1997]
-/

public section

namespace Mkochi2021

open Casali1997 Phonology OptimalityTheory Morphology
open Data.Hiatus (ElidedVowel)

/-- Some ranking of Casali's constraints elides the vowel a row reports exactly at the junctures
between a root and a suffix, and none does between two suffixes or two enclitics. -/
theorem exists_mem_optimal_iff_rootSuffix :
    ∀ row ∈ Data.Hiatus.Mkochi2021.rows, ∀ (ms : Segmentation Segment) (i : ℕ),
      IsOfKind ms i row.juncture → ((∃ r, row.elided ∈ optimal ms i r) ↔
        row.juncture = .rootSuffix) := by
  have key : ∀ row ∈ Data.Hiatus.Mkochi2021.rows, (row.elided = .first ∨
      (kinds row.juncture).1 = .root ∧ (kinds row.juncture).2 ≠ .root) ↔
        row.juncture = .rootSuffix := by
    decide
  exact fun row hrow _ _ hc ↦ (exists_mem_optimal_iff_of_isOfKind hc).trans (key row hrow)

/-! ### Between two suffixes or enclitics -/

variable {ms : Segmentation Segment} {i : ℕ} {m₀ m₁ m₂ : Morph.Kind × List Segment}
  {a a' : Morph.Attachment}

/-- Between two suffixes or enclitics that follow another morph, every ranking of Casali's
constraints selects the same elisions. The first vowel elides where the first morph has more than
its vowel, the second where the first morph is a single vowel and the second morph is not, and
both where each morph is a single vowel. -/
theorem optimal_of_bound_after (h₀ : ms[i]? = some m₀) (h₁ : ms[i + 1]? = some m₁)
    (h₂ : ms[i + 1 + 1]? = some m₂) (hne₁ : m₁.2 ≠ []) (hne₂ : m₂.2 ≠ [])
    (hl : m₁.1 = .bound .after a) (hr : m₂.1 = .bound .after a')
    (r : Ranking (Option Prominence)) :
    optimal ms (i + 1) r =
      if m₁.2.length = 1 then if m₂.2.length = 1 then {.first, .second} else {.second}
      else {.first} := by
  have hj : ms.JoinedAt .clitic (i + 1) :=
    (Segmentation.joinedAt_succ_of_getElem? h₀ h₁).2
      (.inr ⟨.after, by decide, a, a.le_clitic, hl⟩)
  split_ifs with k₁ k₂
  · simp [optimal_eq_pair_iff, Set.Subset.antisymm_iff,
      violations_first_subset_second_iff h₁ h₂ hne₁ hne₂,
      violations_second_subset_first_iff h₁ h₂ hne₁ hne₂, k₁, k₂, hl, hr, hj, Morph.Kind.JoinsAt]
  · refine optimal_eq_singleton_of_ssubset (e' := .first) (by decide) ?_ r
    simp [Set.ssubset_def, violations_first_subset_second_iff h₁ h₂ hne₁ hne₂,
      violations_second_subset_first_iff h₁ h₂ hne₁ hne₂, k₁, k₂, hl, hr, hj, Morph.Kind.JoinsAt]
  · refine optimal_eq_singleton_of_ssubset (e' := .second) (by decide) ?_ r
    simp [Set.ssubset_def, violations_first_subset_second_iff h₁ h₂ hne₁ hne₂,
      violations_second_subset_first_iff h₁ h₂ hne₁ hne₂, k₁, hl]

/-- Between two suffixes or enclitics some ranking of Casali's constraints elides the second
vowel exactly when the first morph is a single vowel. -/
theorem exists_mem_optimal_second_iff_length_eq_one (h₁ : ms[i]? = some m₁)
    (h₂ : ms[i + 1]? = some m₂) (hne₁ : m₁.2 ≠ []) (hne₂ : m₂.2 ≠ [])
    (hl : m₁.1 = .bound .after a) (hr : m₂.1 = .bound .after a') :
    (∃ r, .second ∈ optimal ms i r) ↔ m₁.2.length = 1 := by
  by_cases h : m₁.2.length = 1 <;>
    simp [exists_mem_optimal_iff, forall_elidedVowel,
      violations_first_subset_second_iff h₁ h₂ hne₁ hne₂,
      violations_second_subset_first_iff h₁ h₂ hne₁ hne₂, hl, hr, h, Morph.Kind.JoinsAt]

/-- Two final-vowel suffixes after a root, as in (10): the first is a vowel, a consonant and a
vowel, and its last vowel elides under every ranking. -/
example (r : Ranking (Option Prominence)) :
    optimal [(.root, [C, V]), (.bound .after .affix, [V, C, V]), (.bound .after .affix, [V])] 1 r =
      {.first} :=
  (optimal_of_bound_after (i := 0) (m₁ := (_, [V, C, V])) (m₂ := (_, [V])) (a := .affix)
    (a' := .affix) rfl rfl rfl (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl rfl r).trans
    (by simp)

/-- The vowel of the applicative before a final vowel after a root, as in (11): each morph is a
single vowel, and both elisions are optimal under every ranking. -/
example (r : Ranking (Option Prominence)) :
    optimal [(.root, [C, V]), (.bound .after .affix, [V]), (.bound .after .affix, [V])] 1 r =
      {.first, .second} :=
  (optimal_of_bound_after (i := 0) (m₁ := (_, [V])) (m₂ := (_, [V])) (a := .affix)
    (a' := .affix) rfl rfl rfl (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl rfl r).trans
    (by simp)

/-! ### The applicative on its underlying form -/

/-- Casali's constraints on the two candidates for the applicative before a final vowel as in
(11), each of which deletes the liquid that ends the `i`th morph together with one of the vowels
on either side of it: the vowel that begins that morph, or the vowel of the next. -/
def marksWithLiquid (ms : Segmentation Segment) (i : ℕ) : ElidedVowel → Option Prominence → ℕ :=
  positionalMax (protects ms) fun e ↦
    {match e with | .first => ms.start i | .second => ms.start (i + 1)} ∪ {ms.last i}

/-- Where the applicative is a vowel and a liquid, after another morph and before a final vowel,
every ranking of Casali's constraints deletes the vowel of the applicative with the liquid, and
none the final vowel that (11) reports. The applicative's vowel begins a morph of two segments,
and the final vowel is the whole of its morph. -/
theorem optimal_marksWithLiquid (h₀ : ms[i]? = some m₀) (h₁ : ms[i + 1]? = some m₁)
    (h₂ : ms[i + 1 + 1]? = some m₂) (hlen₁ : m₁.2.length = 2) (hlen₂ : m₂.2.length = 1)
    (hl : m₁.1 = .bound .after a) (hr : m₂.1 = .bound .after a')
    (r : Ranking (Option Prominence)) :
    r.optimal (marksWithLiquid ms (i + 1)) {.first, .second} = {.first} := by
  have hne₁ : m₁.2 ≠ [] := by rintro h; simp [h] at hlen₁
  have hne₂ : m₂.2 ≠ [] := by rintro h; simp [h] at hlen₂
  have hlast : ms.last (i + 1) = ms.start (i + 1) + 1 := by
    rw [Segmentation.last, ms.start_succ h₁, hlen₁]; rfl
  have hstart : ms.start (i + 1 + 1) = ms.start (i + 1) + 2 := by
    rw [ms.start_succ h₁, hlen₁]
  have hj : ms.JoinedAt .clitic (i + 1) :=
    (Segmentation.joinedAt_succ_of_getElem? h₀ h₁).2
      (.inr ⟨.after, by decide, a, a.le_clitic, hl⟩)
  have hj' : ms.JoinedAt .clitic (i + 1 + 1) :=
    (Segmentation.joinedAt_succ_of_getElem? h₁ h₂).2
      (.inr ⟨.after, by decide, a', a'.le_clitic, hr⟩)
  refine (optimal_positionalMax_union (P := protects ms) (D := {ms.last (i + 1)})
    (del := fun e : ElidedVowel ↦
      {match e with | .first => ms.start (i + 1) | .second => ms.start (i + 1 + 1)})
    (by rintro (_ | _) - <;> simp [hlast, hstart]) r).trans ?_
  refine optimal_eq_singleton_positionalMax_of_ssubset (P := protects ms) (c := ElidedVowel.first)
    (d := ElidedVowel.second) (k := ms.start (i + 1)) (k' := ms.start (i + 1 + 1)) rfl rfl rfl ?_ r
  rw [Set.ssubset_def]
  simp [Set.subset_def, Option.forall, Prominence.forall, protects,
    Segmentation.inRoot_start h₁ hne₁, Segmentation.beginsMorph_start h₁ hne₁,
    Segmentation.isSole_start h₁ hne₁, Segmentation.beginsWordAt_start h₁ hne₁,
    Segmentation.inRoot_start h₂ hne₂, Segmentation.beginsMorph_start h₂ hne₂,
    Segmentation.isSole_start h₂ hne₂, Segmentation.beginsWordAt_start h₂ hne₂,
    hlen₁, hlen₂, hl, hr, hj, hj']

/-- The underlying form of (11), a root, the applicative as a vowel and a liquid, and a final
vowel: the applicative's vowel is deleted under every ranking. -/
example (r : Ranking (Option Prominence)) :
    r.optimal (marksWithLiquid
      [(.root, [C, V, C]), (.bound .after .affix, [V, C]), (.bound .after .affix, [V])] 1)
      {.first, .second} = {.first} :=
  optimal_marksWithLiquid (i := 0) (m₁ := (_, [V, C])) (m₂ := (_, [V])) (a := .affix)
    (a' := .affix) rfl rfl rfl rfl rfl rfl rfl r

end Mkochi2021
