module

public import Linglib.Phonology.Hiatus
public import Linglib.Morphology.Morph.Segmentation
public import Linglib.Phonology.OptimalityTheory.PositionalFaithfulness
public import Linglib.Data.Hiatus.Casali1997

/-!
# Casali (1997): Vowel Elision in Hiatus Contexts: Which Vowel Goes?

Casali observes that elision of the first of two vowels in hiatus is possible everywhere, while
elision of the second is found only where a lexical word or root precedes a function word or
suffix. He derives this from MAX constraints that protect segments in prominent positions: the
beginning of a word, a lexical word or root, the beginning of a morpheme, and a morpheme of one
segment. An elision deletes one vowel, so it violates the constraints that protect the position of
that vowel, and an elision can be optimal exactly when the constraints it violates are not a
proper superset of those the other elision violates.

## Main definitions

* `Prominence`: the four prominent positions.
* `marks`: Casali's constraints, MAX restricted to each prominent position and general MAX, on the
  two elisions.
* `violations`: the constraints an elision violates, a row of the paper's table of violations.
* `optimal`: the optimal elisions under a ranking.

## Implementation notes

* The constraints are indexed by `Option Prominence`: `some p` is MAX restricted to the position
  `p`, and `none` is general MAX (`marks_none`). Every elision violates general MAX once, so it
  never decides between them, and the universal ranking of the positional constraints above it
  is not imposed.
* A juncture is a form segmented into morphs and the index `i` of the first of the two morphs
  that meet. The first elision deletes the last position of that morph and the second the first
  position of the next.
* The prominent positions are classes of positions of the segmented form. A segment is lexical
  when its morph is a root, so affixes, clitics and free function words are not lexical. A word
  is a host with its affixes and clitics.
* At a juncture between two words the form is segmented into its words by
  `Segmentation.wordsAt`, in which a lexical word is a root throughout. The morphs inside a word
  then play no part, as the paper assumes for elision between words. On the morphs of `okpe` the
  constraints tie, and on its words they decide.
* A position that begins a word begins a morph, so the second vowel violates the
  morpheme-initial constraint at a word boundary too. The paper's table of violations lists that
  constraint within words only.
* No theorem uses that the two segments are vowels: the constraints compare the positions of two
  adjacent segments of different morphs.
* `schematic k` is the paper's schematic juncture `/CV₁ + V₂C/` at the survey's kind `k`, with
  `C` and `V` the natural classes [+consonantal] and [+syllabic, −consonantal]; it witnesses that
  every kind of juncture has a form.

## References

* [casali-1997]
* [mccarthy-prince-1995]
-/

@[expose] public section

namespace Casali1997

open Phonology OptimalityTheory Morphology
open Data.Hiatus (ElidedVowel)

/-- A prominent position, whose segments a faithfulness constraint protects from deletion. -/
inductive Prominence where
  /-- The beginning of a word. -/
  | wordInitial
  /-- A lexical word or a root. -/
  | lexical
  /-- The beginning of a morpheme. -/
  | morphemeInitial
  /-- A morpheme of one segment. -/
  | soleSegment
  deriving DecidableEq, Fintype, Repr

theorem Prominence.forall {P : Prominence → Prop} :
    (∀ p, P p) ↔ P .wordInitial ∧ P .lexical ∧ P .morphemeInitial ∧ P .soleSegment :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, by rintro ⟨h₁, h₂, h₃, h₄⟩ (_ | _ | _ | _) <;> assumption⟩

variable (ms : Segmentation Segment) (i : ℕ)

/-- `position ms i e` is the position of the vowel that `e` elides where the `i`th morph of `ms`
meets the next: the last position of the one or the first of the other. -/
def position : ElidedVowel → ℕ
  | .first => ms.last i
  | .second => ms.start (i + 1)

/-- `protects ms c k` holds when the constraint `c` protects position `k`. General MAX (`none`)
protects every position, and MAX restricted to a prominent position (`some p`) the positions that
lie in it: those that begin a word, lie in a root, begin a morph, or are the whole of a morph. -/
def protects : Option Prominence → ℕ → Prop
  | none, _ => True
  | some .wordInitial, k => ms.BeginsWordAt .clitic k
  | some .lexical, k => ms.InRoot k
  | some .morphemeInitial, k => ms.BeginsMorph k
  | some .soleSegment, k => ms.IsSole k

instance (c : Option Prominence) : DecidablePred (protects ms c) := fun _ ↦ by
  rcases c with _ | _ | _ | _ | _ <;> unfold protects <;> infer_instance

/-- Casali's constraints on the two elisions, each of which deletes the position of the elided
vowel. -/
def marks : ElidedVowel → Option Prominence → ℕ :=
  positionalMax (protects ms) fun e ↦ {position ms i e}

theorem marks_eq_maxViolAt (c : Option Prominence) (e : ElidedVowel)
    (h : position ms i e < ms.form.length) :
    marks ms i e c =
      (Correspondence.Coindexation.eraseIdx ms.form ⟨_, h⟩).maxViolAt (protects ms c) .lhs .rhs :=
  Constraint.maxAt_singleton_eq_maxViolAt _ ⟨position ms i e, h⟩

theorem marks_none (e : ElidedVowel) (h : position ms i e < ms.form.length) :
    marks ms i e none = (Correspondence.Coindexation.eraseIdx ms.form ⟨_, h⟩).maxViol .lhs .rhs :=
  (marks_eq_maxViolAt ms i none e h).trans (Correspondence.Coindexation.maxViolAt_true _ _ _)

/-- `violations ms i e` is the set of constraints that the elision `e` violates, those protecting
the position of the elided vowel. It is a row of the paper's table of violations. -/
def violations (e : ElidedVowel) : Set (Option Prominence) :=
  {c | protects ms c (position ms i e)}

/-- The optimal elisions under the ranking `r`. -/
abbrev optimal (r : Ranking (Option Prominence)) : Finset ElidedVowel :=
  r.optimal (marks ms i) {.first, .second}

variable {ms i}

@[simp] theorem none_mem_violations (e : ElidedVowel) : none ∈ violations ms i e := trivial

/-! ### Which vowel elides -/

private theorem card_option_prominence : Fintype.card (Option Prominence) = 5 := rfl

private theorem candidates_eq_pair {e e' : ElidedVowel} (hne : e ≠ e') :
    ({.first, .second} : Finset ElidedVowel) = {e, e'} := by
  cases e <;> cases e' <;> first | exact absurd rfl hne | decide

theorem forall_elidedVowel {p : ElidedVowel → Prop} : (∀ e, p e) ↔ p .first ∧ p .second :=
  ⟨fun h ↦ ⟨h _, h _⟩, by rintro ⟨h₁, h₂⟩ (_ | _) <;> assumption⟩

/-- An elision is optimal under some ranking exactly when the constraints it violates are minimal:
if they include those the other elision violates, the two violate the same constraints. -/
theorem exists_mem_optimal_iff {e : ElidedVowel} :
    (∃ r, e ∈ optimal ms i r) ↔
      ∀ e', violations ms i e' ⊆ violations ms i e → violations ms i e ⊆ violations ms i e' :=
  (exists_mem_optimal_positionalMax_iff card_option_prominence).trans
    ⟨fun h e' ↦ h.2 (by cases e' <;> simp), fun h ↦ ⟨by cases e <;> simp, fun e' _ ↦ h e'⟩⟩

theorem exists_optimal_eq_singleton_iff {e e' : ElidedVowel} (hne : e ≠ e') :
    (∃ r, optimal ms i r = {e}) ↔ ¬ violations ms i e' ⊆ violations ms i e :=
  exists_optimal_eq_singleton_positionalMax_iff card_option_prominence (candidates_eq_pair hne)
    hne rfl rfl

theorem optimal_eq_singleton_iff {e e' : ElidedVowel} (hne : e ≠ e') (r) :
    optimal ms i r = {e} ↔ ∃ c ∈ violations ms i e', c ∉ violations ms i e ∧
      ∀ d ∈ violations ms i e, d ∉ violations ms i e' → r.Dominates c d :=
  optimal_eq_singleton_positionalMax_iff (candidates_eq_pair hne) hne rfl rfl r

theorem optimal_eq_singleton_of_ssubset {e e' : ElidedVowel} (hne : e ≠ e')
    (h : violations ms i e ⊂ violations ms i e') (r : Ranking (Option Prominence)) :
    optimal ms i r = {e} :=
  optimal_eq_singleton_positionalMax_of_ssubset (candidates_eq_pair hne) rfl rfl h r

theorem optimal_eq_pair_iff (r : Ranking (Option Prominence)) :
    optimal ms i r = {.first, .second} ↔ violations ms i .first = violations ms i .second :=
  optimal_eq_pair_positionalMax_iff (c := .first) (d := .second) (P := protects ms)
    (del := fun e ↦ {position ms i e}) rfl rfl rfl r

theorem optimal_eq_singleton_of_forall_dominates {e e' : ElidedVowel} (hne : e ≠ e')
    {r : Ranking (Option Prominence)} {c : Option Prominence} (hc : c ∉ violations ms i e)
    (hc' : c ∈ violations ms i e') (hr : ∀ d, d ≠ c → r.Dominates c d) :
    optimal ms i r = {e} :=
  (optimal_eq_singleton_iff hne r).2 ⟨c, hc', hc, fun d hd _ ↦ hr d fun h ↦ hc (h ▸ hd)⟩

/-! ### Two morphs that meet

Throughout, `m₁` is the `i`th morph and `m₂` the next, and neither is empty. -/

section Juncture

variable {m₁ m₂ : Morph.Kind × List Segment} (h₁ : ms[i]? = some m₁) (h₂ : ms[i + 1]? = some m₂)
  (hne₁ : m₁.2 ≠ []) (hne₂ : m₂.2 ≠ [])
include h₁ h₂ hne₁ hne₂

omit h₂ hne₂ in
theorem some_mem_violations_first {p : Prominence} :
    some p ∈ violations ms i .first ↔ match p with
      | .wordInitial => m₁.2.length = 1 ∧ ¬ ms.JoinedAt .clitic i
      | .lexical => m₁.1 = .root
      | .morphemeInitial | .soleSegment => m₁.2.length = 1 := by
  cases p <;> simp [violations, protects, position, Segmentation.inRoot_last h₁ hne₁,
    Segmentation.beginsMorph_last h₁ hne₁, Segmentation.isSole_last h₁ hne₁,
    Segmentation.beginsWordAt_last h₁ hne₁]

omit hne₁ in
theorem some_mem_violations_second {p : Prominence} :
    some p ∈ violations ms i .second ↔ match p with
      | .wordInitial => ¬ m₁.1.JoinsAt .clitic m₂.1
      | .lexical => m₂.1 = .root
      | .morphemeInitial => True
      | .soleSegment => m₂.2.length = 1 := by
  cases p <;> simp [violations, protects, position, Segmentation.inRoot_start h₂ hne₂,
    Segmentation.beginsMorph_start h₂ hne₂, Segmentation.isSole_start h₂ hne₂,
    Segmentation.beginsWordAt_start h₂ hne₂, Segmentation.joinedAt_succ_of_getElem? h₁ h₂]

theorem violations_first_subset_second_iff :
    violations ms i .first ⊆ violations ms i .second ↔
      (m₁.1 = .root → m₂.1 = .root) ∧ (m₁.2.length = 1 → m₂.2.length = 1 ∧
        (¬ ms.JoinedAt .clitic i → ¬ m₁.1.JoinsAt .clitic m₂.1)) := by
  simp only [Set.subset_def, Option.forall, Prominence.forall, none_mem_violations,
    some_mem_violations_first h₁ hne₁, some_mem_violations_second h₁ h₂ hne₂]
  tauto

theorem violations_second_subset_first_iff :
    violations ms i .second ⊆ violations ms i .first ↔
      m₁.2.length = 1 ∧ (m₂.1 = .root → m₁.1 = .root) ∧
        (¬ m₁.1.JoinsAt .clitic m₂.1 → ¬ ms.JoinedAt .clitic i) := by
  simp only [Set.subset_def, Option.forall, Prominence.forall, none_mem_violations,
    some_mem_violations_first h₁ hne₁, some_mem_violations_second h₁ h₂ hne₂]
  tauto

theorem exists_optimal_eq_first (h : m₁.2.length ≠ 1) : ∃ r, optimal ms i r = {.first} :=
  (exists_optimal_eq_singleton_iff (e' := .second) (by decide)).2 fun hs ↦ by
    simpa [h, some_mem_violations_first h₁ hne₁] using
      hs ((some_mem_violations_second h₁ h₂ hne₂ (p := .morphemeInitial)).2 trivial)

/-- Where the first vowel begins no morph, the second vowel elides under some ranking exactly
when the first morph is a root and the second is not. This covers the boundary between two
lexical words, between a lexical and a function word in either order, between a prefix of more
than one segment and a root, between a root and a suffix, and between two affixes or clitics. -/
theorem exists_mem_optimal_second_iff (h : m₁.2.length ≠ 1) :
    (∃ r, .second ∈ optimal ms i r) ↔ m₁.1 = .root ∧ m₂.1 ≠ .root := by
  simp [exists_mem_optimal_iff, forall_elidedVowel,
    violations_first_subset_second_iff h₁ h₂ hne₁ hne₂,
    violations_second_subset_first_iff h₁ h₂ hne₁ hne₂, h]

-- (15), (16)
theorem exists_optimal_eq_of_vowelPrefix (h : m₁.2.length = 1) (hs : m₂.2.length ≠ 1)
    (hl : m₁.1 ≠ .root) (hr : m₂.1 = .root) (e : ElidedVowel) :
    ∃ r, optimal ms i r = {e} := by
  cases e
  · refine (exists_optimal_eq_singleton_iff (e' := .second) (by decide)).2 fun hsub ↦ ?_
    simpa [hl, some_mem_violations_first h₁ hne₁] using
      hsub ((some_mem_violations_second h₁ h₂ hne₂ (p := .lexical)).2 hr)
  · refine (exists_optimal_eq_singleton_iff (e' := .first) (by decide)).2 fun hsub ↦ ?_
    simpa [hs, some_mem_violations_second h₁ h₂ hne₂] using
      hsub ((some_mem_violations_first h₁ hne₁ (p := .soleSegment)).2 h)

-- (30), (46)
theorem optimal_eq_first_iff_of_vowel_lexical (h : m₁.2.length = 1) (hs : m₂.2.length ≠ 1)
    (hl : m₁.1 ≠ .root) (hr : m₂.1 = .root) (hw : ¬ ms.JoinedAt .clitic i)
    (hw' : ¬ m₁.1.JoinsAt .clitic m₂.1) (r : Ranking (Option Prominence)) :
    optimal ms i r = {.first} ↔ r.Dominates (some .lexical) (some .soleSegment) := by
  have hf := fun p ↦ some_mem_violations_first h₁ hne₁ (p := p)
  have hsnd := fun p ↦ some_mem_violations_second h₁ h₂ hne₂ (p := p)
  rw [optimal_eq_singleton_iff (e' := .second) (by decide)]
  constructor
  · rintro ⟨c, hc, hc', hd⟩
    obtain rfl : c = some .lexical := by
      rcases c with _ | _ | _ | _ | _ <;> simp_all
    exact hd (some .soleSegment) ((hf _).2 h) (by simpa [hsnd] using hs)
  · exact fun hd ↦ ⟨some .lexical, (hsnd _).2 hr, by simpa [hf] using hl, by
      simp_all [Option.forall, Prominence.forall]⟩

-- (19), (20)
theorem soleSegment_over_lexical {r : Ranking (Option Prominence)}
    (hd₁ : r.Dominates (some .soleSegment) (some .lexical))
    (hd₂ : r.Dominates (some .lexical) (some .morphemeInitial)) (h : m₁.2.length ≠ 1)
    (hl : m₁.1 = .root) (hr : m₂.1 = .bound .after .affix) :
    optimal ms i r = {if m₂.2.length = 1 then .first else .second} := by
  have hf := fun p ↦ some_mem_violations_first h₁ hne₁ (p := p)
  have hsnd := fun p ↦ some_mem_violations_second h₁ h₂ hne₂ (p := p)
  split_ifs with hsuf
  · refine (optimal_eq_singleton_iff (e' := .second) (by decide) r).2
      ⟨some .soleSegment, (hsnd _).2 hsuf, by simpa [hf] using h, ?_⟩
    simp_all [Option.forall, Prominence.forall]
  · refine (optimal_eq_singleton_iff (e' := .first) (by decide) r).2
      ⟨some .lexical, (hf _).2 hl, by simp [hsnd, hr], ?_⟩
    simp_all [Option.forall, Prominence.forall, Morph.Kind.JoinsAt]

end Juncture

/-! ### The kinds of juncture of the survey -/

/-- The kinds of the two morphs at a kind of juncture of the survey. A lexical word is a root,
and a function word is free and not a root. -/
def kinds : Data.Hiatus.JunctureKind → Morph.Kind × Morph.Kind
  | .lexicalLexical => (.root, .root)
  | .lexicalFunction => (.root, .free)
  | .prefixRoot => (.bound .before .affix, .root)
  | .rootSuffix => (.root, .bound .after .affix)
  | .suffixSuffix => (.bound .after .affix, .bound .after .affix)
  | .cliticClitic => (.bound .after .clitic, .bound .after .clitic)

/-- `IsOfKind ms i k` holds when the `i`th morph of `ms` and the next meet at a juncture of the
survey's kind `k` at which the first vowel begins no morph. -/
structure IsOfKind (ms : Segmentation Segment) (i : ℕ) (k : Data.Hiatus.JunctureKind) :
    Prop where
  left : ∃ f, ms[i]? = some ((kinds k).1, f) ∧ 2 ≤ f.length
  right : ∃ f, ms[i + 1]? = some ((kinds k).2, f) ∧ f ≠ []

/-- The paper's schematic consonant, the natural class [+consonantal]. -/
def C : Segment := [+consonantal]

/-- The paper's schematic vowel, the natural class [+syllabic, −consonantal]. -/
def V : Segment := [+syllabic, −consonantal]

/-- The paper's schematic juncture `/CV₁ + V₂C/` at the survey's kind `k`. -/
def schematic (k : Data.Hiatus.JunctureKind) : Segmentation Segment :=
  [((kinds k).1, [C, V]), ((kinds k).2, [V, C])]

theorem isOfKind_schematic (k : Data.Hiatus.JunctureKind) : IsOfKind (schematic k) 0 k :=
  ⟨⟨_, rfl, le_rfl⟩, ⟨_, rfl, List.cons_ne_nil _ _⟩⟩

theorem at_schematic (k : Data.Hiatus.JunctureKind) :
    Hiatus.At (schematic k).form (position (schematic k) 0 .first) := by
  cases k <;> decide

theorem exists_mem_optimal_iff_of_isOfKind {k : Data.Hiatus.JunctureKind} (hc : IsOfKind ms i k)
    {e : ElidedVowel} : (∃ r, e ∈ optimal ms i r) ↔
      e = .first ∨ (kinds k).1 = .root ∧ (kinds k).2 ≠ .root := by
  obtain ⟨⟨f₁, h₁, hf₁⟩, ⟨f₂, h₂, hf₂⟩⟩ := hc
  have hne₁ : f₁ ≠ [] := by rintro rfl; simp at hf₁
  have hlen : f₁.length ≠ 1 := by omega
  cases e
  · obtain ⟨r, hr⟩ := exists_optimal_eq_first h₁ h₂ hne₁ hf₂ hlen
    exact iff_of_true ⟨r, hr ▸ Finset.mem_singleton_self _⟩ (.inl rfl)
  · rw [exists_mem_optimal_second_iff h₁ h₂ hne₁ hf₂ hlen]
    simp

-- (10), (12)
theorem schematic_second :
    (¬ ∃ r, .second ∈ optimal (schematic .lexicalLexical) 0 r) ∧
      ∃ r, .second ∈ optimal (schematic .lexicalFunction) 0 r := by
  simp only [exists_mem_optimal_iff_of_isOfKind (isOfKind_schematic _)]
  decide

theorem lexical_on_top {r : Ranking (Option Prominence)}
    (hr : ∀ d, d ≠ some .lexical → r.Dominates (some .lexical) d)
    {ms' : Segmentation Segment} {i' : ℕ}
    (hc : IsOfKind ms i .prefixRoot) (hc' : IsOfKind ms' i' .rootSuffix) :
    optimal ms i r = {.first} ∧ optimal ms' i' r = {.second} := by
  obtain ⟨⟨f₁, h₁, hf₁⟩, ⟨f₂, h₂, hf₂⟩⟩ := hc
  obtain ⟨⟨g₁, k₁, hg₁⟩, ⟨g₂, k₂, hg₂⟩⟩ := hc'
  have hne₁ : f₁ ≠ [] := by rintro rfl; simp at hf₁
  have hne₁' : g₁ ≠ [] := by rintro rfl; simp at hg₁
  exact ⟨optimal_eq_singleton_of_forall_dominates (e' := .second) (by decide)
      (by simp [some_mem_violations_first h₁ hne₁, kinds])
      (by simp [some_mem_violations_second h₁ h₂ hf₂, kinds]) hr,
    optimal_eq_singleton_of_forall_dominates (e' := .first) (by decide)
      (by simp [some_mem_violations_second k₁ k₂ hg₂, kinds])
      (by simp [some_mem_violations_first k₁ hne₁', kinds]) hr⟩

/-! ### Junctures between words -/

/-- The schematic form of Okpe (47), a pronoun of one vowel before a verb that begins with a
prefix of one vowel, with its morphs. -/
def okpe : Segmentation Segment := [(.free, [V]), (.bound .before .affix, [V]), (.root, [C, V])]

theorem wordsAt_okpe : okpe.wordsAt .clitic = [(.free, [V]), (.root, [V, C, V])] := by
  decide

/-- On the morphs of the Okpe form the two elisions violate the same constraints and every ranking
admits both, and on its words the pronoun's vowel elides exactly when the lexical constraint
dominates the one protecting a morpheme of one segment, the ranking the paper gives Okpe. -/
theorem optimal_okpe (r : Ranking (Option Prominence)) :
    optimal okpe 0 r = {.first, .second} ∧
      (optimal (okpe.wordsAt .clitic) 0 r = {.first} ↔
        r.Dominates (some .lexical) (some .soleSegment)) := by
  have h₁ : okpe[0]? = some (.free, [V]) := rfl
  have h₂ : okpe[0 + 1]? = some (.bound .before .affix, [V]) := rfl
  refine ⟨(optimal_eq_pair_iff r).2 (Set.Subset.antisymm ?_ ?_), ?_⟩
  · simp [violations_first_subset_second_iff h₁ h₂, Morph.Kind.JoinsAt]
  · simp [violations_second_subset_first_iff h₁ h₂, Morph.Kind.JoinsAt]
  · rw [wordsAt_okpe]
    exact optimal_eq_first_iff_of_vowel_lexical (m₁ := (.free, [V])) (m₂ := (.root, [V, C, V]))
      rfl rfl (by simp) (by simp) rfl (by simp) (by simp) rfl (by simp) (by decide) r

/-! ### The survey -/

/-- Every elision the survey reports is one the analysis allows, in that some ranking elides the
reported vowel at a juncture of the reported kind. -/
theorem survey_allowed :
    ∀ row ∈ Data.Hiatus.Casali1997.rows, ∀ (ms : Segmentation Segment) (i : ℕ),
      IsOfKind ms i row.juncture → ∃ r, row.elided ∈ optimal ms i r := by
  have key : ∀ row ∈ Data.Hiatus.Casali1997.rows, row.elided = .first ∨
      (kinds row.juncture).1 = .root ∧ (kinds row.juncture).2 ≠ .root := by
    decide
  exact fun row hrow _ _ hc ↦ (exists_mem_optimal_iff_of_isOfKind hc).2 (key row hrow)

/-- The survey reports an elision of the second vowel at exactly the kinds of juncture where the
analysis allows one, before a function word and before a suffix. -/
theorem survey_second_iff {k : Data.Hiatus.JunctureKind} (hc : IsOfKind ms i k) :
    (∃ row ∈ Data.Hiatus.Casali1997.rows, row.juncture = k ∧ row.elided = .second) ↔
      ∃ r, .second ∈ optimal ms i r := by
  rw [exists_mem_optimal_iff_of_isOfKind hc]
  cases k <;> decide

end Casali1997
