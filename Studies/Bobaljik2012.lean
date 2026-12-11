module

public import Linglib.Morphology.Exponence.SpanRule
public import Linglib.Morphology.Exponence.SupersetRule
public import Linglib.Generalizations.ComparativeSuperlativeGeneralization
public import Linglib.Morphology.DistributedMorphology.PhrasalLocality
public import Mathlib.Logic.Relation
public import Linglib.Languages.English.Adjectives
public import Linglib.Languages.Latin.Adjectives
public import Linglib.Languages.Slavic.Russian.Adjectives
public import Linglib.Data.Wordlist.Bobaljik2012
public import Linglib.Data.StructureDataset.Bobaljik2012

/-!
# Universals in comparative morphology

Bobaljik surveys comparative and superlative suppletion in some 300
languages and finds three root patterns — AAA, ABB, ABC — with *AAB
unattested and *ABA attested only in a Basque doublet that the book leaves
open (section 4.1.2): the Comparative-Superlative Generalization (1)–(2), beside
the Synthetic Superlative Generalization (3), the Root Suppletion
Generalization (4), and Lesslessness (5). All but the last follow from the
Containment Hypothesis (6) — the superlative contains the comparative —
under Late Insertion, Elsewhere ordering, and locality (8). A comparative
root allomorph is chosen in the superlative too, so ABA needs an accidental
homophony that Antihomophony (44) excludes; AAB needs a
superlative-conditioned allomorph with no comparative counterpart, either a
root allomorph conditioned across the comparative (190), which meets the
markedness condition (202) and which adjacency excludes, or a portmanteau
with no context-free counterpart (201), which (202) excludes; and by locality
(90) [a root sees CMPR only when Merger has brought it into the root's
word](##mayCondition_spine_iff), which is the RSG, with the SSG as Merger's
downward closure. The same locality condition limits CSG1 to periphrastic
superlatives that embed the comparative (§3.3.3),
so Russian *plox-oj – xuž-e – samyj plox-oj*, whose superlative embeds the
positive, is ABA without any homophony.

The derivation of CSG1 here uses containment and antihomophony but no property
of the Elsewhere ordering: [under any ranking](##csg1_of_any_ranking) of an
antihomophonous vocabulary the comparative's allomorph blocks the positive's in
the superlative, and the ordering decides only which contiguous pattern a
vocabulary yields. Antihomophony (44) bars only contextual allomorphs
homophonous with a default, while the engine assumes that all exponents are
distinct; the difference matters from four grades on, where two homophonous
contextual allomorphs [yield ABCB](##abcb_not_isContiguous).

## Main definitions

* `czechBad`, `englishGood`, `englishBad`, `welshGood`, `latinBonus`: the
  book's vocabularies (39), (203), (194), (198), (204) as `SpanRule`s.
* `aabContextual`, `welshAAB`, `fakeAba`: the vocabularies behind the
  unattested shapes — (190), (201), and the homophony loophole of (44).
* `Antihomophony`, `abcb`: Antihomophony (44), and a four-grade vocabulary
  meeting it that is not contiguous.
* `greekBad`, `russianBad`: the Modern Greek vocabulary (93) and its Russian
  counterpart.
* `positiveEmbedding`: the word extents of a superlative embedding the positive.
* `latinBonusNS`: the Latin entries in nanosyntax form.
* `Synthetic`, `Periphrastic`: a grade form of one word, and one of several.
* `rootPattern`, `Quantifier`: the root classes of a triple over the grades,
  and the triples of quantifiers.
* `BearsOnCSG`: a language of the broad sample with suppletion and a
  morphological superlative.
* `MorphComparative`, `MorphSuperlative`, `Records`: a table row's `M`
  columns, and the synthetic extents of a language's adjectives they record.

## Implementation notes

Lesslessness (5) — no language has a synthetic comparative of inferiority
((278)–(279)) — is the book's most robust generalization but is not
derived here: its account, a polarity-reversing head under the Complexity
Condition, is a sketch in the book as well. The generalizations concern
relative superlatives only; absolute superlatives lack the comparative
component and its structure.

The book gives no Russian vocabulary. `russianBad` is built in the format of
the Greek (93), with the comparative root *xud-* that §6.4.4 identifies in
*xuž-e*.

## References

* [bobaljik-2012]
* [caha-2009]
-/

@[expose] public section

namespace Bobaljik2012

open Morphology
open Morphology.SpanRule (realize Terminal Adjacent Markedness Grounded isContiguous_realize
  exists_portmanteau_of_ne realize_const_of_markedness)
open Morphology.SupersetRule (spellout)
open English.Adjectives

/-! ### Merger -/

section Merger

variable {n : ℕ} {F : Type*}

/-! ### Merger as successive-cyclic head bundling -/

/-- One application of Merger adjoins head `h` to the merged region `R`. Every head strictly
between the root and `h` must already be merged, since Merger cannot skip intervening heads, which
[bobaljik-2012] takes from the definition of Morphological Merger. For head movement the condition
is successive cyclicity. -/
def MergerStep [NeZero n] (R S : Finset (Fin n)) : Prop :=
  ∃ h : Fin n, 0 < h ∧ h ∉ R ∧ (∀ k : Fin n, 0 < k → k < h → k ∈ R) ∧ S = insert h R

/-- The merged regions reachable from the bare root (empty region) by
successive applications of Merger. -/
def MergerReachable [NeZero n] (R : Finset (Fin n)) : Prop :=
  Relation.ReflTransGen MergerStep ∅ R

theorem mergerReachable_Ioc [NeZero n] (t : Fin n) :
    MergerReachable (Finset.Ioc 0 t) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne n))).symm⟩
  induction t using Fin.induction with
  | zero => rw [Finset.Ioc_self]; exact .refl
  | succ i ih =>
    refine ih.tail ⟨i.succ, i.succ_pos, ?_, ?_, ?_⟩
    · simp only [Finset.mem_Ioc, not_and, not_le]
      exact fun _ ↦ Fin.castSucc_lt_succ
    · exact fun k hk0 hkh ↦ Finset.mem_Ioc.mpr ⟨hk0, Fin.le_castSucc_iff.mpr hkh⟩
    · ext k
      simp only [Finset.mem_insert, Finset.mem_Ioc, Fin.ext_iff, Fin.lt_def,
        Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.val_zero]
      omega

theorem mergerReachable_iff [NeZero n] {R : Finset (Fin n)} :
    MergerReachable R ↔ ∃ t : Fin n, R = Finset.Ioc 0 t := by
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ mergerReachable_Ioc t⟩
  induction h with
  | refl => exact ⟨0, (Finset.Ioc_self 0).symm⟩
  | tail _ hstep ih =>
    obtain ⟨t, rfl⟩ := ih
    obtain ⟨h, hpos, hnot, hskip, rfl⟩ := hstep
    have hth : t < h := by
      rcases lt_or_ge t h with h' | h'
      · exact h'
      · exact absurd (Finset.mem_Ioc.mpr ⟨hpos, h'⟩) hnot
    refine ⟨h, ?_⟩
    ext k
    simp only [Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro (rfl | ⟨hk0, hkt⟩)
      · exact ⟨hpos, le_rfl⟩
      · exact ⟨hk0, le_trans hkt hth.le⟩
    · rintro ⟨hk0, hkh⟩
      rcases eq_or_lt_of_le hkh with rfl | hkh'
      · exact Or.inl rfl
      · exact Or.inr ⟨hk0, (Finset.mem_Ioc.mp (hskip k hk0 hkh')).2⟩

-- [bobaljik-2012]
theorem MergerReachable.mem_of_le [NeZero n] {R : Finset (Fin n)}
    (hR : MergerReachable R) {h k : Fin n} (hk0 : 0 < k) (hkh : k ≤ h)
    (hh : h ∈ R) : k ∈ R := by
  obtain ⟨t, rfl⟩ := mergerReachable_iff.mp hR
  exact Finset.mem_Ioc.mpr ⟨hk0, le_trans hkh (Finset.mem_Ioc.mp hh).2⟩

/-! ### The synthetic extent -/

/-- The synthetic extent of a lexeme's paradigm. Heads `1..wordTop` are realized word-internally
with the root, and grades above `wordTop` are periphrastic. By `mergerReachable_iff_exists_region`
the regions successive-cyclic Merger builds are exactly those of this form. -/
structure Synthesis (n : ℕ) where
  /-- The highest head merged into the root's word. -/
  wordTop : Fin n
  deriving DecidableEq, Repr

/-- The merged region of the lexeme's word, heads `1..wordTop`. -/
def Synthesis.region [NeZero n] (s : Synthesis n) : Finset (Fin n) :=
  Finset.Ioc 0 s.wordTop

theorem mergerReachable_iff_exists_region [NeZero n] {R : Finset (Fin n)} :
    MergerReachable R ↔ ∃ s : Synthesis n, R = s.region :=
  mergerReachable_iff.trans
    ⟨fun ⟨t, ht⟩ ↦ ⟨⟨t⟩, ht⟩, fun ⟨s, hs⟩ ↦ ⟨s.wordTop, hs⟩⟩

theorem Synthesis.mergerReachable_region [NeZero n] (s : Synthesis n) :
    MergerReachable s.region :=
  mergerReachable_Ioc s.wordTop

/-- Grade `g` is realized synthetically when all its heads are word-internal. -/
def Synthesis.SyntheticAt (s : Synthesis n) (g : Fin n) : Prop :=
  g ≤ s.wordTop

instance (s : Synthesis n) (g : Fin n) : Decidable (s.SyntheticAt g) :=
  inferInstanceAs (Decidable (_ ≤ _))

theorem Synthesis.syntheticAt_iff_region [NeZero n] {s : Synthesis n} {g : Fin n} :
    s.SyntheticAt g ↔ Finset.Ioc 0 g ⊆ s.region := by
  refine ⟨fun h ↦ Finset.Ioc_subset_Ioc le_rfl h, fun hsub ↦ ?_⟩
  rcases eq_or_ne g 0 with rfl | hg
  · exact Fin.zero_le _
  · exact (Finset.mem_Ioc.mp
      (hsub (Finset.mem_Ioc.mpr ⟨(Fin.pos_iff_ne_zero' g).mpr hg, le_rfl⟩))).2

-- [bobaljik-2012]
theorem Synthesis.syntheticAt_of_le {s : Synthesis n} {g g' : Fin n}
    (h : s.SyntheticAt g) (h' : g' ≤ g) : s.SyntheticAt g' :=
  le_trans h' h

/-! ### Locality (90)

Heads are numbered from the root, `0`, and a head's category is its number. -/

section Locality

open PhraseStructure PhraseStructure.Tree DistributedMorphology

/-- The word that Merger builds by adjoining heads `1, …, m` in turn to the root, as in (37). -/
def word : ℕ → Tree ℕ Unit
  | 0 => .terminal 0 ()
  | m + 1 => .adjoin (m + 1) [word m, .terminal (m + 1) ()]

theorem isHead_word : ∀ m, (word m).IsHead
  | 0 => by decide
  | m + 1 => by
    have h := isHead_word m
    unfold Tree.IsHead at h ⊢
    exact RoseTree.licensed_node_iff.mpr ⟨trivial, by
      simp [h, RoseTree.licensed_node_iff, Tree.Label.LicensesHead]⟩

/-- The structure of a grade whose word reaches head `m`, with `j` heads above it: the word
projects a phrase, and each head above takes the phrase below as its complement, as in (91),
(109) and (112). -/
def spine (m : ℕ) : ℕ → Tree ℕ Unit
  | 0 => .node m [word m]
  | j + 1 => .node (m + j + 1) [.terminal (m + j + 1) (), spine m j]

/-- The position of the root in `spine m j`. -/
def rootPos (m j : ℕ) : GornAddress := ⟨List.replicate j 1 ++ List.replicate (m + 1) 0⟩

/-- The position of head `k`, for `0 < k`, in `spine m j`. -/
def headPos (m j k : ℕ) : GornAddress :=
  if k ≤ m then ⟨List.replicate j 1 ++ List.replicate (m - k + 1) 0 ++ [1]⟩
  else ⟨List.replicate (m + j - k) 1 ++ [0]⟩

theorem cat_spine (m : ℕ) : ∀ j, (spine m j).cat = m + j
  | 0 => rfl
  | _ + 1 => rfl

theorem getElem?_spine {m j i : ℕ} (h : i ≤ j) :
    (spine m j)[(⟨List.replicate i 1⟩ : GornAddress)]? = some (spine m (j - i)) := by
  induction i generalizing j with
  | zero => simp [GornAddress.mk_nil]
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.replicate_succ, GornAddress.mk_cons, RoseTree.getElem?_of_mul]
    simpa [spine] using ih (j := j) (by omega)

theorem not_isHead_spine (m j : ℕ) : ¬ (spine m j).IsHead := by
  cases j <;> exact not_isHead_node _ _

theorem isHeadAt_spine_word (m j : ℕ) :
    IsHeadAt (spine m j) ⟨List.replicate j 1 ++ [0]⟩ := fun s hs ↦ by
  rw [GornAddress.mk_append, RoseTree.getElem?_mul, getElem?_spine le_rfl, Nat.sub_self] at hs
  cases hs
  exact isHead_word m

theorem isMaximalCategory_spine (m j : ℕ) : IsMaximalCategory (Tree.ProjectsAt (spine m j))
    (Tree.AdjoinsAt (spine m j)) ⟨List.replicate j 1⟩ := by
  rcases j with _ | j
  · rw [Tree.ProjectsAt, Tree.AdjoinsAt, isMaximalCategory_iff_inits]
    rintro s hs - c ⟨i, -, hc⟩
    obtain rfl : s = ⊥ := le_bot_iff.1 (GornAddress.mem_inits.1 hs)
    simpa using congrArg GornAddress.toList hc
  · rw [List.replicate_succ', GornAddress.mk_append]
    have hmother : (spine m (j + 1))[(⟨List.replicate j 1⟩ : GornAddress)]? =
        some (Tree.node (m + 0 + 1) [Tree.terminal (m + 0 + 1) (), spine m 0] : Tree ℕ Unit) := by
      rw [getElem?_spine (by omega), show j + 1 - j = 1 by omega]; rfl
    refine isMaximalCategory_append_singleton _ _ (m := ⟨_⟩) ?_ ?_
    · simp [IsSegmentAt, RoseTree.mem_positionsWhere, hmother, Tree.Label.IsSegment]
    · simp [Tree.headIndexAt, hmother, headIndex?, List.zipIdx, cat_spine]

/-- **The root may be conditioned by exactly the heads of its word (90).** In the structure of a
grade, the phrase that the word projects is the lowest maximal projection above the root, so a
head may condition the root under Bobaljik's formulation exactly when Merger has brought it into
the root's word. -/
theorem mayCondition_spine_iff {m j k : ℕ} (hkj : k ≤ m + j) :
    MayCondition (spine m j) (rootPos m j) (headPos m j k) ↔ k ≤ m := by
  have hw := mayCondition'_parent_of_isHeadAt (isHeadAt_spine_word m j) (α := rootPos m j) (by
    rw [GornAddress.le_def, rootPos, List.replicate_succ]
    exact (List.prefix_append_right_inj _).mpr (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩))
  rw [GornAddress.mk_append, show (⟨[0]⟩ : GornAddress) = .of 0 from rfl,
    GornAddress.parent_mul_of] at hw
  rw [mayCondition_iff_le (show (⟨List.replicate j 1⟩ : GornAddress) ≤ rootPos m j from
      GornAddress.le_def.2 (List.prefix_append _ _))
    (fun h ↦ not_isHead_spine m 0 (h _ (by simpa using getElem?_spine (m := m) (le_refl j))))
    (isMaximalCategory_spine m j) hw.mayCondition, GornAddress.le_def, headPos]
  split_ifs with h
  · simp [h, List.append_assoc]
  · simp only [h, iff_false]
    intro hpre
    obtain ⟨l, hl⟩ : ∃ l, j = l + 1 ∧ m + j - k = l := ⟨m + j - k, by
      have := hpre.length_le; simp at this; omega, rfl⟩
    rw [hl.2, hl.1] at hpre
    simpa [List.replicate_succ'] using hpre.eq_of_length (by simp)

end Locality

/-! ### Word-internal realization -/

/-- The structure of grade `g` of a lexeme with synthesis `s`, whose word reaches head
`min g wordTop`. -/
def Synthesis.tree (s : Synthesis n) (g : Fin n) : PhraseStructure.Tree ℕ Unit :=
  spine (min (g : ℕ) s.wordTop) (g - min (g : ℕ) s.wordTop)

/-- The highest head that may condition the root at grade `g` under the locality condition (90). -/
def Synthesis.localTop (s : Synthesis n) (g : Fin n) : Fin n :=
  ⟨Nat.findGreatest (fun k ↦ DistributedMorphology.MayCondition (s.tree g)
      (rootPos (min (g : ℕ) s.wordTop) (g - min (g : ℕ) s.wordTop))
      (headPos (min (g : ℕ) s.wordTop) (g - min (g : ℕ) s.wordTop) k)) g,
    (Nat.findGreatest_le _).trans_lt g.isLt⟩

/-- The heads that may condition the root at grade `g` are those of its word, which reaches
`min g wordTop`. -/
theorem Synthesis.localTop_eq (s : Synthesis n) (g : Fin n) :
    s.localTop g = min g s.wordTop := by
  have hle : min (g : ℕ) s.wordTop ≤ g := min_le_left _ _
  rw [Fin.ext_iff, Fin.val_min, localTop, Fin.val_mk, Nat.findGreatest_eq_iff]
  refine ⟨hle, fun h0 ↦ ?_, fun k hk hkg ↦ ?_⟩
  · exact (mayCondition_spine_iff (by omega)).mpr le_rfl
  · rw [Synthesis.tree, mayCondition_spine_iff (by omega)]
    omega

/-- Realization within the lexeme's word. At grade `g` rules see only the heads that may condition
the root under the locality condition (90), so a periphrastic grade embeds the highest synthetic
form, as the Greek superlative *o cheiró-ter-os* embeds the comparative. A superlative that embeds
the positive instead, as Russian *samyj plox-oj* does (§3.3.3), is `realize` precomposed with a
choice of word extent for each grade. -/
def realizeIn (s : Synthesis n) (v : RuleSet (SpanRule n F)) : Paradigm n (Option F) :=
  fun g ↦ realize v (s.localTop g)

theorem realizeIn_eq (s : Synthesis n) (v : RuleSet (SpanRule n F)) (g : Fin n) :
    realizeIn s v g = realize v (min g s.wordTop) :=
  congrArg (realize v) (s.localTop_eq g)

theorem realizeIn_eq_realize_of_le {s : Synthesis n} {v : RuleSet (SpanRule n F)}
    {g : Fin n} (h : g ≤ s.wordTop) : realizeIn s v g = realize v g :=
  (realizeIn_eq s v g).trans (congrArg (realize v) (min_eq_left h))

theorem realizeIn_eq_realize_wordTop_of_le {s : Synthesis n}
    {v : RuleSet (SpanRule n F)} {g : Fin n} (h : s.wordTop ≤ g) :
    realizeIn s v g = realize v s.wordTop :=
  (realizeIn_eq s v g).trans (congrArg (realize v) (min_eq_right h))

theorem isContiguous_realizeIn {s : Synthesis n} {v : RuleSet (SpanRule n F)}
    (hAH : v.Antihomophonous) :
    IsContiguous (realizeIn s v) := by
  rw [show realizeIn s v = fun g ↦ realize v (min g s.wordTop) from funext (realizeIn_eq s v)]
  exact (isContiguous_realize hAH).comp_monotone fun _ _ h ↦ min_le_min_right _ h

theorem realizeIn_const_of_wordTop_eq_zero {s : Synthesis n}
    {v : RuleSet (SpanRule n F)} (h : (s.wordTop : ℕ) = 0) (g g' : Fin n) :
    realizeIn s v g = realizeIn s v g' := by
  have hle : ∀ x : Fin n, s.wordTop ≤ x := fun x ↦ by
    rw [Fin.le_def, h]; exact Nat.zero_le _
  rw [realizeIn_eq_realize_wordTop_of_le (hle g),
    realizeIn_eq_realize_wordTop_of_le (hle g')]

-- [bobaljik-2012]
theorem min_lt_wordTop_of_realizeIn_ne {s : Synthesis n}
    {v : RuleSet (SpanRule n F)} {g g' : Fin n}
    (h : realizeIn s v g ≠ realizeIn s v g') : min g g' < s.wordTop := by
  by_contra hle
  push Not at hle
  rw [realizeIn_eq_realize_wordTop_of_le (hle.trans (min_le_left g g')),
    realizeIn_eq_realize_wordTop_of_le (hle.trans (min_le_right g g'))] at h
  exact h rfl

-- [bobaljik-2012]
theorem rsg {s : Synthesis 3} {v : RuleSet (SpanRule 3 F)} {g g' : Fin 3}
    (h : realizeIn s v g ≠ realizeIn s v g') : s.SyntheticAt 1 := by
  have hlt := min_lt_wordTop_of_realizeIn_ne h
  rw [Fin.lt_def] at hlt
  rw [Synthesis.SyntheticAt, Fin.le_def, Fin.val_one]
  omega

end Merger

/-! ### CSG1 -/

/-! ### CSG1 under any ranking

Selecting the applicable rule of greatest score realizes a contiguous pattern whatever the score,
since applicability grows with the grade. The Elsewhere ordering is one score among others: it
decides which contiguous pattern a vocabulary yields, not that the pattern is contiguous. -/

/-- CSG1 holds of an antihomophonous vocabulary over the containment structure however its rules
are ranked. -/
theorem csg1_of_any_ranking {F α : Type*} [LinearOrder α] (f : SpanRule 3 F → α)
    {v : RuleSet (SpanRule 3 F)} (hv : v.Antihomophonous) : CSG.Part1 (v.realize f) :=
  CSG.part1_iff_isContiguous.2
    (RuleSet.isContiguous_realize_of_monotone hv fun _ _ _ _ hg hs ↦ le_trans hs hg)

/-! ### The suppletive triples (Tables 4.1 and 4.2)

The 73 adjectival cognate triples of Table 4.1, each with the root classes the book assigns its
grades: ABC for the triples (31) names and the Greek pair counted on p. 112, ABA for the Basque
doublet (143), and ABB for the rest, by the summary on p. 109. The quantifier triples of Table 4.2
follow in their own section. A triple counts once however many languages share it (section 1.3). -/

/-- The root pattern of a triple over the positive, the comparative and the superlative. -/
def rootPattern (r : CLDF.Wordlist.RootClasses Wordlist.Cell) : Paradigm 3 ℕ := fun g ↦
  (r.classOf (![Wordlist.Cell.positive, .comparative, .superlative] g)).getD 0

/-- A triple of quantifiers, which the book treats apart from adjectives since they may not be
adjectives in every language (p. 105). -/
def Quantifier (r : CLDF.Wordlist.RootClasses Wordlist.Cell) : Prop :=
  r.lexeme.parameterId ∈ ["many_much", "few"]

instance : DecidablePred Quantifier := fun r ↦
  inferInstanceAs (Decidable (r.lexeme.parameterId ∈ _))

-- p. 105
theorem adjectival_length : (Wordlist.rootClasses.filter (¬ Quantifier ·)).length = 73 := by
  decide

theorem suppletive_comparative :
    ∀ r ∈ Wordlist.rootClasses, rootPattern r 1 ≠ rootPattern r 0 := by
  decide +kernel

/-- Every adjectival triple but the Basque doublet (143b) is contiguous. -/
theorem isContiguous_iff_ne_basque :
    ∀ r ∈ Wordlist.rootClasses, ¬ Quantifier r →
      (IsContiguous (rootPattern r) ↔ r.id ≠ Wordlist.eus_good_on.roots.id) := by
  simp only [isContiguous_fin_three_iff]
  decide +kernel

/-- No triple, adjectival or quantifier, is AAB. -/
theorem ne_aab : ∀ r ∈ Wordlist.rootClasses,
    Setoid.ker (rootPattern r) ≠ Setoid.ker Paradigm.aab := by
  simp only [ne_eq, ker_eq_ker_aab_iff]
  decide +kernel

/-- The ABC triples are the four of (31) and the Greek pair counted on p. 112; no quantifier triple
is ABC. -/
theorem abc_iff : ∀ r ∈ Wordlist.rootClasses,
    Setoid.ker (rootPattern r) = Setoid.ker Paradigm.abc ↔
      r.id ∈ [Wordlist.lat_good.roots.id, Wordlist.cym_good.roots.id, Wordlist.sga_good.roots.id,
        Wordlist.pal_good.roots.id, Wordlist.grc_good_amein.roots.id] := by
  simp only [ker_eq_ker_abc_iff]
  decide +kernel

/-- CSG1 holds of every adjectival triple but the Basque doublet. -/
theorem csg1_of_ne_basque {r : CLDF.Wordlist.RootClasses Wordlist.Cell}
    (hr : r ∈ Wordlist.rootClasses) (hq : ¬ Quantifier r)
    (h : r.id ≠ Wordlist.eus_good_on.roots.id) : CSG.Part1 (rootPattern r) :=
  CSG.part1_iff_isContiguous.2 ((isContiguous_iff_ne_basque r hr hq).2 h)

-- (2)
theorem csg2 {r : CLDF.Wordlist.RootClasses Wordlist.Cell} (hr : r ∈ Wordlist.rootClasses) :
    CSG.Part2 (rootPattern r) :=
  CSG.part2_iff_ker_ne_ker_aab.2 (ne_aab r hr)

/-- No antihomophonous vocabulary realizes the Basque triple *on – hobe – on-en* (143b), whose
homophony Antihomophony (44) excludes, as section 4.1.2 leaves open. -/
theorem basque_not_realized {v : RuleSet (SpanRule 3 ℕ)} (hv : v.Antihomophonous) :
    realize v ≠ some ∘ rootPattern Wordlist.eus_good_on.roots := fun h ↦ by
  have hc := isContiguous_realize hv
  rw [h, isContiguous_comp_iff (Option.some_injective ℕ)] at hc
  exact absurd hc (by decide)

/-! ### The broad sample (Appendix A)

The 148 languages of Table A.1, chosen on a quasi-random basis (section 1.3). Most languages
satisfy the generalizations for trivial reasons, lacking suppletion, superlatives or adjectives
(p. 16): a language bears on the CSG only with suppletion and a morphological superlative. -/

/-- A language of the sample bears on the CSG when the table gives it suppletion and a
morphological superlative not marked questionable. -/
def BearsOnCSG (r : StructureDataset.Row) : Prop :=
  (∃ v ∈ r.suppl, v.code = .yes) ∧ ∃ v ∈ r.sprl, v.code = .morphological ∧ v.questionable = false

instance (r : StructureDataset.Row) : Decidable (BearsOnCSG r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Four of the 148 languages bear on the CSG. -/
theorem bearsOnCSG_names :
    (StructureDataset.broadSample.filter (BearsOnCSG ·)).map (·.language) =
      [StructureDataset.persian_farsi, StructureDataset.czech, StructureDataset.finnish,
        StructureDataset.basque] := by
  decide

/-- Every language of the sample with suppletion is in Eurasia: comparative suppletion with
morphological superlatives is confined to a Greater European area (p. 17). -/
theorem eurasia_of_suppletion : ∀ r ∈ StructureDataset.broadSample, (∃ v ∈ r.suppl, v.code = .yes) →
    ∃ v ∈ r.region, v.code = .eurasia := by
  decide +kernel

/-- Each language of the sample that bears on the CSG has a cognate triple in Table 4.1. -/
theorem exists_rootClasses_of_bearsOnCSG : ∀ r ∈ StructureDataset.broadSample, BearsOnCSG r →
    ∃ t ∈ Wordlist.rootClasses,
      ¬ Quantifier t ∧ some t.lexeme.languageId = r.language.glottocode := by
  decide +kernel

/-! ### The English language file -/

/-- A grade form of one word is synthetic, as *taller* is. -/
def Synthetic (f : List Morph) : Prop := (Morph.wordsAt .clitic f).length = 1

/-- A grade form of several words is periphrastic, as *more careful* is. -/
def Periphrastic (f : List Morph) : Prop := 1 < (Morph.wordsAt .clitic f).length

instance (f : List Morph) : Decidable (Synthetic f) := inferInstanceAs (Decidable (_ = _))

instance (f : List Morph) : Decidable (Periphrastic f) := inferInstanceAs (Decidable (_ < _))

/-- On the English language file a synthetic superlative comes with a synthetic comparative. This is
the SSG (3), which `Synthesis.syntheticAt_of_le` derives structurally. -/
theorem english_ssg :
    ∀ e ∈ allEntries, Synthetic e.comparison.superlative → Synthetic e.comparison.comparative := by
  decide

/-- On the English language file a comparative not on the positive's root is synthetic (*better*,
*worse*, never *more bett*). This is the RSG (4). -/
theorem english_rsg :
    ∀ e ∈ allEntries, e.comparison.comparative ≠ [] → .root e.form ∉ e.comparison.comparative →
      Synthetic e.comparison.comparative := by
  decide

/-! ### The Synthetic Superlative Generalization over both samples (§3.4)

The focused survey of Table B.1 adds 174 languages with morphological comparison or comparative
suppletion and their relatives (section 1.3). A table row records the synthetic extents of the
language's adjectives, so Merger's downward closure predicts the SSG (89) of every row. Over both
tables four rows fail it, the apparent counterexamples of §3.4.2 and §3.4.3: Western and Eastern
Armenian, whose superlative *amen-a-* may be a compound or sit on a null comparative affix; Zulu,
whose questionable *-kazi* may form absolute superlatives; and Alutor, whose brief description
omits the comparative suffix that the longer description of its sister Koryak records. -/

/-- The row has `M` in its CMPR column, optional or questionable included. -/
def MorphComparative (r : StructureDataset.Row) : Prop := ∃ v ∈ r.cmpr, v.code = .morphological

/-- The row has `M` in its SPRL column, optional or questionable included. -/
def MorphSuperlative (r : StructureDataset.Row) : Prop := ∃ v ∈ r.sprl, v.code = .morphological

instance : DecidablePred MorphComparative := fun r ↦
  inferInstanceAs (Decidable (∃ v ∈ r.cmpr, _))

instance : DecidablePred MorphSuperlative := fun r ↦
  inferInstanceAs (Decidable (∃ v ∈ r.sprl, _))

/-- A row records the synthetic extents `S` of a language's adjectives when its CMPR and SPRL
columns have `M` exactly when some adjective's comparative, respectively superlative, is
synthetic. -/
def Records (r : StructureDataset.Row) (S : Set (Synthesis 3)) : Prop :=
  (MorphComparative r ↔ ∃ s ∈ S, s.SyntheticAt 1) ∧ (MorphSuperlative r ↔ ∃ s ∈ S, s.SyntheticAt 2)

-- (89)
theorem Records.morphComparative {r : StructureDataset.Row} {S : Set (Synthesis 3)}
    (h : Records r S) (hs : MorphSuperlative r) : MorphComparative r :=
  let ⟨s, hS, h2⟩ := h.2.1 hs
  h.1.2 ⟨s, hS, Synthesis.syntheticAt_of_le h2 (by decide)⟩

/-- A row records some synthetic extents exactly when it satisfies the SSG. -/
theorem exists_records_iff {r : StructureDataset.Row} :
    (∃ S, Records r S) ↔ (MorphSuperlative r → MorphComparative r) := by
  refine ⟨fun ⟨S, h⟩ ↦ h.morphComparative, fun h ↦ ⟨{s | (MorphComparative r ∧ s.wordTop = 1) ∨
    (MorphSuperlative r ∧ s.wordTop = 2)}, ⟨fun hc ↦ ⟨⟨1⟩, .inl ⟨hc, rfl⟩, le_rfl⟩, ?_⟩,
    fun hs ↦ ⟨⟨2⟩, .inr ⟨hs, rfl⟩, le_rfl⟩, ?_⟩⟩
  · rintro ⟨s, (⟨hc, -⟩ | ⟨hs, -⟩), -⟩
    exacts [hc, h hs]
  · rintro ⟨⟨t⟩, (⟨-, rfl⟩ | ⟨hs, -⟩), ht⟩
    exacts [absurd ht (by decide), hs]

instance (r : StructureDataset.Row) : Decidable (∃ S, Records r S) :=
  decidable_of_iff _ exists_records_iff.symm

/-- The rows of the two samples that record no synthetic extents are the four of §3.4.2 and
§3.4.3. -/
theorem ssg_exceptions :
    ((StructureDataset.broadSample ++ StructureDataset.focusedSurvey).filter
      (fun r ↦ ¬ ∃ S, Records r S)).map (·.language) =
    [StructureDataset.zulu, StructureDataset.armenian_western, StructureDataset.armenian_eastern,
      StructureDataset.alutor] := by
  decide

-- §3.4.3
theorem koryak_morph : ∃ r ∈ StructureDataset.focusedSurvey, r.language = StructureDataset.koryak ∧
    MorphComparative r ∧ MorphSuperlative r := by
  decide +kernel

/-! ### The book's vocabularies (ch. 2, ch. 5)

Each vocabulary is run through the Elsewhere engine of
`Morphology/Exponence/SpanRule.lean`; the syncretism of the
realized cells is the root pattern. -/

/-- Czech BAD (39), with *hor-* under CMPR and *špatn-* elsewhere. -/
def czechBad : RuleSet (SpanRule 3 String) := [⟨"špatn", 0, none⟩, ⟨"hor", 0, some 1⟩]

-- (40): in the superlative's word, CMPR conditions the root, so *nej-hor-ší*
theorem czech_bad_realize :
    realizeIn (⟨2⟩ : Synthesis 3) czechBad = ![some "špatn", some "hor", some "hor"] := by
  decide

/-- The engine derives the book's paradigms. -/
theorem czech_bad_abb : Setoid.ker (realize czechBad) = Setoid.ker Paradigm.abb := by decide

/-- English GOOD (203), with *bett-* under CMPR and *good* elsewhere. -/
def englishGood : RuleSet (SpanRule 3 String) := [⟨"good", 0, none⟩, ⟨"bett", 0, some 1⟩]

theorem english_good_abb : Setoid.ker (realize englishGood) = Setoid.ker Paradigm.abb := by decide

-- the reverse of the Elsewhere ranking selects the default *good* at every grade
theorem english_good_reverse_aaa :
    Setoid.ker (englishGood.realize fun it ↦ OrderDual.toDual it.threshold) =
      Setoid.ker Paradigm.aaa := by
  decide

/-- English BAD (194), with the √ROOT+CMPR portmanteau *worse* and *bad* elsewhere. -/
def englishBad : RuleSet (SpanRule 3 String) := [⟨"bad", 0, none⟩, ⟨"worse", 1, none⟩]

theorem english_bad_abb : Setoid.ker (realize englishBad) = Setoid.ker Paradigm.abb := by decide

/-- Welsh GOOD (198), with the √ROOT+CMPR portmanteaus *gor-* under SPRL and *gwell*, and *da*
elsewhere. -/
def welshGood : RuleSet (SpanRule 3 String) :=
  [⟨"da", 0, none⟩, ⟨"gwell", 1, none⟩, ⟨"gor", 1, some 2⟩]

/-- Welsh *da, gwell, gor-au* is ABC, since the superlative exponent is a portmanteau. -/
theorem welsh_good_abc : Setoid.ker (realize welshGood) = Setoid.ker Paradigm.abc := by decide

/-- Latin GOOD (204), with the √ROOT+CMPR portmanteau *opt-* under SPRL, the root allomorph
*mel-* under CMPR, and *bon* elsewhere. Since *opt-* expones the CMPR cell, *-ior* has nothing to
realize, which gives *opt-imus* and not *\*opt-ior-imus*. -/
def latinBonus : RuleSet (SpanRule 3 String) :=
  [⟨"bon", 0, none⟩, ⟨"mel", 0, some 1⟩, ⟨"opt", 1, some 2⟩]

theorem latin_bonus_realize : realize latinBonus = ![some "bon", some "mel", some "opt"] := by
  decide

theorem latin_realize_abc : Setoid.ker (realize latinBonus) = Setoid.ker Paradigm.abc := by decide

-- (204): *optimus* is one word, in which SPRL conditions the root
theorem latin_bonus_realizeIn :
    realizeIn (⟨2⟩ : Synthesis 3) latinBonus = ![some "bon", some "mel", some "opt"] := by
  decide

theorem latin_wellformed :
    Adjacent latinBonus ∧ Markedness latinBonus ∧ latinBonus.Antihomophonous := by decide

theorem latin_not_terminal : ¬ Terminal latinBonus := by decide

theorem latin_superlative_portmanteau :
    latinBonus.selectBy SpanRule.threshold 2 = some ⟨"opt", 1, some 2⟩ := by
  decide

/-- ABC needs a portmanteau ((199), §5.3.1). Under adjacency, distinct comparative and
superlative cells force a winner exponing more than the root. -/
theorem latin_sprl_needs_portmanteau :
    ∃ it, latinBonus.selectBy SpanRule.threshold 2 = some it ∧ 0 < (it.spans : ℕ) :=
  exists_portmanteau_of_ne (by decide) (by decide)

/-! ### The unattested shapes

AAB has two routes, each closed by one condition: a root allomorph
conditioned by a nonadjacent SPRL ((190), (45)), and a portmanteau
conditioned by SPRL with no comparative-level counterpart ((201)). Surface
ABA has one, accidental homophony, closed by Antihomophony ((44)). -/

/-- The vocabulary (190), with *be(tt)-* conditioned by SPRL across the comparative. -/
def aabContextual : RuleSet (SpanRule 3 String) := [⟨"good", 0, none⟩, ⟨"bett", 0, some 2⟩]

theorem aabContextual_realizes_aab :
    Setoid.ker (realize aabContextual) = Setoid.ker Paradigm.aab := by decide

/-- Its context skips the comparative, so adjacency excludes it. -/
theorem aabContextual_not_adjacent : ¬ Adjacent aabContextual := by decide

-- (202): the root has its context-free rule, so only adjacency, or grounding, excludes (190)
theorem aabContextual_markedness : Markedness aabContextual ∧ ¬ Grounded aabContextual := by
  decide

/-- The vocabulary (201), with *gor-* restricted to the superlative and no comparative-level
counterpart, which gives *\*da – da-ch – gor-au*. -/
def welshAAB : RuleSet (SpanRule 3 String) := [⟨"da", 0, none⟩, ⟨"gor", 1, some 2⟩]

theorem welshAAB_realizes_aab : Setoid.ker (realize welshAAB) = Setoid.ker Paradigm.aab := by decide

/-- The node [GOOD, CMPR] has a context-sensitive rule and no context-free one, which (202)
excludes. -/
theorem welshAAB_not_markedness : ¬ Markedness welshAAB := by decide

-- (202), with adjacency
theorem welshAAB_blocked : ¬ (welshAAB.Antihomophonous ∧ Markedness welshAAB) :=
  fun ⟨hAH, hM⟩ ↦
    absurd (realize_const_of_markedness hAH hM (by decide) (by decide)) (by decide)

/-- A superlative allomorph accidentally homophonous with the positive yields surface ABA, the
loophole that Antihomophony (44) closes. -/
def fakeAba : RuleSet (SpanRule 3 String) :=
  [⟨"A", 0, none⟩, ⟨"B", 0, some 1⟩, ⟨"A", 0, some 2⟩]

theorem fakeAba_realizes_aba : Setoid.ker (realize fakeAba) = Setoid.ker Paradigm.aba := by decide

theorem fakeAba_not_antihomophonous : ¬ fakeAba.Antihomophonous := by decide

/-- Antihomophony (44): no rule conditioned on a head shares its exponent with a context-free
rule. -/
def Antihomophony {n : ℕ} {F : Type*} (v : RuleSet (SpanRule n F)) : Prop :=
  ∀ it ∈ v, ∀ jt ∈ v, it.context.isSome → jt.context = none → it.exponent ≠ jt.exponent

instance {n : ℕ} {F : Type*} [DecidableEq F] (v : RuleSet (SpanRule n F)) :
    Decidable (Antihomophony v) := by
  unfold Antihomophony; infer_instance

theorem antihomophony_of_antihomophonous {n : ℕ} {F : Type*} {v : RuleSet (SpanRule n F)}
    (hv : v.Antihomophonous) : Antihomophony v := fun it hit jt hjt hc hn he ↦ by
  obtain rfl := hv hit hjt he
  simp [hn] at hc

/-- Four grades with two homophonous contextual allomorphs, which Antihomophony (44) allows. -/
def abcb : RuleSet (SpanRule 4 String) :=
  [⟨"A", 0, none⟩, ⟨"B", 0, some 1⟩, ⟨"C", 0, some 2⟩, ⟨"B", 0, some 3⟩]

-- (44) is weaker than `Antihomophonous`, which contiguity over four grades needs
theorem abcb_not_isContiguous :
    Antihomophony abcb ∧ ¬ abcb.Antihomophonous ∧ ¬ IsContiguous (realize abcb) := by
  decide

/-! ### Periphrasis and locality (§3.3) -/

/-- Modern Greek BAD (93), with *cheiró-* under CMPR and *kak-* elsewhere. -/
def greekBad : RuleSet (SpanRule 3 String) := [⟨"kak", 0, none⟩, ⟨"cheiró", 0, some 1⟩]

/-- With Merger the comparative is *cheiró-ter-os*, and without it *pjo kak-ós*, not *\*pjo
cheir-ós* (94), the RSG from locality (90). -/
theorem greek_comparative :
    realizeIn (⟨1⟩ : Synthesis 3) greekBad 1 = some "cheiró" ∧
      realizeIn (⟨0⟩ : Synthesis 3) greekBad 1 = some "kak" := by
  decide

theorem greek_rsg : (Synthesis.mk 1 : Synthesis 3).SyntheticAt 1 :=
  rsg (s := ⟨1⟩) (v := greekBad) (g := 1) (g' := 0) (by decide)

/-! ### Periphrastic superlatives (§3.3.3)

A periphrastic superlative may embed the comparative word, as Greek
*o cheiró-ter-os* does, or the positive, as Russian *samyj plox-oj* does. By
locality (90) only the first inherits a suppletive comparative root, so CSG1
holds of the first type and fails for the second. -/

/-- With a suppletive comparative, CSG1 holds of the superlative exactly when the superlative's
adjective word contains the comparative head (§3.3.3). -/
theorem csg1_iff_one_le {F : Type*} {e : Fin 3 → Fin 3} (he : ∀ g, e g ≤ g)
    {v : RuleSet (SpanRule 3 F)} (hAH : v.Antihomophonous)
    (h : realize v (e 1) ≠ realize v (e 0)) :
    realize v (e 2) ≠ realize v (e 0) ↔ 1 ≤ e 2 := by
  have h0 : e 0 = 0 := Fin.le_zero_iff.mp (he 0)
  have h1 : e 1 = 1 := by
    have := he 1
    by_contra hne
    exact h (by rw [h0, show e 1 = 0 by omega])
  refine ⟨fun h2 ↦ ?_, fun h2 h20 ↦ h ?_⟩
  · by_contra hlt
    exact h2 (by rw [h0, show e 2 = 0 by omega])
  · rw [h0] at h20 ⊢
    rw [h1]
    exact (isContiguous_realize hAH (Fin.zero_le _) h2 h20.symm).symm

/-- The periphrastic superlative *o cheiró-ter-os* (106a) embeds the comparative word, so it
inherits the suppletive root. -/
theorem greek_superlative : realizeIn (⟨1⟩ : Synthesis 3) greekBad 2 = some "cheiró" := by
  decide

/-- Russian BAD, with *xud-* under CMPR and *plox-* elsewhere. -/
def russianBad : RuleSet (SpanRule 3 String) := [⟨"plox", 0, none⟩, ⟨"xud", 0, some 1⟩]

theorem russianBad_antihomophonous : russianBad.Antihomophonous := by decide

/-- The word extents of a synthetic comparative and a superlative embedding the positive, as in
*samyj sux-oj* (107d). -/
def positiveEmbedding : Fin 3 → Fin 3 := ![0, 1, 0]

/-- *Plox-oj, xuž-e, samyj plox-oj* (106d) is ABA under an antihomophonous vocabulary, since its
periphrastic superlative lacks CMPR. -/
theorem russian_bad_eq_ploxoj :
    Setoid.ker (realize russianBad ∘ positiveEmbedding) = Setoid.ker Paradigm.aba ∧
      Periphrastic Russian.Adjectives.ploxoj.comparison.superlative ∧
      .root Russian.Adjectives.ploxoj.form ∈ Russian.Adjectives.ploxoj.comparison.superlative ∧
      .root Russian.Adjectives.ploxoj.form ∉ Russian.Adjectives.ploxoj.comparison.comparative := by
  decide

theorem russian_bad_comparative_embedding :
    Setoid.ker (realizeIn ⟨1⟩ russianBad) = Setoid.ker Paradigm.abb := by
  decide

theorem russian_bad_synthetic_abb : Setoid.ker (realize russianBad) = Setoid.ker Paradigm.abb := by
  decide

/-- In the English, Latin and Russian language files a superlative on the positive's root after a
comparative on another is periphrastic, embedding the positive, so every morphological superlative
satisfies CSG1. -/
theorem periphrastic_of_aba :
    ∀ e ∈ allEntries ++ Latin.Adjectives.allEntries ++ Russian.Adjectives.allEntries,
      e.comparison.comparative ≠ [] → .root e.form ∉ e.comparison.comparative →
        .root e.form ∈ e.comparison.superlative → Periphrastic e.comparison.superlative := by
  simp only [List.mem_append, or_imp, forall_and]
  exact ⟨⟨by decide, by decide⟩, by decide⟩

/-! ### The quantifier triples (Table 4.2)

Of the quantifier triples, all but three are ABB; the three apparent ABA triples are Karelian,
Armenian and Bulgarian (165). Bulgarian *naj* is a freestanding particle (pp. 127-128) and Armenian
*amena-* a compound with *amen* 'all' (pp. 128-129), so their superlatives embed the positive, as
Russian *samyj plox-oj* does. The Karelian ABA comes from Zajkov's dictionary; the online
dictionary gives the ABB triple (170), which a questionnaire of seven speakers bears out
(pp. 129-131), none of whom gave or recognized Zajkov's superlative. -/

/-- Every quantifier triple but the three of (165) is contiguous. -/
theorem quantifier_isContiguous_iff : ∀ r ∈ Wordlist.rootClasses, Quantifier r →
    (IsContiguous (rootPattern r) ↔
      r.id ∉ [Wordlist.krl_many.roots.id, Wordlist.hye_many.roots.id,
        Wordlist.bul_many.roots.id]) := by
  simp only [isContiguous_fin_three_iff]
  decide +kernel

/-- The Bulgarian and Armenian triples are ABB seen through a superlative that embeds the
positive, as (168) and (169) analyse them. -/
theorem bulgarian_armenian_eq_abb_comp :
    ∀ r ∈ [Wordlist.bul_many.roots, Wordlist.hye_many.roots],
      Setoid.ker (rootPattern r) = Setoid.ker (Paradigm.abb ∘ positiveEmbedding) := by
  decide

/-- The two Karelian sources disagree: Zajkov's triple (165a) is ABA, the triple (170) ABB. -/
theorem karelian_sources :
    Setoid.ker (rootPattern Wordlist.krl_many.roots) = Setoid.ker Paradigm.aba ∧
      Setoid.ker (rootPattern Wordlist.krl_many_onego.roots) = Setoid.ker Paradigm.abb := by
  decide

/-- Zajkov's Karelian (165a), the one non-contiguous quantifier triple no parse makes ABB, has a
form no questionnaire respondent gave or recognized (p. 130). -/
theorem exists_ungrammatical_of_not_isContiguous : ∀ r ∈ Wordlist.rootClasses, Quantifier r →
    ¬ IsContiguous (rootPattern r) →
    r.id ∉ [Wordlist.hye_many.roots.id, Wordlist.bul_many.roots.id] →
    ∃ f ∈ r.forms, ∃ g ∈ Wordlist.marked, g.judgment = .ungrammatical ∧ g.cell = f.cell ∧
      g.form = f.form ∧ g.lexeme.id = r.lexeme.id := by
  simp only [isContiguous_fin_three_iff]
  decide +kernel

/-! ### The nanosyntax reading

The book treats *opt-* and *gor-* as portmanteaus by Fusion or insertion at
a nonterminal node, citing [caha-2009] among others (§5.3.1). Caha's
lexicon does it with context-free entries storing successively larger
constituents, competing under the Superset Principle. -/

/-- The Latin entries as a nanosyntax lexicon. -/
def latinBonusNS : RuleSet (SupersetRule (Fin 3) String) := [⟨0, "bon"⟩, ⟨1, "mel"⟩, ⟨2, "opt"⟩]

theorem latin_ns_spellout : spellout latinBonusNS = ![some "bon", some "mel", some "opt"] := by
  decide

/-- The two frameworks realize Latin cell for cell. -/
theorem latin_ns_eq_dm : spellout latinBonusNS = realize latinBonus :=
  latin_ns_spellout.trans latin_bonus_realize.symm

end Bobaljik2012
