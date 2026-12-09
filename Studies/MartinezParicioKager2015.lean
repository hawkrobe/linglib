module

public import Linglib.Phonology.Prosody.Foot
public import Linglib.Phonology.Prosody.Word
public import Linglib.Phonology.OptimalityTheory.Constraint.NonIntervention
public import Linglib.Phonology.OptimalityTheory.PartiallyOrderedConstraints

/-!
# Martínez-Paricio and Kager (2015): The Binary-to-Ternary Rhythmic Continuum

[martinez-paricio-kager-2015] derive ternary rhythm from a foot with one layer of recursion: a
weak syllable adjoined to a binary foot. A candidate is a metrical tree whose word node dominates
maximal feet and unfooted syllables, and every constraint on the distribution of feet is a
categorical alignment in the non-intervention format of [mccarthy-2003]: one violation for each
daughter of the word of some kind, the locus, that a foot lies between it and an edge of the
word.

Two relations among the constraints follow from the format. Where the locus is any maximal foot,
every foot but the one nearest the edge is violated, so the left and the right constraint are
both the number of feet less one. And at either edge the violations of the minimal and of the
non-minimal feet sum to those of the maximal feet.

The paper gives each language's grammar as strata of constraints. Over every parsing of an
eight-syllable word, and under every ranking that refines the strata, the grammar of Cayuvava
selects two ternary feet and two unfooted syllables, that of Chugach and Estonian closes the
word with a binary foot, and that of Garawa gives binary feet, with one ternary foot in odd
parity.

## Implementation notes

* Candidates are `Prosody.MetricalTree`s with every weight zero, since the systems are
  quantity-insensitive. A strong syllable is a foot head; a strong foot under a foot is the
  minimal foot of a layered one, and a strong foot under the word carries primary stress.
* A layered foot is a foot node over a foot and a syllable, well formed under
  `Prosody.IsFoot`, which admits a foot under a foot as `Prosody.IsWord` admits the recursive
  word of [ito-mester-2009].
* The projections are read as the paper defines them, from a node's mother and daughters: a foot
  is non-minimal when a daughter of it is a foot, and the feet the word immediately dominates
  are the maximal ones.
* `gen` lists the parsings of a word into unfooted syllables and unary, binary and ternary feet
  with heads foot-initial and the adjunct on the right, the abstraction over headedness and
  primary stress under which the paper prints its tableaux. The grammars accordingly leave out
  the constraints on foot form and on the head foot, and a stratum is restricted to the
  constraints that remain. A candidate has at least one foot, as the paper's candidates have
  exactly one head foot; a word without feet violates no constraint on the word.

## TODO

* The paper's count of seven maximal feet under its three restrictions on GEN is not derived;
  `feet` lists the seven.
* The factorial typology over all sixteen constraints, 316 patterns in the paper's computation,
  is not reproduced. It needs the candidates with each foot form: a ternary foot violates one of
  the two constraints on the adjunct and a unary foot violates Iamb, so the constraints on foot
  form bear on the distribution of feet, and the single binary foot of Tunica is optimal only
  through them.
* The optima are stated at eight syllables, and at seven for Garawa, not at each length from two
  to eight.

## References

* [martinez-paricio-kager-2015]
* [mccarthy-2003]
* [ito-mester-2009]
-/

@[expose] public section

namespace MartinezParicioKager2015

open Prosody OptimalityTheory

/-! ### Foot projections -/

/-- A foot node. -/
abbrev IsFt (t : MetricalTree) : Prop := t.value.level = .ft

/-- A syllable node. -/
abbrev IsSyl (t : MetricalTree) : Prop := t.value.level = .syl

/-- (3): a non-minimal foot dominates a foot. -/
abbrev IsNonMinimal (t : MetricalTree) : Prop := IsFt t ∧ ∃ c ∈ t.children, IsFt c

/-- (3): a minimal foot dominates no foot. -/
abbrev IsMinimal (t : MetricalTree) : Prop := IsFt t ∧ ∀ c ∈ t.children, ¬IsFt c

/-- A unary foot. -/
abbrev IsUnary (t : MetricalTree) : Prop := IsFt t ∧ t.children.length = 1

/-- A foot head, a strong syllable. -/
abbrev IsFootHead (t : MetricalTree) : Prop := IsSyl t ∧ t.value.isHead

/-! ### The constraints -/

/-- The loci of the constraints of (11) on the daughters of the word, without the head foot of
(11e). -/
inductive Locus
  /-- (11a): a maximal foot. -/
  | max
  /-- (11b): a foot both minimal and maximal. -/
  | min
  /-- (11c): a non-minimal foot. -/
  | nonMin
  /-- (11d): a unary foot. -/
  | unary
  /-- (11f): an unfooted syllable, the locus of Chain. -/
  | syl
  deriving DecidableEq, Fintype

/-- The daughters of the word that are loci of a kind. -/
def Locus.Holds : Locus → MetricalTree → Prop
  | .max => IsFt
  | .min => IsMinimal
  | .nonMin => IsNonMinimal
  | .unary => IsUnary
  | .syl => IsSyl

instance : ∀ k : Locus, DecidablePred k.Holds
  | .max | .min | .nonMin | .unary | .syl => by unfold Locus.Holds; infer_instance

/-- (11): Align-L/R([locus]ω, Ft, ω), one violation for each locus among the daughters of the
word that some foot lies between it and the edge `e`. -/
def align (k : Locus) (e : Edge) : Constraint MetricalTree :=
  fun t ↦ Constraint.intervened k.Holds IsFt e t.children

-- A word without feet has no separators, so it satisfies every constraint of (11).
theorem align_of_forall_not_isFt (k : Locus) (e : Edge) {t : MetricalTree}
    (h : ∀ c ∈ t.children, ¬IsFt c) : align k e t = 0 :=
  Constraint.intervened_eq_zero _ e h

/-- Align-max counts the feet of the word beyond the first, at either edge. -/
theorem align_max (e : Edge) (t : MetricalTree) :
    align .max e t = (t.children.countP fun c ↦ IsFt c) - 1 :=
  Constraint.intervened_self IsFt e t.children

/-- At either edge the violations of Align-min and Align-non-min sum to those of Align-max. -/
theorem align_min_add_align_nonMin (e : Edge) (t : MetricalTree) :
    align .min e t + align .nonMin e t = align .max e t :=
  Constraint.intervened_add_intervened IsFt IsFt e t.children
    (fun x ↦ ⟨fun h ↦ (em (∃ c ∈ x.children, IsFt c)).elim (fun hc ↦ .inr ⟨h, hc⟩)
      fun hc ↦ .inl ⟨h, fun c hm hf ↦ hc ⟨c, hm, hf⟩⟩, fun h ↦ h.elim And.left And.left⟩)
    fun _ hp ⟨_, c, hm, hf⟩ ↦ hp.2 c hm hf

-- The mirror image of a word exchanges the left and the right constraints.
theorem align_reverse (k : Locus) (e : Edge) (a : MetricalTree.Label) (ds : List MetricalTree) :
    align k e (.node a ds.reverse) = align k e.swap (.node a ds) :=
  Constraint.intervened_reverse _ _ e ds

/-- The feet of a tree at every depth. -/
def footNodes (t : MetricalTree) : List MetricalTree := t.subtrees.filter fun s ↦ IsFt s

/-- (18a): Trochee, one violation for each foot head that is not initial in its foot. -/
def trochee : Constraint MetricalTree := fun t ↦
  ((footNodes t).map fun f ↦ f.children.tail.countP fun c ↦ IsFootHead c).sum

/-- (18b): Iamb, one violation for each foot head that is initial in its foot. -/
def iamb : Constraint MetricalTree := fun t ↦
  ((footNodes t).map fun f ↦ (f.children.take 1).countP fun c ↦ IsFootHead c).sum

/-- (18c): Align-L/R(Ft-min, σ, Ft-non-min), Trochee-non-min on the left and Iamb-non-min on the
right: one violation for each minimal foot that a syllable separates from the edge of the foot
containing it. -/
def alignAdjunct (e : Edge) : Constraint MetricalTree := fun t ↦
  ((footNodes t).map fun f ↦ Constraint.intervened IsMinimal IsSyl e f.children).sum

/-! ### Feet -/

/-- A layered foot: a weak syllable adjoined at the edge `e` of a foot, which heads the result. -/
def adjoin (e : Edge) (f : Foot ℕ) (main : Bool := false) : MetricalTree :=
  .ft main (e.orient [.σ, f.toProsTree id true])

/-- (6): the seven maximal feet, four layered, two binary and one unary. -/
def feet : List MetricalTree :=
  [adjoin .right (.trochee 0 0), adjoin .right (.iamb 0 0), adjoin .left (.trochee 0 0),
    adjoin .left (.iamb 0 0), (Foot.trochee 0 0).toProsTree id, (Foot.iamb 0 0).toProsTree id,
    (Foot.monosyllable 0).toProsTree id]

-- (5b): each of the seven is a well-formed foot with at most one layer of recursion.
theorem isFoot_feet : ∀ f ∈ feet,
    IsFoot f ∧ nonrecursivity .ft f = if IsNonMinimal f then 1 else 0 := by
  decide

-- (19)
theorem trochee_add_iamb : ∀ f ∈ feet, trochee f + iamb f = 1 := by decide

-- (19)
theorem footForm_marks (e : Edge) :
    trochee (adjoin e (.trochee 0 0)) = 0 ∧ trochee (adjoin e (.iamb 0 0)) = 1 ∧
      iamb ((Foot.monosyllable 0).toProsTree id) = 1 := by
  cases e <;> decide

-- (19)
theorem alignAdjunct_adjoin (e : Edge) (f : Foot ℕ) (hf : f = .trochee 0 0 ∨ f = .iamb 0 0) :
    alignAdjunct e (adjoin e f) = 1 ∧ alignAdjunct e.swap (adjoin e f) = 0 := by
  rcases hf with rfl | rfl <;> cases e <;> decide

-- (19)
theorem alignAdjunct_minimal : ∀ f ∈ feet, IsMinimal f → ∀ e, alignAdjunct e f = 0 := by
  decide

/-! ### Words -/

/-- A unary foot `(σ́)`. -/
def una : MetricalTree := (Foot.monosyllable 0).toProsTree id

/-- A binary foot `(σ́σ)`. -/
def bin : MetricalTree := (Foot.trochee 0 0).toProsTree id

/-- A ternary foot `((σ́σ)σ)`. -/
def ter : MetricalTree := adjoin .right (.trochee 0 0)

/-- A word over feet and unfooted syllables. -/
def word (ds : List MetricalTree) : MetricalTree := .om false ds

/-- The parsings of `n` syllables into unfooted syllables and unary, binary and ternary feet. -/
def gen : ℕ → List (List MetricalTree)
  | 0 => [[]]
  | 1 => [[.σ], [una]]
  | 2 => [[.σ, .σ], [.σ, una], [una, .σ], [una, una], [bin]]
  | n + 3 => (gen (n + 2)).flatMap (fun w ↦ [.σ :: w, una :: w]) ++
      (gen (n + 1)).map (bin :: ·) ++ (gen n).map (ter :: ·)

example : IsWord (word [ter, ter, .σ, .σ]) ∧ noRec (word [ter, ter, .σ, .σ]) = 2 := by decide

-- (9)
theorem align_max_left :
    [word [bin, bin, bin], word [ter, ter], word [bin, .σ, .σ, .σ, .σ]].map (align .max .left) =
      [2, 1, 0] := by
  decide

-- (17)
theorem align_unary_marks :
    [word [bin, bin, bin, una], word [bin, una, bin, bin], word [una, bin, bin, bin],
        word [una, .σ, una, bin, bin]].map (fun w ↦ (align .unary .right w, align .unary .left w)) =
      [(0, 1), (1, 1), (1, 0), (2, 1)] := by
  decide

-- (16a.ii)
theorem align_nonMin_marks :
    (align .nonMin .left (word [ter, ter, bin]), align .nonMin .right (word [ter, ter, bin]),
        align .min .left (word [ter, ter, bin]), align .min .right (word [ter, ter, bin])) =
      (1, 2, 1, 0) := by
  decide

/-! ### Optima over every parsing -/

/-- The candidates for a word of `n` syllables: its parsings with at least one foot. -/
def candidates (n : ℕ) : Finset MetricalTree :=
  (((gen n).filter fun w ↦ ∃ f ∈ w, IsFt f).map word).toFinset

/-- The candidates of each word length with their marks on the constraints of (11). -/
def system : ConstraintSystem ℕ MetricalTree (Locus × Edge) where
  gen := candidates
  marks _ t c := align c.fst c.snd t

private theorem picksAt_of_gen {s n : ℕ} {stratumOf : Locus × Edge → Fin s}
    {w : List MetricalTree} {σ : Ranking.Enumeration (Locus × Edge) 10}
    (hσ : σ.IsLinearExtension (stratified stratumOf Eq))
    (hw : w ∈ (gen n).filter fun w ↦ ∃ f ∈ w, IsFt f)
    (h : ∀ v ∈ gen n, (∃ f ∈ v, IsFt f) → v ≠ w → ∃ k : Fin s,
      (∀ c, stratumOf c < k → align c.fst c.snd (word w) = align c.fst c.snd (word v)) ∧
      (∀ c, stratumOf c = k → align c.fst c.snd (word w) ≤ align c.fst c.snd (word v)) ∧
      ∃ c, stratumOf c = k ∧ align c.fst c.snd (word w) < align c.fst c.snd (word v)) :
    system.PicksAt σ n (word w) :=
  picksAt_stratified_of_forall_le hσ (List.mem_toFinset.2 (List.mem_map.2 ⟨w, hw, rfl⟩))
    fun d hd hne ↦ by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hd)
      obtain ⟨hv, hf⟩ := List.mem_filter.1 hv
      exact h v hv (of_decide_eq_true hf) fun e ↦ hne (e ▸ rfl)

/-- (32): the strata for Cayuvava, Chain-R and the alignment of non-recursive and unary feet
over Chain-L over the rest. -/
def cayuvava : Locus × Edge → Fin 3
  | (.syl, .right) | (.min, _) | (.unary, _) => 0
  | (.syl, .left) => 1
  | (.max, _) | (.nonMin, _) => 2

/-- (30a): the strata for Chugach and Estonian, both Chain constraints on top and Align-R-min
over Align-L-min. -/
def chugach : Locus × Edge → Fin 4
  | (.syl, _) | (.unary, _) => 0
  | (.max, _) | (.min, .right) => 1
  | (.nonMin, _) => 2
  | (.min, .left) => 3

/-- (27a): the strata for Garawa, both Chain constraints and Align-L-non-min on top. -/
def garawa : Locus × Edge → Fin 2
  | (.syl, _) | (.nonMin, .left) | (.unary, _) => 0
  | (.max, _) | (.nonMin, .right) | (.min, _) => 1

variable {σ : Ranking.Enumeration (Locus × Edge) 10}

/-- (14): under every ranking refining the strata for Cayuvava an eight-syllable word is parsed
into two ternary feet and two unfooted syllables at the right edge. -/
theorem cayuvava_optimum (hσ : σ.IsLinearExtension (stratified cayuvava Eq)) :
    system.PicksAt σ 8 (word [ter, ter, .σ, .σ]) :=
  picksAt_of_gen hσ (by decide +kernel) (by decide +kernel)

/-- (15): under every ranking refining the strata for Chugach and Estonian the parse is
exhaustive, and the two syllables that ternary feet leave over form a binary foot. -/
theorem chugach_optimum (hσ : σ.IsLinearExtension (stratified chugach Eq)) :
    system.PicksAt σ 8 (word [ter, ter, bin]) :=
  picksAt_of_gen hσ (by decide +kernel) (by decide +kernel)

/-- (16): under every ranking refining the strata for Garawa an even-parity word is parsed into
binary feet, and an odd-parity word takes a single ternary foot at the left edge. -/
theorem garawa_optimum (hσ : σ.IsLinearExtension (stratified garawa Eq)) :
    system.PicksAt σ 8 (word [bin, bin, bin, bin]) ∧ system.PicksAt σ 7 (word [ter, bin, bin]) :=
  ⟨picksAt_of_gen hσ (by decide +kernel) (by decide +kernel),
    picksAt_of_gen hσ (by decide +kernel) (by decide +kernel)⟩

end MartinezParicioKager2015
