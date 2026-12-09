module

public import Linglib.Phonology.Prosody.Foot
public import Linglib.Phonology.Prosody.Word
public import Linglib.Phonology.OptimalityTheory.Constraint.NonIntervention
public import Linglib.Phonology.OptimalityTheory.PartiallyOrderedConstraints
public import Linglib.Data.Examples.MartinezParicioKager2015
public import Linglib.Data.Languages
public import Mathlib.Data.List.Sections
import Mathlib.Tactic.IntervalCases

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

The paper gives each language's grammar as strata of constraints. Over every parsing of a word
of two to eight syllables into the paper's seven feet and unfooted syllables, and under every
ranking that refines the strata, the grammar of Cayuvava selects ternary feet from the left with
one or two unfooted syllables left over, that of Chugach and Estonian replaces the leftover with
one or two binary feet, and that of Garawa gives binary feet, with one ternary foot at the left
edge in odd parity.

The grammar chooses the shape of the feet apart from their distribution. The constraints on
distribution see a daughter of the word only through its size, and each constraint on foot form
is a sum over the feet, so the marks of a word are those of its pattern of sizes together with
those of each of its feet. Where one shape of each size is best on the constraints on foot form,
a word is no better than the word of its pattern with those shapes, and the optimum is found
among the patterns.

The optima are compared with the stresses of the Cayuvava and Chugach words the paper opens
with. The strata for Chugach select words with the attested stresses, and so do the strata for
Cayuvava once left and right are exchanged, since Cayuvava counts its ternary feet from the
right edge of the word.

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
* `gen` lists the parsings of a word into unfooted syllables and the seven feet, as the patterns
  of sizes with every choice of a shape for each foot, and with no foot marked as the head of
  the word. The paper's rankings for the patterns of foot distribution
  leave out the two constraints on the head foot, and so does the constraint set here. A
  candidate has at least one foot, as the paper's candidates have exactly one head foot; a word
  without feet violates no constraint on the word.
* The paper's patterns abstract over mirror images and over the headedness of feet, and its
  ranking for the strictly ternary pattern is the one with ternary feet at the left edge.
  `cayuvavaRight` is that ranking with left and right exchanged in Chain and in the constraints
  on the adjunct, which puts dactyls at the right edge; the stresses of the Cayuvava words are
  compared with its optima.
* The tableaux of the paper's second section abstract over foot form, with heads foot-initial
  and the adjunct on the right; their marks are checked on words over `una`, `bin` and `ter`.

## TODO

* The paper's count of seven maximal feet under its three restrictions on GEN is not derived;
  `feet` lists the seven.
* The factorial typology over all sixteen constraints, 316 patterns in the paper's computation,
  is not reproduced.
* The optima are stated for words of two to eight syllables, the lengths of the paper's
  computation, and not for every length.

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

-- Align-max counts the feet of the word beyond the first, at either edge.
theorem align_max (e : Edge) (t : MetricalTree) :
    align .max e t = (t.children.countP fun c ↦ IsFt c) - 1 :=
  Constraint.intervened_self IsFt e t.children

-- At either edge the violations of Align-min and Align-non-min sum to those of Align-max.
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

/-- (6a): the four layered feet. -/
def ternary : List MetricalTree :=
  [adjoin .right (.trochee 0 0), adjoin .right (.iamb 0 0), adjoin .left (.trochee 0 0),
    adjoin .left (.iamb 0 0)]

/-- (6b): the two binary feet. -/
def binary : List MetricalTree := [(Foot.trochee 0 0).toProsTree id, (Foot.iamb 0 0).toProsTree id]

/-- (6c): the unary foot `(σ́)`. -/
def una : MetricalTree := (Foot.monosyllable 0).toProsTree id

/-- (6): the seven maximal feet, four layered, two binary and one unary. -/
def feet : List MetricalTree := ternary ++ binary ++ [una]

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

/-- A binary foot `(σ́σ)`. -/
def bin : MetricalTree := (Foot.trochee 0 0).toProsTree id

/-- A ternary foot `((σ́σ)σ)`. -/
def ter : MetricalTree := adjoin .right (.trochee 0 0)

/-- A word over feet and unfooted syllables. -/
def word (ds : List MetricalTree) : MetricalTree := .om false ds

/-- The sizes of the daughters of the word: an unfooted syllable, or a unary, binary or ternary
foot. A string of sizes is a pattern of foot distribution. -/
inductive Size
  /-- An unfooted syllable. -/
  | syl
  /-- A unary foot. -/
  | unary
  /-- A binary foot. -/
  | binary
  /-- A ternary foot, a binary foot with an adjoined syllable. -/
  | ternary
  deriving DecidableEq, Fintype

/-- The daughters of a size: the syllable, or the feet of (6) with that many syllables. -/
def shapes : Size → List MetricalTree
  | .syl => [.σ]
  | .unary => [una]
  | .binary => binary
  | .ternary => ternary

/-- The patterns of `n` syllables. -/
def patterns : ℕ → List (List Size)
  | 0 => [[]]
  | 1 => [[.syl], [.unary]]
  | 2 => (patterns 1).flatMap (fun p ↦ [.syl :: p, .unary :: p]) ++ [[.binary]]
  | n + 3 => (patterns (n + 2)).flatMap (fun p ↦ [.syl :: p, .unary :: p]) ++
      (patterns (n + 1)).map (.binary :: ·) ++ (patterns n).map (.ternary :: ·)

/-- The parsings of `n` syllables into unfooted syllables and the seven feet: each pattern, with
every choice of a shape for each foot. -/
def gen (n : ℕ) : List (List MetricalTree) :=
  (patterns n).flatMap fun p ↦ (p.map shapes).sections

theorem mem_gen {n : ℕ} {v : List MetricalTree} :
    v ∈ gen n ↔ ∃ p ∈ patterns n, List.Forall₂ (fun t c ↦ t ∈ shapes c) v p := by
  simp [gen, List.mem_sections, List.forall₂_map_right_iff]

/-- The daughters of a pattern whose binary feet have the shape `b` and ternary feet `t`. -/
def fill (b t : MetricalTree) : Size → MetricalTree
  | .syl => .σ
  | .unary => una
  | .binary => b
  | .ternary => t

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

/-- The constraints of the paper's rankings: those of (11) without the head foot, and the four
of (18). -/
inductive Con
  /-- (11): alignment of a locus with an edge of the word. -/
  | align (k : Locus) (e : Edge)
  /-- (18a): Trochee. -/
  | trochee
  /-- (18b): Iamb. -/
  | iamb
  /-- (18c): Trochee-non-min at the left edge and Iamb-non-min at the right. -/
  | adjunct (e : Edge)
  deriving DecidableEq, Fintype

/-- The violations a constraint assigns. -/
def Con.eval : Con → Constraint MetricalTree
  | .align k e => MartinezParicioKager2015.align k e
  | .trochee => MartinezParicioKager2015.trochee
  | .iamb => MartinezParicioKager2015.iamb
  | .adjunct e => alignAdjunct e

/-- The candidates of each word length with their marks on the constraints. -/
def system : ConstraintSystem ℕ MetricalTree Con where
  gen := candidates
  marks _ t c := c.eval t

/-- The constraints, listed. -/
def Con.all : List Con :=
  [.align .max .left, .align .max .right, .align .min .left, .align .min .right,
    .align .nonMin .left, .align .nonMin .right, .align .unary .left, .align .unary .right,
    .align .syl .left, .align .syl .right, .trochee, .iamb, .adjunct .left, .adjunct .right]

/-! ### Foot form and foot distribution

The constraints of (11) see a daughter of the word only through its size, and each constraint of
(18) is a sum over the feet. So the marks of a word are those of its pattern on (11) together
with the marks of each foot on (18), and a grammar chooses the shape of each foot apart from the
pattern. -/

/-- The marks of a daughter of the word on the constraints on foot form of (18), with none on
the others. -/
def form (d : MetricalTree) : Con → ℕ
  | .align _ _ => 0
  | c => c.eval d

/-- The marks of a word on the constraints of (11), with none on the others. -/
def dist (v : List MetricalTree) : Con → ℕ
  | .align k e => align k e (word v)
  | _ => 0

private theorem sum_footNodes_word (g : MetricalTree → ℕ) (v : List MetricalTree) :
    ((footNodes (word v)).map g).sum = (v.map fun d ↦ ((footNodes d).map g).sum).sum := by
  rw [show footNodes (word v) = v.flatMap footNodes by
    simp [footNodes, word, MetricalTree.om, List.filter_flatMap]; rfl]
  induction v with
  | nil => rfl
  | cons d v ih => simp [ih]

-- The marks of a word are those on (11) together with those of each daughter on (18).
theorem eval_word (v : List MetricalTree) :
    (fun c : Con ↦ c.eval (word v)) = dist v + (v.map form).sum := by
  funext c
  have hs : (v.map form).sum c = (v.map fun d ↦ form d c).sum := by
    simpa [Function.comp_def] using
      map_list_sum (Pi.evalAddMonoidHom (fun _ : Con ↦ ℕ) c) (v.map form)
  rw [Pi.add_apply, hs]
  cases c with
  | align k e => simp [dist, form, Con.eval]
  | trochee => simpa [dist, form, Con.eval, trochee] using sum_footNodes_word _ v
  | iamb => simpa [dist, form, Con.eval, iamb] using sum_footNodes_word _ v
  | adjunct e => simpa [dist, form, Con.eval, alignAdjunct] using sum_footNodes_word _ v

-- The shapes of one size are alike to the constraints of (11).
theorem dist_congr {v v' : List MetricalTree} {p : List Size}
    (h : List.Forall₂ (fun t c ↦ t ∈ shapes c) v p)
    (h' : List.Forall₂ (fun t c ↦ t ∈ shapes c) v' p) : dist v = dist v' := by
  have key : ∀ c, ∀ t ∈ shapes c, ∀ t' ∈ shapes c, ∀ k : Locus,
      (k.Holds t ↔ k.Holds t') ∧ (IsFt t ↔ IsFt t') := by decide
  funext c
  cases c with
  | align k e =>
    have rel {v v' : List MetricalTree} {p : List Size}
        (h : List.Forall₂ (fun t c ↦ t ∈ shapes c) v p) :
        List.Forall₂ (fun t c ↦ t ∈ shapes c) v' p →
          List.Forall₂ (fun x y ↦ (k.Holds x ↔ k.Holds y) ∧ (IsFt x ↔ IsFt y)) v v' := by
      induction h generalizing v' with
      | nil => rintro ⟨⟩; exact .nil
      | cons ht _ ih => rintro (_ | ⟨ht', h'⟩); exact .cons (key _ _ ht _ ht' k) (ih h')
    exact Constraint.intervened_congr (rel h h')
  | _ => rfl

variable {s : ℕ} {stratumOf : Con → Fin s}

/-- Where one shape of each size is stratally best on the constraints on foot form, a word is
either the word of its pattern with those shapes or stratally worse than it. -/
theorem eq_or_stratalMarks_lt {foot : Size → MetricalTree} (hmem : ∀ c, foot c ∈ shapes c)
    (hfoot : ∀ c, ∀ t ∈ shapes c, t ≠ foot c →
      stratalMarks stratumOf (form (foot c)) < stratalMarks stratumOf (form t))
    {v : List MetricalTree} {p : List Size} (h : List.Forall₂ (fun t c ↦ t ∈ shapes c) v p) :
    v = p.map foot ∨ stratalMarks stratumOf (fun c ↦ c.eval (word (p.map foot))) <
      stratalMarks stratumOf fun c ↦ c.eval (word v) := by
  have h' : List.Forall₂ (fun t c ↦ t ∈ shapes c) (p.map foot) p :=
    List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun c _ ↦ hmem c)
  rw [eval_word, eval_word, map_add, map_add, map_list_sum, map_list_sum, dist_congr h' h,
    List.map_map, List.map_map, List.map_map]
  suffices key : v = p.map foot ∨ (p.map ((stratalMarks stratumOf ∘ form) ∘ foot)).sum <
      (v.map (stratalMarks stratumOf ∘ form)).sum from
    key.imp_right (add_lt_add_iff_left _).2
  clear h'
  induction h with
  | nil => exact .inl rfl
  | @cons t c v p ht _ ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    by_cases htc : t = foot c
    · subst htc
      exact ih.imp (congrArg _) (add_lt_add_iff_left _).2
    · refine .inr (add_lt_add_of_lt_of_le (hfoot c t ht htc) ?_)
      rcases ih with rfl | h
      · rw [List.map_map]
      · exact h.le

private theorem picksAt_of_patterns {n : ℕ} {σ : Ranking.Enumeration Con 14} {b t : MetricalTree}
    {p : List Size} (hσ : σ.IsLinearExtension (stratified stratumOf Eq))
    (hfoot : ∀ c, fill b t c ∈ shapes c ∧ ∀ d ∈ shapes c, d ≠ fill b t c →
      Tableau.dominatesFrom form stratumOf Con.all (fill b t c) d 0 s = true)
    (hp : ((patterns n).elem p && p.any (· != .syl)) = true)
    (h : ((patterns n).all fun q ↦ q == p || q.all (· == .syl) ||
      (system.marks n).dominatesFrom stratumOf Con.all (word (p.map (fill b t)))
        (word (q.map (fill b t))) 0 s) = true) :
    system.PicksAt σ n (word (p.map (fill b t))) := by
  have hall : ∀ x, x ∈ Con.all := by decide
  have hp : p ∈ patterns n ∧ ∃ c ∈ p, c ≠ .syl := by simpa using hp
  have hft : ∀ c, ∀ d ∈ shapes c, IsFt d ↔ c ≠ .syl := by decide
  have hmem (c : Size) : fill b t c ∈ shapes c := (hfoot c).1
  have hfoot' {v : List MetricalTree} {q : List Size}
      (hv : List.Forall₂ (fun t c ↦ t ∈ shapes c) v q) :=
    eq_or_stratalMarks_lt (stratumOf := stratumOf) hmem (fun c d hd hne ↦
      Tableau.stratalMarks_lt_of_dominatesFrom hall ((hfoot c).2 d hd hne)) hv
  have hfeet {v : List MetricalTree} {q : List Size}
      (hv : List.Forall₂ (fun t c ↦ t ∈ shapes c) v q) :
      (∃ f ∈ v, IsFt f) ↔ ∃ c ∈ q, c ≠ .syl := by
    induction hv with
    | nil => simp
    | cons hd _ ih => simp only [List.exists_mem_cons_iff, ih, hft _ _ hd]
  have hp' : List.Forall₂ (fun t c ↦ t ∈ shapes c) (p.map (fill b t)) p :=
    List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun c _ ↦ hmem c)
  refine picksAt_stratified_of_dominates hσ (List.mem_toFinset.2 (List.mem_map.2
    ⟨_, List.mem_filter.2 ⟨mem_gen.2 ⟨p, hp.1, hp'⟩, decide_eq_true ((hfeet hp').2 hp.2)⟩, rfl⟩))
    fun d hd hne ↦ stratalMarks_lt_stratalMarks_iff.1 ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hd)
  obtain ⟨q, hq, hvq⟩ := mem_gen.1 (List.mem_filter.1 hv).1
  have hvf : ∃ c ∈ q, c ≠ .syl := (hfeet hvq).1 (of_decide_eq_true (List.mem_filter.1 hv).2)
  by_cases hqp : q = p
  · subst hqp
    exact (hfoot' hvq).resolve_left fun e ↦ hne (e ▸ rfl)
  · have hq' := List.all_eq_true.1 h q hq
    have hsyl : q.all (· == .syl) = false := by simpa using hvf
    simp only [beq_eq_false_iff_ne.2 hqp, hsyl, Bool.false_or] at hq'
    have hlt := Tableau.stratalMarks_lt_of_dominatesFrom hall hq'
    rcases hfoot' hvq with rfl | h'
    · exact hlt
    · exact hlt.trans h'

/-- (32): the strata for Cayuvava, with Chain-R, the alignment of non-recursive and unary feet,
Trochee and Iamb-non-min over Chain-L over the rest. -/
def cayuvava : Con → Fin 3
  | .align .syl .right | .align .min _ | .align .unary _ | .trochee | .adjunct .right => 0
  | .align .syl .left => 1
  | .align .max _ | .align .nonMin _ | .iamb | .adjunct .left => 2

/-- The strata of (32) with left and right exchanged in Chain and in the constraints on the
adjunct: Chain-L, the alignment of non-recursive and unary feet, Trochee and Trochee-non-min over
Chain-R over the rest. -/
def cayuvavaRight : Con → Fin 3
  | .align .syl .left | .align .min _ | .align .unary _ | .trochee | .adjunct .left => 0
  | .align .syl .right => 1
  | .align .max _ | .align .nonMin _ | .iamb | .adjunct .right => 2

/-- (30a): the strata for Chugach and Estonian, with both Chain constraints, Iamb and
Trochee-non-min on top and Align-R-min over Align-L-min. -/
def chugach : Con → Fin 4
  | .align .syl _ | .align .unary _ | .iamb | .adjunct .left => 0
  | .align .max _ | .align .min .right | .trochee => 1
  | .align .nonMin _ | .adjunct .right => 2
  | .align .min .left => 3

/-- (27a): the strata for Garawa, with both Chain constraints, Align-L-non-min, Trochee and
Trochee-non-min on top. -/
def garawa : Con → Fin 2
  | .align .syl _ | .align .nonMin .left | .align .unary _ | .trochee | .adjunct .left => 0
  | .align .max _ | .align .nonMin .right | .align .min _ | .iamb | .adjunct .right => 1

/-- Table X: ternary feet `(σ(σ́σ))` from the left edge, and the one or two syllables left over
unfooted. -/
def cayuvavaParse (n : ℕ) : List MetricalTree :=
  (if n = 2 then [.binary] else .replicate (n / 3) .ternary ++ .replicate (n % 3) .syl).map
    (fill bin (adjoin .left (.trochee 0 0)))

/-- Ternary feet `((σ́σ)σ)` from the right edge, and the one or two syllables left over unfooted
at the left edge. -/
def cayuvavaRightParse (n : ℕ) : List MetricalTree :=
  (if n = 2 then [.binary] else .replicate (n % 3) .syl ++ .replicate (n / 3) .ternary).map
    (fill bin ter)

/-- Table VIII: ternary feet `((σσ́)σ)` from the left edge, closed by one binary foot `(σσ́)`
for two syllables left over and by two for four. -/
def chugachParse (n : ℕ) : List MetricalTree :=
  (.replicate ((n - 2 * ((3 - n % 3) % 3)) / 3) .ternary ++
    .replicate ((3 - n % 3) % 3) .binary : List Size).map
    (fill ((Foot.iamb 0 0).toProsTree id) (adjoin .right (.iamb 0 0)))

/-- Binary feet `(σ́σ)`, after one ternary foot `((σ́σ)σ)` at the left edge in odd parity. -/
def garawaParse (n : ℕ) : List MetricalTree :=
  (.replicate (n % 2) .ternary ++ .replicate ((n - 3 * (n % 2)) / 2) .binary : List Size).map
    (fill bin ter)

variable {σ : Ranking.Enumeration Con 14}

/-- Under every ranking refining the strata for Cayuvava, a word of two to eight syllables is
parsed into ternary feet from the left, with one or two syllables left unfooted at the right
edge. -/
theorem cayuvava_optimum (hσ : σ.IsLinearExtension (stratified cayuvava Eq)) :
    ∀ n ∈ Finset.Icc 2 8, system.PicksAt σ n (word (cayuvavaParse n)) := by
  intro n hn
  obtain ⟨h₂, h₈⟩ := Finset.mem_Icc.1 hn
  interval_cases n <;>
    exact picksAt_of_patterns hσ (by decide) (by decide +kernel) (by decide +kernel)

theorem cayuvavaRight_optimum (hσ : σ.IsLinearExtension (stratified cayuvavaRight Eq)) :
    ∀ n ∈ Finset.Icc 2 8, system.PicksAt σ n (word (cayuvavaRightParse n)) := by
  intro n hn
  obtain ⟨h₂, h₈⟩ := Finset.mem_Icc.1 hn
  interval_cases n <;>
    exact picksAt_of_patterns hσ (by decide) (by decide +kernel) (by decide +kernel)

/-- Under every ranking refining the strata for Chugach and Estonian, a word of two to eight
syllables is parsed exhaustively into ternary feet from the left, closed by one or two binary
feet. -/
theorem chugach_optimum (hσ : σ.IsLinearExtension (stratified chugach Eq)) :
    ∀ n ∈ Finset.Icc 2 8, system.PicksAt σ n (word (chugachParse n)) := by
  intro n hn
  obtain ⟨h₂, h₈⟩ := Finset.mem_Icc.1 hn
  interval_cases n <;>
    exact picksAt_of_patterns hσ (by decide) (by decide +kernel) (by decide +kernel)

/-- Under every ranking refining the strata for Garawa, a word of two to eight syllables is
parsed into binary feet, with a single ternary foot at the left edge in odd parity. -/
theorem garawa_optimum (hσ : σ.IsLinearExtension (stratified garawa Eq)) :
    ∀ n ∈ Finset.Icc 2 8, system.PicksAt σ n (word (garawaParse n)) := by
  intro n hn
  obtain ⟨h₂, h₈⟩ := Finset.mem_Icc.1 hn
  interval_cases n <;>
    exact picksAt_of_patterns hσ (by decide) (by decide +kernel) (by decide +kernel)

/-! ### Attested stress -/

/-- The stressed syllables of a tree, counted from one at the left edge. -/
def stresses (t : MetricalTree) : List ℕ :=
  ((t.subtrees.filter fun s ↦ IsSyl s).zipIdx 1).filterMap fun p ↦
    if p.1.value.isHead then some p.2 else none

/-- The number of syllables a row records. -/
def Examples.Length.toNat : Examples.Length → ℕ
  | .five => 5
  | .six => 6
  | .seven => 7
  | .eight => 8

/-- The place of a syllable a row records as stressed, counted from one. -/
def Examples.Position.toNat : Examples.Position → ℕ
  | .first => 1
  | .second => 2
  | .third => 3
  | .fourth => 4
  | .fifth => 5
  | .sixth => 6
  | .seventh => 7

/-- Strata select the stresses `l` for words of `n` syllables when every ranking refining them
picks a word with those stresses. -/
def Selects {s : ℕ} (stratumOf : Con → Fin s) (n : ℕ) (l : List ℕ) : Prop :=
  ∀ σ : Ranking.Enumeration Con 14, σ.IsLinearExtension (stratified stratumOf Eq) →
    ∃ w, system.PicksAt σ n w ∧ stresses w = l

/-- (1): each Cayuvava word has the stresses that the strata of (32) with the edges exchanged
select for its length, and each Chugach word those that the strata of (30a) select. -/
theorem attested_stress (x : Examples.Example) : ∃ n ∈ x.syllables,
    x.datum.language = .cayubaba ∧ Selects cayuvavaRight n.toNat (x.stress.map (·.toNat)) ∨
      x.datum.language = .chugach ∧ Selects chugach n.toNat (x.stress.map (·.toNat)) := by
  cases x
  case ex_1a_3n => exact ⟨_, rfl, .inl ⟨by decide, fun _ hσ ↦
    ⟨_, cayuvavaRight_optimum hσ 6 (by decide), by decide⟩⟩⟩
  case ex_1a_3n1 => exact ⟨_, rfl, .inl ⟨by decide, fun _ hσ ↦
    ⟨_, cayuvavaRight_optimum hσ 7 (by decide), by decide⟩⟩⟩
  case ex_1a_3n2 => exact ⟨_, rfl, .inl ⟨by decide, fun _ hσ ↦
    ⟨_, cayuvavaRight_optimum hσ 8 (by decide), by decide⟩⟩⟩
  case ex_1b_3n => exact ⟨_, rfl, .inr ⟨by decide, fun _ hσ ↦
    ⟨_, chugach_optimum hσ 6 (by decide), by decide⟩⟩⟩
  case ex_1b_3n1 => exact ⟨_, rfl, .inr ⟨by decide, fun _ hσ ↦
    ⟨_, chugach_optimum hσ 7 (by decide), by decide⟩⟩⟩
  case ex_1b_3n2 => exact ⟨_, rfl, .inr ⟨by decide, fun _ hσ ↦
    ⟨_, chugach_optimum hσ 5 (by decide), by decide⟩⟩⟩

end MartinezParicioKager2015
