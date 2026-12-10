module

public import Linglib.Phonology.Segmental.Basic

/-!
# Stanley 1967: redundancy rules and the use of blanks

A dictionary matrix leaves redundant feature values blank, and redundancy rules fill them in. A
rule has a structural description and a structural change, both incompletely specified matrices,
and applied to a matrix $M$ it adds or changes values until $M$ includes the change. For a
description $D$ and a matrix $M$ there are three cases: $D$ is a sub-matrix of $M$, so that $M$
has every value $D$ has; $D$ is distinct from $M$, so that some feature has opposite values in
the two; or neither, and the two are incomparable. A rule applies in the first case and fails in
the second. In the third it fails under the sub-matrix interpretation of rule application and
applies under the distinctness interpretation.

Under either interpretation ordered rules can tell a blank from both values of a feature. Four
rules under the sub-matrix interpretation, and three under the distinctness interpretation, send
the matrices that are blank, plus and minus for one feature to three matrices that are pairwise
distinct, although the blank matrix is a sub-matrix of the other two. A grammar is well-formed
for a dictionary matrix when no rule meets a matrix that its description is incomparable with.
The two interpretations then give the same derivation, and every grammar is well-formed for a
fully specified matrix.

## Implementation notes

A rule here rewrites one column, and its description and change are not required to be disjoint.
Incomparability is stated for a description and a matrix, as the description being neither a
sub-matrix of the matrix nor distinct from it. The features of the examples are any distinct
features.

## TODO

Rules over several columns, the distinctness condition and the true generalization condition on
grammars, and the morpheme structure conditions that replace rules are not formalized.

## References

* [stanley-1967]
-/

@[expose] public section

namespace Stanley1967

open Phonology Segment

/-- A redundancy rule on one column, with its structural description and structural change. -/
structure Rule where
  /-- The structural description. -/
  description : Segment
  /-- The structural change. -/
  change : Segment

variable {R : Rule} {Rs : List Rule} {M D : Segment} {f g h : Feature}

/-- (3): a description and a matrix are incomparable when the description is neither a
sub-matrix of the matrix nor distinct from it. -/
def Incomparable (D M : Segment) : Prop := ¬ D ≤ M ∧ BddAbove ({D, M} : Set Segment)

instance : Decidable (Incomparable D M) := inferInstanceAs (Decidable (_ ∧ _))

theorem not_incomparable_iff : ¬ Incomparable D M ↔ (D ≤ M ↔ BddAbove ({D, M} : Set Segment)) := by
  have : D ≤ M → BddAbove ({D, M} : Set Segment) := fun h ↦ ⟨M, by simp [upperBounds, h]⟩
  unfold Incomparable
  tauto

theorem not_incomparable_of_forall_ne_none (hM : ∀ f, M f ≠ none) : ¬ Incomparable D M :=
  not_incomparable_iff.2 (bddAbove_pair_iff_le hM).symm

namespace Rule

/-- The sub-matrix interpretation: a rule applies to the matrices its description is a
sub-matrix of. -/
def applySubMatrix (R : Rule) (M : Segment) : Segment :=
  if R.description ≤ M then R.change.or M else M

/-- The distinctness interpretation: a rule applies to the matrices its description is not
distinct from. -/
def applyDistinct (R : Rule) (M : Segment) : Segment :=
  if BddAbove ({R.description, M} : Set Segment) then R.change.or M else M

theorem applyDistinct_eq_applySubMatrix (h : ¬ Incomparable R.description M) :
    R.applyDistinct M = R.applySubMatrix M := by
  simp only [applyDistinct, applySubMatrix, not_incomparable_iff.1 h]

theorem applySubMatrix_apply_ne_none (hM : ∀ f, M f ≠ none) (f : Feature) :
    R.applySubMatrix M f ≠ none := by
  unfold applySubMatrix
  split_ifs
  · simp [hM f]
  · exact hM f

end Rule

/-- A grammar is well-formed for a matrix when, as its rules apply in order, no rule meets a
matrix that its description is incomparable with. -/
def WellFormed : List Rule → Segment → Prop
  | [], _ => True
  | R :: Rs, M => ¬ Incomparable R.description M ∧ WellFormed Rs (R.applySubMatrix M)

/-- In a well-formed grammar the two interpretations of rule application give the same
derivation. -/
theorem foldl_applyDistinct_eq_of_wellFormed (hW : WellFormed Rs M) :
    Rs.foldl (fun M R ↦ R.applyDistinct M) M = Rs.foldl (fun M R ↦ R.applySubMatrix M) M := by
  induction Rs generalizing M with
  | nil => rfl
  | cons R Rs ih =>
    rw [List.foldl_cons, List.foldl_cons, Rule.applyDistinct_eq_applySubMatrix hW.1]
    exact ih hW.2

/-- Every grammar is well-formed for a fully specified matrix. -/
theorem wellFormed_of_forall_ne_none (hM : ∀ f, M f ≠ none) : WellFormed Rs M := by
  induction Rs generalizing M with
  | nil => trivial
  | cons R Rs ih =>
    exact ⟨not_incomparable_of_forall_ne_none hM, ih (Rule.applySubMatrix_apply_ne_none hM)⟩

/-! ### Blanks as a third value -/

/-- The matrix with one value. -/
local notation "⟪" f ", " v "⟫" => Segment.setFeature (⊥ : Segment) f v

/-- (16), (17): four rules that make a blank a third value under the sub-matrix
interpretation. -/
def subMatrixRules (f g : Feature) : List Rule :=
  [⟨⊥, ⟪g, false⟫⟩, ⟨⟪f, true⟫, ⟪g, true⟫⟩, ⟨⟪f, false⟫, ⟪g, true⟫⟩, ⟨⟪g, false⟫, ⟪f, true⟫⟩]

/-- (20): three rules that make a blank a third value under the distinctness
interpretation. -/
def distinctRules (f g h : Feature) : List Rule :=
  [⟨⊥, ⟪g, false⟫.setFeature h false⟩, ⟨⟪f, true⟫, ⟪g, true⟫⟩, ⟨⟪f, false⟫, ⟪h, true⟫⟩]

/-- The derivation of a matrix by a grammar under the sub-matrix interpretation. -/
abbrev deriveSubMatrix (Rs : List Rule) (M : Segment) : Segment :=
  Rs.foldl (fun M R ↦ R.applySubMatrix M) M

/-- The derivation of a matrix by a grammar under the distinctness interpretation. -/
abbrev deriveDistinct (Rs : List Rule) (M : Segment) : Segment :=
  Rs.foldl (fun M R ↦ R.applyDistinct M) M

private theorem not_bddAbove_of_apply {s t : Segment} {v : Bool} (hs : s f = some v)
    (ht : t f = some (!v)) : ¬ BddAbove ({s, t} : Set Segment) := fun H ↦ by
  rcases bddAbove_pair_iff.1 H f with h | h | h <;> simp [hs, ht] at h

private theorem bddAbove_pair_bot (s : Segment) : BddAbove ({⊥, s} : Set Segment) :=
  ⟨s, by simp [upperBounds]⟩

/-- (19): under the sub-matrix interpretation the matrices blank, plus and minus for a feature
are derived as three pairwise distinct matrices. -/
theorem subMatrixRules_pairwise_distinct (hfg : f ≠ g) :
    ¬ BddAbove {deriveSubMatrix (subMatrixRules f g) ⊥,
      deriveSubMatrix (subMatrixRules f g) ⟪f, true⟫} ∧
    ¬ BddAbove {deriveSubMatrix (subMatrixRules f g) ⊥,
      deriveSubMatrix (subMatrixRules f g) ⟪f, false⟫} ∧
    ¬ BddAbove {deriveSubMatrix (subMatrixRules f g) ⟪f, true⟫,
      deriveSubMatrix (subMatrixRules f g) ⟪f, false⟫} := by
  have hgf := hfg.symm
  refine ⟨not_bddAbove_of_apply (f := g) (v := false) ?_ ?_,
    not_bddAbove_of_apply (f := f) (v := true) ?_ ?_,
    not_bddAbove_of_apply (f := f) (v := true) ?_ ?_⟩ <;>
  simp [subMatrixRules, Rule.applySubMatrix, *]

/-- Under the distinctness interpretation the matrices blank, plus and minus for a feature are
derived as three pairwise distinct matrices. -/
theorem distinctRules_pairwise_distinct (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) :
    ¬ BddAbove {deriveDistinct (distinctRules f g h) ⊥,
      deriveDistinct (distinctRules f g h) ⟪f, true⟫} ∧
    ¬ BddAbove {deriveDistinct (distinctRules f g h) ⊥,
      deriveDistinct (distinctRules f g h) ⟪f, false⟫} ∧
    ¬ BddAbove {deriveDistinct (distinctRules f g h) ⟪f, true⟫,
      deriveDistinct (distinctRules f g h) ⟪f, false⟫} := by
  have hgf := hfg.symm
  have hhf := hfh.symm
  have hhg := hgh.symm
  refine ⟨not_bddAbove_of_apply (f := h) (v := true) ?_ ?_,
    not_bddAbove_of_apply (f := g) (v := true) ?_ ?_,
    not_bddAbove_of_apply (f := g) (v := true) ?_ ?_⟩ <;>
  simp [distinctRules, Rule.applyDistinct, bddAbove_pair_setFeature_bot, bddAbove_pair_bot, *]

theorem not_wellFormed_subMatrixRules (hfg : f ≠ g) : ¬ WellFormed (subMatrixRules f g) ⊥ := by
  have hgf := hfg.symm
  simp [subMatrixRules, WellFormed, Incomparable, Rule.applySubMatrix,
    bddAbove_pair_setFeature_bot, *]

end Stanley1967
