module

public import Linglib.Morphology.Morph.Basic
public import Linglib.Syntax.Minimalist.Category
public import Linglib.Syntax.Skeleton
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Finset.Basic

/-!
# Distributed Morphology

Distributed Morphology builds words in the syntax and supplies their forms late. The syntax
combines abstract morphemes: roots, which have no category, and functional morphemes, bundles of
features, which bear the categories of the syntax, among them the categorizers *n*, *v* and *a*
with one of which every root combines. Head movement and the operations after syntax gather a root
and the heads above it into a complex head, and Vocabulary Insertion realizes its terminals,
choosing among Vocabulary Items by the Subset Principle.

This file defines those objects. A complex head `ComplexHead R H` is a root of type `R` with the
heads of type `H` adjoined above it, innermost first. Taking `R` to be `Root`, an index with no
form, follows the view that roots are inserted late like every other morpheme; taking it to be a
`Morpheme` whose exponent is already supplied follows the view that a root brings its phonology
into the syntax.

## Main definitions

* `DistributedMorphology.Root`: a root, individuated by an index alone.
* `DistributedMorphology.Cat`: the category of a terminal, a root's or a functional head's.
* `DistributedMorphology.Morpheme`: a terminal at PF, its features with the exponent Vocabulary
  Insertion substitutes for its variable Q.
* `DistributedMorphology.ComplexHead`: a root with the heads adjoined above it.
* `DistributedMorphology.ComplexHead.word`: the complex head after some steps of Merger.

## Implementation notes

The operations on complex heads are in their own files: the word tree of a complex head and its
surface order in `WordTree.lean`, Vocabulary Items and the Subset Principle in
`VocabularyInsertion/Basic.lean`, Vocabulary Insertion as a realization in `Realization.lean`,
insertion from the inside out in `VocabularyInsertion/InsideOut.lean`, the contexts rules read in
`Neighborhood.lean`, the locality of allomorphy and allosemy within words in `Locality.lean` and
across phrases in `PhrasalLocality.lean`, the configurations in which a Root is categorized and
the diagnostics that can tell them apart in `RootCategorization.lean`, the rules that change
terminals before insertion in `Impoverishment.lean`, `Fusion.lean` and `Spellout.lean`, gender on
*n* in `Gender.lean`, and contextual meaning in `Allosemy.lean`.

## References

* [halle-marantz-1993]
* [harley-2014]
* [embick-2015]
* [baker-1985]
* [kalin-bjorkman-etal-2026]
-/

@[expose] public section

namespace DistributedMorphology

open Morphology (Morph)

/-! ### Roots and categories -/

/-- A root is individuated by an arbitrary index alone, with deliberately no form or meaning, and
receives its form at Vocabulary Insertion. A different object from the comparative-concept root
`Morphology.Distributional.IsRoot`, which is a contentful morph. -/
@[ext]
structure Root where
  /-- The individuating index. -/
  index : Nat
  deriving DecidableEq, Repr

/-- Roots are their indices and nothing more. -/
def Root.equivNat : Root ≃ ℕ where
  toFun := Root.index
  invFun := Root.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The root inventory is unbounded, an open class. -/
instance : Infinite Root := Root.equivNat.infinite_iff.mpr inferInstance

/-- The category of a terminal of the syntax: a root, which has none of the syntax's categories, a
head of one of them, the categorizers `Minimalist.Cat.n`, `Minimalist.Cat.v` and `Minimalist.Cat.a`
among them, or a functional head that its source leaves unnamed, written F. -/
inductive Cat
  | root
  | head (c : Minimalist.Cat)
  | f
  deriving DecidableEq, Repr

/-! ### Morphemes -/

/-- A morpheme at PF carries its features, the value of its Q variable (`none` before Vocabulary
Insertion, the exponent after), and the side on which it is linearized. -/
@[ext]
structure Morpheme (F E : Type*) where
  /-- The synsem and diacritic features. -/
  feats : Finset F
  /-- The Q variable is `none` until an exponent is substituted for it. -/
  exp : Option E := none
  /-- The side of its host the morpheme is linearized on. -/
  side : Morph.Side := .after

namespace Morpheme

variable {F E : Type*}

/-- Morphemes are compared field by field, so two feature sets listed in different orders are
equal. -/
instance [DecidableEq F] [DecidableEq E] : DecidableEq (Morpheme F E) :=
  fun _ _ ↦ decidable_of_iff _ Morpheme.ext_iff.symm

/-- The morpheme has been realized. -/
def IsRealized (s : Morpheme F E) : Prop := s.exp.isSome

instance (s : Morpheme F E) : Decidable s.IsRealized := inferInstanceAs (Decidable (_ = true))

/-- Substitute the exponent for Q. -/
def realize (s : Morpheme F E) (e : E) : Morpheme F E := { s with exp := some e }

end Morpheme

/-! ### Complex heads -/

/-- A complex head is a root with the heads adjoined above it, innermost first. -/
structure ComplexHead (R H : Type*) where
  /-- The root. -/
  root : R
  /-- The heads above the root, innermost first. -/
  heads : List H
  deriving DecidableEq, Repr

namespace ComplexHead

variable {R H : Type*} (s : ComplexHead R H)

/-- The complex head after `k` steps of Merger, the root with the first `k` heads. The remaining
heads are realized periphrastically. -/
def word (k : ℕ) : ComplexHead R H := ⟨s.root, s.heads.take k⟩

theorem heads_word_isPrefix (k : ℕ) : (s.word k).heads <+: s.heads := List.take_prefix k s.heads

theorem mem_word_of_le {k : ℕ} {i j : Fin s.heads.length} (hji : j ≤ i)
    (hi : (i : ℕ) < k) : (j : ℕ) < k := lt_of_le_of_lt hji hi

section Skeleton

variable {P : Type*} (zero : H → Prop) [DecidablePred zero]

/-- The bare structure of a complex head, read for meaning: the root under its heads, each a
sister of what is below it, with the heads `zero` holds of pruned. There is none when every head
is pruned. -/
def skeleton : Option (Interpreter.Skeleton Unit (R ⊕ H)) :=
  match s.heads.filter (¬ zero ·) with
  | [] => none
  | hs => some (hs.foldl (fun t h ↦ .binary () t (.leaf (.inr h))) (.leaf (.inl s.root)))

/-- The bare structure of a complex head with `p` adjoined to its `k`th head. There is none when
that head is pruned, the adjunct then having no host. -/
def adjoinedSkeleton (k : ℕ) (p : P) : Option (Interpreter.Skeleton Unit (P ⊕ R ⊕ H)) :=
  match (s.heads.take k).getLast? with
  | none => none
  | some h =>
    if zero h then none
    else some <| ((s.heads.drop k).filter (¬ zero ·)).foldl
      (fun t h ↦ .binary () t (.leaf (.inr (.inr h))))
      (.binary () (.leaf (.inl p))
        (((s.heads.take k).filter (¬ zero ·)).foldl
          (fun t h ↦ .binary () t (.leaf (.inr (.inr h)))) (.leaf (.inr (.inl s.root)))))

end Skeleton

end ComplexHead

end DistributedMorphology
