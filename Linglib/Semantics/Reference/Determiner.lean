module

public import Mathlib.Basic.Rel
public import Linglib.Semantics.Reference.Description
public import Linglib.Semantics.Denotation
public import Linglib.Semantics.Presupposition.PhiFeatures
public import Linglib.Semantics.Reference.Strength
public import Linglib.Semantics.Reference.Definite
public import Linglib.Semantics.Reference.Demonstrative
public import Linglib.Syntax.Feature.Person.Deixis

/-!
# The denotation of a determiner

The determiner records of `Syntax/Category/Determiner/Basic.lean` denote `Definite`s: the referent
of an article or a demonstrative is the `iota` of a restrictor, defined where the restrictor has
one member and, for a demonstrative, where the indexed referent is located at its deictic content.
A determiner denotes what its description does, so the two pick the same individual by
construction. The demonstrative's denotation is that of the demonstrative pronoun.

## Main declarations

* `Article.quantifiers`, `Determiner.Entry.DenotesQuantifier`: the quantifiers an article
  denotes, those of its definite readings and the existential of an indefinite one, and a
  determiner denoting a given quantifier.
* `Article.denotations`: an article's possible `Definite`s, one per admissible strength; a
  syncretic article (English *the*) denotes both the uniqueness and the anaphoric definite.
* `PossessiveDeterminer.denote`: the possessive determiner's `Definite`, the unique satisfier of
  the possessee restrictor that stands in the possession relation to the possessor.

## Implementation notes

Context is the entity assignment `ℕ → E` and the world coordinate is the resource situation
`W`. `QuantificationalDeterminer`, whose denotation is a determiner denotation rather than an
individual one, has no `Definite`.

## References

* [schwarz-2009]
* [coppock-beaver-2015]
-/

@[expose] public section

open SpeechAct Definite
open scoped Denotes
open scoped SetRel

variable {E W : Type} (R : (ℕ → E) → W → Set E) (d : ℕ) (possessor : (ℕ → E) → W → E)
  (rel : (ℕ → E) → W → E → E → Prop)

/-! ### The article's denotations -/

/-- The `Definite`s an article can denote are the images of its admissible [schwarz-2009]
strengths under `Definite.ofStrength`. A syncretic article such as English *the* denotes both the
uniqueness and the anaphoric definite. -/
noncomputable def _root_.Article.denotations [PartialOrder E] (a : Article)
    (R : (ℕ → E) → W → Set E) (idx : ℕ) :
    Set (Definite (ℕ → E) W E) :=
  (ofStrength · R idx) '' a.strengths

/-- An article denotes the set of its readings on every model, the restrictor and the index
being the Reader arguments of its domain. -/
noncomputable instance : Denotes Article
    (∀ (E W : Type) [PartialOrder E],
      ((ℕ → E) → W → Set E) → ℕ → Set (Definite (ℕ → E) W E)) :=
  ⟨fun a _ _ _ ↦ a.denotations⟩

/-! ### The possessive determiner's denotation -/

/-- A possessive determiner denotes the possessive description, under which *my cat* is the unique
cat to which the possessor stands in `rel`. Its only presupposition is the definite's. For
quantified possessors see `Possession.PossNP`, which agrees with this description at an individual
possessor (`Definite.possNP_iff_exists_mem_possessive`). -/
noncomputable def _root_.PossessiveDeterminer.denote (_p : PossessiveDeterminer) :
    Definite (ℕ → E) W E :=
  possessive R possessor rel

/-- A possessive determiner denotes on every model, the restrictor, the possessor and the
possession relation being the Reader arguments of its domain. -/
noncomputable instance : Denotes PossessiveDeterminer
    (∀ (E W : Type), ((ℕ → E) → W → Set E) → ((ℕ → E) → W → E) →
      ((ℕ → E) → W → E → E → Prop) → Definite (ℕ → E) W E) :=
  ⟨fun p _ _ ↦ p.denote⟩

@[simp]
theorem _root_.PossessiveDeterminer.denote_apply (p : PossessiveDeterminer) (g : ℕ → E) (w : W) :
    p.denote R possessor rel g w = possessive R possessor rel g w := rfl

/-! ### The quantifiers of a determiner -/

/-- The quantifiers an article denotes over a restrictor: the individuals of its definite
readings, and the existential where it marks an indefinite degree. -/
noncomputable def Article.quantifiers {E W : Type} [PartialOrder E] (a : Article)
    (R : (ℕ → E) → W → Set E) (d : ℕ) : Set ((ℕ → E) → W → Quantifier E) :=
  Definite.quantifier '' a.denotations R d ∪
    {q | (∃ δ ∈ a.definiteness, δ < .definite) ∧ q = fun g s ↦ Quantifier.Det.some (R g s)}

namespace Determiner.Entry

/-- A determiner denotes a quantifier over a restrictor when the quantifier is among an
article's, or is what a demonstrative denotes at every relation locating referents at participant
sets, or a possessive at every possessor and possession relation. A quantificational determiner
is not counted, *some* leaving ∃ to the bare plural. -/
def DenotesQuantifier {E W : Type} [PartialOrder E] (e : Entry) (R : (ℕ → E) → W → Set E)
    (d : ℕ) (q : (ℕ → E) → W → Quantifier E) : Prop :=
  match e with
  | .article a => q ∈ a.quantifiers R d
  | .demonstrative dem =>
      ∀ N : SetRel (Finset SpeechAct.Role) E, (dem.denote R d N).quantifier = q
  | .possessive p => ∀ (possessor : (ℕ → E) → W → E) (rel : (ℕ → E) → W → E → E → Prop),
      (p.denote R possessor rel).quantifier = q
  | .quantifier _ => False

end Determiner.Entry
