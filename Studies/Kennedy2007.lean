module

public import Mathlib.Order.Hom.CompleteLattice
public import Studies.RotsteinWinter2004
public import Linglib.Syntax.Category.Adjective.Basic
public import Linglib.Semantics.Negation.Antonym
public import Linglib.Languages.English.Adjectives
public import Linglib.Data.Examples.Kennedy2007
public import Linglib.Data.Examples.Gloss

/-!
# Kennedy (2007): Vagueness and Grammar

A relative gradable adjective such as *tall* compares with a standard the context supplies, and
an absolute one with an endpoint of its scale: the minimum for *wet* and *bent*, the maximum for
*full* and *dry*. The positive form of a measure `μ` at these standards is the preimage of
`Set.Ioi θ`, of `Set.Ioi ⊥` and of `Set.Ici ⊤`. The file derives from them the contrasts between
relative and absolute adjectives in definite descriptions, the Sorites argument, comparatives and
antonym pairs, checks the judgments on *perfectly* and *slightly* against the scales of the
English adjectives, and states what Interpretive Economy admits on those scales.

## Implementation notes

The rows are the thirty adjectives of the modifier paradigm with each of the two modifiers.
Nineteen of the adjectives have an entry in the English adjectives file and are marked with it;
the prediction is read off the scale of the entry. The paper measures *bent* and *dirty* towards
the positive pole of a lower-closed scale, and the language file measures *straight* and *clean*
towards the positive pole of the dual scale, which gives each adjective the same endpoints.

## References

* [kennedy-2007]
* [kennedy-mcnally-2005]
* [rotstein-winter-2004]
-/

@[expose] public section

namespace Kennedy2007


variable {Entity D : Type*} [LinearOrder D]

/-! ### Definite descriptions (§3.2, (53)–(54)) -/

-- (53)
theorem definite_relative (μ : Entity → D) {a b : Entity} (h : μ b < μ a) :
    ∃ θ, a ∈ μ ⁻¹' Set.Ioi θ ∧ b ∉ μ ⁻¹' Set.Ioi θ :=
  ⟨μ b, h, lt_irrefl _⟩

/-- A maximum-standard adjective distinguishes two objects only when exactly one is at the maximum,
as in *the full one* (54). -/
theorem definite_maximum [OrderTop D] (μ : Entity → D) (a b : Entity) :
    a ∈ μ ⁻¹' Set.Ici ⊤ ∧ b ∉ μ ⁻¹' Set.Ici ⊤ ↔ μ a = ⊤ ∧ μ b ≠ ⊤ := by
  simp

/-! ### The Sorites second premise (§3.2, (57)–(58)) -/

-- (57)
theorem sorites_maximum [OrderTop D] {μ : Entity → D} {x : Entity} (h : μ x < ⊤) :
    x ∉ μ ⁻¹' Set.Ici ⊤ :=
  h.not_ge

-- (58)
theorem sorites_minimum [OrderBot D] (μ : Entity → D) (x : Entity) :
    x ∉ μ ⁻¹' Set.Ioi ⊥ ↔ μ x = ⊥ := by
  simp

/-- A minimum standard and its antonym's maximum standard on the dual scale partition the domain, so
*the door is not open* entails *the door is closed* (47). -/
theorem antonyms_isCompl [OrderBot D] (μ : Entity → D) :
    IsCompl (μ ⁻¹' Set.Ioi ⊥) ((OrderDual.toDual ∘ μ) ⁻¹' Set.Ici ⊤) :=
  (PositiveStandard.isCompl_of_mem_standards_minEndpoint (D := D) ⟨⊥, isBot_bot, rfl⟩
    ⟨⊤, isTop_top, rfl⟩).map (CompleteLatticeHom.setPreimage μ)

-- (47) for each of the four forms: a negated form denotes what the simple form of the other pole
-- does
theorem denotation_simple [OrderBot D] (μ : Entity → D) (f : AntonymForm) :
    AntonymForm.denotation
        (Polarity.rec (μ ⁻¹' Set.Ioi ⊥) ((OrderDual.toDual ∘ μ) ⁻¹' Set.Ici ⊤)) f.simple =
      AntonymForm.denotation
        (Polarity.rec (μ ⁻¹' Set.Ioi ⊥) ((OrderDual.toDual ∘ μ) ⁻¹' Set.Ici ⊤)) f :=
  AntonymForm.denotation_simple_of_isCompl (antonyms_isCompl μ) f

/-! ### Comparatives (§3.2, (49)–(52)) -/

-- (49)
theorem wet_of_wetter [OrderBot D] (μ : Entity → D) (b : Entity) :
    μ ⁻¹' Set.Ioi (μ b) ⊆ μ ⁻¹' Set.Ioi ⊥ :=
  Set.preimage_mono (Set.Ioi_subset_Ioi bot_le)

-- (50)
theorem not_dry_of_drier [OrderTop D] {μ : Entity → D} {a b : Entity} (h : μ b < μ a) :
    b ∉ μ ⁻¹' Set.Ici ⊤ :=
  sorites_maximum (h.trans_le le_top)

-- (51)
theorem long_undetermined_of_longer (μ : Entity → D) {a b : Entity} (h : μ b < μ a) :
    (∃ θ, a ∈ μ ⁻¹' Set.Ioi θ) ∧ ∃ θ, a ∉ μ ⁻¹' Set.Ioi θ :=
  ⟨⟨μ b, h⟩, μ a, lt_irrefl _⟩

/-! ### Degree modifiers (§4.2, (62)–(65)) -/

/-- The adjective of the English adjectives file that a lexeme of the rows is. -/
def Examples.Lexeme.entry : Examples.Lexeme → Adjective
  | .tall => English.Adjectives.tall
  | .deep => English.Adjectives.deep
  | .expensive => English.Adjectives.expensive
  | .short => English.Adjectives.short
  | .shallow => English.Adjectives.shallow
  | .bent => English.Adjectives.bent
  | .dirty => English.Adjectives.dirty
  | .straight => English.Adjectives.straight
  | .flat => English.Adjectives.flat
  | .clean => English.Adjectives.clean
  | .certain => English.Adjectives.certain
  | .safe => English.Adjectives.safe
  | .pure => English.Adjectives.pure_
  | .uncertain => English.Adjectives.uncertain
  | .dangerous => English.Adjectives.dangerous
  | .full => English.Adjectives.full
  | .openAdj => English.Adjectives.open_
  | .empty => English.Adjectives.empty
  | .closed => English.Adjectives.closed_

/-- *Perfectly* picks out a maximal degree and *slightly* a minimal one. -/
def Examples.Modifier.endpoint : Examples.Modifier → EndpointModifier
  | .perfectly => .maximizer
  | .slightly => .minimizer

/-- The adjectives of the English adjectives file a row prints, in order: the occurrences of
their forms among the words of the row. -/
def adjectives (e : Datum) : List Adjective :=
  Gloss.occurrences (English.Adjectives.allEntries.map fun a ↦ (a.form, a))
    (Gloss.tokens e.primaryText)

/-- The adjective entry and the endpoint modifier a row tests. -/
def test? (e : Datum) : Option (Adjective × EndpointModifier) := do
  let a ← (adjectives e).head?
  let m ← Examples.modifier e
  pure (a, m.endpoint)

/-- A modifier is predicted acceptable with an adjective whose scale has the endpoint it picks
out. -/
def predicted (t : Adjective × EndpointModifier) : Judgment.Band :=
  .ofProp (∃ b ∈ t.1.boundedness, b.Licenses t.2)

-- every lexeme of the rows is an entry of the English adjectives file
theorem entry_mem_allEntries :
    ∀ l : Examples.Lexeme, ∃ a ∈ English.Adjectives.allEntries, a = l.entry := by
  decide

-- the adjectives a row prints are the lexemes its spans name, in order
theorem adjectives_eq_spans :
    ∀ e ∈ Examples.all, (adjectives e).map (·.form) =
      (e.spans.filterMap Examples.lexeme?).map (·.entry.form) := by
  decide

-- every span that names a lexeme is printed as its entry is written
theorem printed :
    ∀ e ∈ Examples.all, ∀ p ∈ e.spans, ∀ l ∈ Examples.lexeme? p,
      (p.words e).map (·.wordform) = Gloss.tokens l.entry.form := by
  decide

/-- The judgments on *perfectly* and *slightly* with the nineteen adjectives that have an entry are
those the scales of the entries predict. -/
theorem modifiers_check : Datum.Checks test? predicted Examples.all 38 := by
  decide

/-! ### Interpretive Economy (§4.2–§4.3) -/

-- §4.2
theorem open_requires_comparison_class : Boundedness.IsRelative .open_ :=
  Boundedness.isRelative_iff.2 rfl

open English.Adjectives in
/-- *Bent* and *straight* could take a relative standard, but their scale fixes the transition
from zero to positive bend, and Interpretive Economy selects the standard it fixes (p. 37). -/
theorem bent_straight_absolute :
    (∃ b ∈ bent.boundedness, b.Admits .minEndpoint ∧ ¬ b.Admits .contextual) ∧
      ∃ b ∈ straight.boundedness, b.Admits .maxEndpoint ∧ ¬ b.Admits .contextual := by
  decide

/-- A totally closed scale is interpretively variable, admitting both endpoint standards
((67)–(68), *opaque/transparent*, *open/exposed*); the maximum is only the default. -/
theorem closed_admits_both_endpoints :
    Boundedness.closed.Admits .minEndpoint ∧ Boundedness.closed.Admits .maxEndpoint := by
  decide

/-! ### The antonym pair of Rotstein and Winter -/

section RotsteinWinter

open RotsteinWinter2004

variable {D : Type*} [LinearOrder D] [OrderBot D] {pmax : D}

-- the complement of the minimum standard is the total adjective of [rotstein-winter-2004] whose
-- scale is the least degree alone
theorem totalExt_bot_eq_compl_Ioi : totalExt (⊥ : D) ⊥ = (Set.Ioi ⊥)ᶜ := by
  ext x
  simp [totalExt]

-- their partial adjective at its default standard is the minimum standard on its scale
theorem partialExt_bot_eq : partialExt (⊥ : D) pmax ⊥ = Set.Ioi ⊥ ∩ Set.Iio pmax := by
  rw [partialExt_self]
  rfl

end RotsteinWinter

end Kennedy2007
