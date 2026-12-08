module

public import Linglib.Data.Examples.Wilson1976
public import Linglib.Data.Examples.Readers
public import Linglib.Data.Languages

/-!
# Wilson (1976): The o/a distinction in Hawaiian possessives

Hawaiian possessive particles come in pairs, one in *o* (*koʻu* 'my') and one in *a* (*kaʻu*
'my'). A possessive relationship is either not controlled by the possessor or controlled by
them, and a controlled relationship may specify a use of the possessed: as a location in
Hawaiian, as food or as drink in Fijian. The Hawaiian particle is *a* if the relationship is
controlled and the possessed is not used as a location, and *o* otherwise.

The particle of each Hawaiian example is the one its relationship predicts. It is not a function
of the possessed noun, since one noun takes both particles, so no assignment of nouns to classes
fits, whether arbitrary or computed from semantic features of the noun. It is not a function of
control either, since controlled relationships take both particles. Hawaiian *o* translates
both Fijian *ke-* and Fijian *no-*, and the relationships marked by *o* in Hawaiian and by *no-*
in Fijian are those in which the possessed is used as a location.

## Main definitions

* `Relationship.hawaiian`: the particle of a relationship, rules (1)–(3).
* `Relationship.fijian`: the Fijian prefix of a relationship.

## Implementation notes

The relationship of an example is that of the group under which the paper lists it; for the
minimal pairs that precede the groups it is read off the gloss by the criteria of the groups.
One type of relationships serves both languages, so that each language's marker is a function
on it: Hawaiian does not tell food and drink from other controlled relationships, and Fijian
does not tell location from them.

## References

* [wilson-1976]
-/

@[expose] public section

namespace Wilson1976

open Examples (Group Marker Prefix Example)

/-! ### Relationships and particles -/

/-- A use of the possessed by the possessor that a controlled relationship can specify. -/
inductive Use where
  | location
  | food
  | drink
  deriving DecidableEq, Repr

/-- A possessive relationship, uncontrolled or controlled with an optional use (pp. 46–47). -/
inductive Relationship where
  | notControlled
  | controlled (use : Option Use)
  deriving DecidableEq, Repr

namespace Relationship

/-- The Hawaiian particle of a relationship is *a* if the relationship is controlled and not
locational, and *o* otherwise (p. 43). -/
def hawaiian : Relationship → Marker
  | notControlled => .o
  | controlled (some .location) => .o
  | controlled _ => .a

/-- The Fijian prefix of a relationship is *me-* for drink, *no-* if the relationship is controlled
and not food, and *ke-* otherwise (p. 47). -/
def fijian : Relationship → Prefix
  | notControlled => .ke
  | controlled (some .food) => .ke
  | controlled (some .drink) => .me
  | controlled _ => .no

theorem hawaiian_eq_a_iff {r : Relationship} :
    r.hawaiian = .a ↔ r ≠ notControlled ∧ r ≠ controlled (some .location) := by
  rcases r with _ | _ | _ | _ | _ <;> decide

-- p. 47: Hawaiian *o* meets Fijian *no-* where the possessed is used as a location
theorem hawaiian_eq_o_and_fijian_eq_no_iff {r : Relationship} :
    r.hawaiian = .o ∧ r.fijian = .no ↔ r = controlled (some .location) := by
  rcases r with _ | _ | _ | _ | _ <;> decide

-- the two markers together determine the relationship
theorem injective_hawaiian_fijian :
    Function.Injective fun r : Relationship ↦ (r.hawaiian, r.fijian) := by
  intro r r' h
  rcases r with _ | _ | _ | _ | _ <;> rcases r' with _ | _ | _ | _ | _ <;>
    first | rfl | exact absurd h (by decide)

end Relationship

/-- The relationship of a group (pp. 43–45). -/
def Examples.Group.relationship : Group → Relationship
  | .inanimate | .body | .kin | .agency => .notControlled
  | .instigated | .offspring | .ownership => .controlled none
  | .location => .controlled (some .location)

/-- The possessed noun of an example. -/
def possessed (x : Example) : Option String :=
  x.datum.feature? "possessed"

/-! ### The relation-based account -/

/-- Rules (1)–(3) predict the particle of every Hawaiian example. -/
theorem marker_eq_hawaiian :
    ∀ x : Example, x.datum.language = .hawaiian →
      x.marker.isSome ∧ x.marker = x.group.map (·.relationship.hawaiian) := by
  decide +kernel

/-- Controlled relationships take both particles, so control alone does not determine the particle
(p. 43). -/
theorem exists_controlled_marker_ne :
    ∃ x y : Example, ∃ g ∈ x.group, ∃ g' ∈ y.group,
      g.relationship ≠ .notControlled ∧ g'.relationship ≠ .notControlled ∧
        x.marker = some .a ∧ y.marker = some .o :=
  ⟨.ex_45_kala, .ex_47_waa, _, rfl, _, rfl, by decide, by decide, rfl, rfl⟩

/-! ### Noun class theories -/

/-- No assignment of particles to nouns fits the examples (p. 41). -/
theorem not_exists_nounClass :
    ¬ ∃ f : String → Marker, ∀ x : Example, x.datum.language = .hawaiian →
      x.marker = (possessed x).map f := by
  rintro ⟨f, hf⟩
  have h := hf .ex_41_kii_o (by decide)
  have hp : possessed .ex_41_kii_o = possessed .ex_41_kii_a := by decide
  rw [hp, ← hf .ex_41_kii_a (by decide)] at h
  exact absurd h (by decide)

/-- The semantic features of the feature-based noun class theory (p. 40). -/
inductive Feature where
  | importantInOldCulture
  | inCloseContactWithBody
  | inherited
  | portable
  | animalUsedForRiding
  | subordinateToPossessor
  deriving DecidableEq, Repr, Fintype

/-- The particle a feature value predicts (p. 40). -/
def Feature.predicts : Feature → Bool → Marker
  | .portable, b | .subordinateToPossessor, b => if b then .a else .o
  | _, b => if b then .o else .a

/-- The feature values of *spear* (p. 41). -/
def spear : Feature → Option Bool
  | .animalUsedForRiding => none
  | _ => some true

-- p. 41
theorem spear_predicts_both :
    (∃ φ, (spear φ).map φ.predicts = some .o) ∧ ∃ φ, (spear φ).map φ.predicts = some .a := by
  decide

/-- No valuation of the features on nouns fits the examples, however conflicts between features
are resolved. -/
theorem not_exists_featureClass :
    ¬ ∃ (v : String → Feature → Option Bool) (r : (Feature → Option Bool) → Marker),
      ∀ x : Example, x.datum.language = .hawaiian → x.marker = (possessed x).map (r ∘ v) :=
  fun ⟨v, r, h⟩ ↦ not_exists_nounClass ⟨r ∘ v, h⟩

/-! ### Fijian -/

-- p. 47
theorem fijianPrefix_eq_fijian :
    ∀ x : Example, x.datum.language = .fijian →
      x.fijianPrefix.isSome ∧ x.fijianPrefix = x.group.map (·.relationship.fijian) := by
  decide +kernel

-- p. 47: the relationship of a Hawaiian example predicts the prefix of its Fijian counterpart
theorem fijianPrefix_eq_of_meaning_eq :
    ∀ x y : Example, x.meaning.isSome → x.meaning = y.meaning → x.marker.isSome →
      y.fijianPrefix.isSome → y.fijianPrefix = x.group.map (·.relationship.fijian) := by
  decide +kernel

/-- Hawaiian *o* translates Fijian *no-* as well as Fijian *ke-* (p. 47). -/
theorem exists_o_no_and_exists_o_ke :
    (∃ x y : Example, x.meaning.isSome ∧ x.meaning = y.meaning ∧
        x.marker = some .o ∧ y.fijianPrefix = some .no) ∧
      ∃ x y : Example, x.meaning.isSome ∧ x.meaning = y.meaning ∧
        x.marker = some .o ∧ y.fijianPrefix = some .ke :=
  ⟨⟨.ex_47_waa, .ex_47_fij_waqa, rfl, rfl, rfl, rfl⟩,
    .ex_47_kii, .ex_47_fij_taba, rfl, rfl, rfl, rfl⟩

end Wilson1976
