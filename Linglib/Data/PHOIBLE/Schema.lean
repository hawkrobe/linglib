module

public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.DeriveFintype

/-!
# PHOIBLE 2.0

PHOIBLE 2.0 is a database of 3,020 phoneme inventories, drawn from eight
[source databases](##Data.PHOIBLE.Source), in which every phoneme is decomposed into distinctive
features. Its table has a row for each phoneme of each inventory and a column for each
[feature](##Data.PHOIBLE.Feature). An [inventory](##Data.PHOIBLE.Inventory) collects the rows of
one inventory, and each of its [phonemes](##Data.PHOIBLE.Phoneme) carries the phoneme's glyph, its
[feature matrix](##Data.PHOIBLE.FeatureMatrix) and what the source records about it. A glyph has
the same feature values in every inventory, and `Data/PHOIBLE/Chart.lean` gives the feature matrix
of each. The generated inventories are in `Data/PHOIBLE/Inventories/`.

## Implementation notes

Where PHOIBLE has `NA`, a field is `none`. This means that the source does not record the value,
not that it records an absence; `Source` says what each source records. A blank dialect, which
the SAPHON source writes in place of `NA`, is `none` too.

A generated feature matrix is [given by its row](##Data.PHOIBLE.FeatureMatrix.ofRow), so that its
value at a feature is read by a single case split. A proof by `decide` about segments built from
the chart evaluates their matrices at every feature.

A complex segment, such as a prenasalized stop or a diphthong, has a contour such as `+,-` on a
feature that changes within it. The phases of a contour are never all equal, so their meet in the
subsumption order is the unspecified value, and the feature matrix of the segment has that value
at the feature: it holds the values the segment keeps throughout. The chart also gives each
complex segment at the first and at the last phase of its contours, `FeatureMatrix.first.«kʷ»`
and `FeatureMatrix.last.«kʷ»`, and the docstring of its entry records every phase.

The generator checks what this file says of the table against every row of it: what each source
records, that a glyph determines its class and its feature values, that the phases of a contour
differ, and that no inventory lists a glyph twice.

## References

* [moran-mccloy-2019]
* [hayes-2009]
-/

@[expose] public section

namespace Data.PHOIBLE

/-- The class of a segment, the `SegmentClass` column. -/
inductive SegmentClass where
  | consonant
  | vowel
  | tone
  deriving DecidableEq, Fintype

/-- The source database of an inventory, the `Source` column. The sources differ in what they
record. The AA, PH and SPA sources list the allophones of every phoneme and the others of none,
and all but RA, SAPHON and SPA say of every phoneme whether it is marginal. Tones appear only in
inventories from AA, PH, RA and SPA. -/
inductive Source where
  /-- The Stanford Phonology Archive. -/
  | spa
  /-- The UCLA Phonological Segment Inventory Database. -/
  | upsid
  /-- Hartell's *Alphabets des langues africaines*, as digitized by Chanard. -/
  | aa
  /-- The inventories the PHOIBLE contributors took from grammars, articles and theses, with
  Christopher Green and Steven Moran's inventories of African and Southeast Asian languages. -/
  | ph
  /-- Ramaswami's survey of the phonetics of the languages of India. -/
  | ra
  /-- The South American Phonological Inventory Database. -/
  | saphon
  /-- The Database of Eurasian Phonological Inventories. -/
  | ea
  /-- Erich Round's phonemic inventories of Australian languages. -/
  | er
  deriving DecidableEq, Fintype

/-- Each PHOIBLE feature is a column of the table. The feature system is loosely based on Hayes's
and goes beyond it, with features for length, tone and stress among others. -/
inductive Feature where
  | syllabic | short | long | consonantal | sonorant | continuant | delayedRelease
  | approximant | tap | trill | nasal | lateral | labial | round | labiodental | coronal
  | anterior | distributed | strident | dorsal | high | low | front | back | tense
  | retractedTongueRoot | advancedTongueRoot | periodicGlottalSource | epilaryngealSource
  | spreadGlottis | constrictedGlottis | fortis | lenis | raisedLarynxEjective
  | loweredLarynxImplosive | click | tone | stress
  deriving DecidableEq, Fintype

/-- A feature matrix gives some features the value `+` (`true`) or `−` (`false`) and leaves the
others unspecified. An unspecified feature is one PHOIBLE marks `0`, not applicable, or one on
which the segment has a contour. -/
abbrev FeatureMatrix := Feature → Option Bool

/-- A row of the table on its feature columns, a value for each feature, unspecified unless
given. -/
structure FeatureRow where
  syllabic : Option Bool := none
  short : Option Bool := none
  long : Option Bool := none
  consonantal : Option Bool := none
  sonorant : Option Bool := none
  continuant : Option Bool := none
  delayedRelease : Option Bool := none
  approximant : Option Bool := none
  tap : Option Bool := none
  trill : Option Bool := none
  nasal : Option Bool := none
  lateral : Option Bool := none
  labial : Option Bool := none
  round : Option Bool := none
  labiodental : Option Bool := none
  coronal : Option Bool := none
  anterior : Option Bool := none
  distributed : Option Bool := none
  strident : Option Bool := none
  dorsal : Option Bool := none
  high : Option Bool := none
  low : Option Bool := none
  front : Option Bool := none
  back : Option Bool := none
  tense : Option Bool := none
  retractedTongueRoot : Option Bool := none
  advancedTongueRoot : Option Bool := none
  periodicGlottalSource : Option Bool := none
  epilaryngealSource : Option Bool := none
  spreadGlottis : Option Bool := none
  constrictedGlottis : Option Bool := none
  fortis : Option Bool := none
  lenis : Option Bool := none
  raisedLarynxEjective : Option Bool := none
  loweredLarynxImplosive : Option Bool := none
  click : Option Bool := none
  tone : Option Bool := none
  stress : Option Bool := none

/-- The feature matrix of a row reads each feature off its column. -/
def FeatureMatrix.ofRow (r : FeatureRow) : FeatureMatrix := fun
  | .syllabic => r.syllabic
  | .short => r.short
  | .long => r.long
  | .consonantal => r.consonantal
  | .sonorant => r.sonorant
  | .continuant => r.continuant
  | .delayedRelease => r.delayedRelease
  | .approximant => r.approximant
  | .tap => r.tap
  | .trill => r.trill
  | .nasal => r.nasal
  | .lateral => r.lateral
  | .labial => r.labial
  | .round => r.round
  | .labiodental => r.labiodental
  | .coronal => r.coronal
  | .anterior => r.anterior
  | .distributed => r.distributed
  | .strident => r.strident
  | .dorsal => r.dorsal
  | .high => r.high
  | .low => r.low
  | .front => r.front
  | .back => r.back
  | .tense => r.tense
  | .retractedTongueRoot => r.retractedTongueRoot
  | .advancedTongueRoot => r.advancedTongueRoot
  | .periodicGlottalSource => r.periodicGlottalSource
  | .epilaryngealSource => r.epilaryngealSource
  | .spreadGlottis => r.spreadGlottis
  | .constrictedGlottis => r.constrictedGlottis
  | .fortis => r.fortis
  | .lenis => r.lenis
  | .raisedLarynxEjective => r.raisedLarynxEjective
  | .loweredLarynxImplosive => r.loweredLarynxImplosive
  | .click => r.click
  | .tone => r.tone
  | .stress => r.stress

/-- A phoneme of an inventory is a glyph with its feature matrix and what the inventory's source
records about it. -/
structure Phoneme where
  /-- The IPA glyph. -/
  glyph : String
  /-- The allophones, among them the glyph itself, and `none` when the source lists none. -/
  allophones : Option (List String)
  /-- Whether the phoneme is marginal in the inventory, `none` when the source does not say. -/
  marginal : Option Bool
  /-- The class of the glyph, the same in every inventory. -/
  segmentClass : SegmentClass
  /-- The feature matrix of the glyph, its entry in the chart. -/
  features : FeatureMatrix

/-- An inventory is a list of phonemes, no two with the same glyph, with the language variety it
describes and its source. -/
structure Inventory where
  /-- The PHOIBLE inventory identifier. -/
  id : ℕ
  /-- The Glottocode of the variety. -/
  glottocode : Option String
  /-- The ISO 639-3 code of the language. -/
  iso : String
  /-- The name of the language. -/
  languageName : String
  /-- The dialect described, when the source names one. -/
  specificDialect : Option String
  /-- The source database. -/
  source : Source
  /-- The phonemes. -/
  phonemes : List Phoneme

namespace Inventory

/-- The feature matrices of an inventory's phonemes. -/
def featureMatrices (I : Inventory) : Finset FeatureMatrix :=
  (I.phonemes.map (·.features)).toFinset

@[simp] theorem mem_featureMatrices {I : Inventory} {m : FeatureMatrix} :
    m ∈ I.featureMatrices ↔ ∃ y ∈ I.phonemes, y.features = m := by
  simp [featureMatrices]

theorem subset_image_featureMatrices_iff {β : Type*} [DecidableEq β] {I : Inventory}
    {f : FeatureMatrix → β} {S : Finset β} :
    S ⊆ I.featureMatrices.image f ↔ ∀ x ∈ S, ∃ y ∈ I.phonemes, f y.features = x := by
  simp [Finset.subset_iff]

end Inventory

end Data.PHOIBLE
