module

public import Linglib.Data.Examples.Languages
public import Linglib.Data.StructureDataset.Schema

/-!
# `AlexeyenkoZeijlstra2025`: language samples

Auto-generated from `Linglib/Data/StructureDataset/AlexeyenkoZeijlstra2025.json` by
`scripts/gen_structure_dataset.py`. Do not edit by hand; edit the JSON and re-run the generator.
Declarations live in `namespace AlexeyenkoZeijlstra2025.StructureDataset`.
-/

@[expose] public section

namespace AlexeyenkoZeijlstra2025.StructureDataset

open CLDF.StructureDataset

/-- adjective order: The side of the noun on which the attributive adjective stands, the two blocks of Table 3. -/
inductive AdjectiveOrder where
  /-- `A–N`: The adjective precedes the noun. -/
  | adjectiveNoun
  /-- `N–A`: The adjective follows the noun. -/
  | nounAdjective
  deriving DecidableEq, Repr

/-- XP-intervention: Whether a dependent of the adjective may stand between the adjective and the noun, the two halves of Table 3. -/
inductive Intervention where
  /-- `XP-intervention possible`: A dependent may separate the adjective from the noun. -/
  | possible
  /-- `XP-intervention impossible`: No dependent may separate the adjective from the noun. -/
  | impossible
  deriving DecidableEq, Repr

/-- A row of a sample: a language with its codes for each parameter. -/
structure Row where
  /-- The language. -/
  language : Language
  /-- The codes for adjective order. -/
  adjectiveOrder : List (Coded AdjectiveOrder)
  /-- The codes for XP-intervention. -/
  intervention : List (Coded Intervention)
  deriving DecidableEq, Repr

def abkhaz : Language :=
  { id := "abkhaz", name := "Abkhaz", glottocode := some .abkhaz }

def bulgarian : Language :=
  { id := "bulgarian", name := "Bulgarian", glottocode := some .bulgarian }

def polish : Language :=
  { id := "polish", name := "Polish", glottocode := some .polish }

def russian : Language :=
  { id := "russian", name := "Russian", glottocode := some .russian }

def latin : Language :=
  { id := "latin", name := "Latin", glottocode := some .latin }

def lithuanian : Language :=
  { id := "lithuanian", name := "Lithuanian", glottocode := some .lithuanian }

def mandarin : Language :=
  { id := "mandarin", name := "Mandarin", glottocode := some .mandarinChinese }

def modern_greek : Language :=
  { id := "modern_greek", name := "Modern Greek", glottocode := some .modernGreek }

def statimcets : Language :=
  { id := "statimcets", name := "St'át'imcets", glottocode := some .lillooet }

def tagalog : Language :=
  { id := "tagalog", name := "Tagalog", glottocode := some .tagalog }

def armenian : Language :=
  { id := "armenian", name := "Armenian", glottocode := some .easternArmenian }

def dutch : Language :=
  { id := "dutch", name := "Dutch", glottocode := some .dutch }

def english : Language :=
  { id := "english", name := "English", glottocode := some .english }

def german : Language :=
  { id := "german", name := "German", glottocode := some .german }

def icelandic : Language :=
  { id := "icelandic", name := "Icelandic", glottocode := some .icelandic }

def estonian : Language :=
  { id := "estonian", name := "Estonian", glottocode := some .estonian }

def finnish : Language :=
  { id := "finnish", name := "Finnish", glottocode := some .finnish }

def hungarian : Language :=
  { id := "hungarian", name := "Hungarian", glottocode := some .hungarian }

def french : Language :=
  { id := "french", name := "French", glottocode := some .french }

def italian : Language :=
  { id := "italian", name := "Italian", glottocode := some .italian }

def portuguese : Language :=
  { id := "portuguese", name := "Portuguese", glottocode := some .portuguese }

def romanian : Language :=
  { id := "romanian", name := "Romanian", glottocode := some .romanian }

def spanish : Language :=
  { id := "spanish", name := "Spanish", glottocode := some .spanish }

def georgian : Language :=
  { id := "georgian", name := "Georgian", glottocode := some .georgian }

def serbo_croatian : Language :=
  { id := "serbo_croatian", name := "Serbo-Croatian", glottocode := some .serbianCroatianBosnian }

def atong : Language :=
  { id := "atong", name := "Atong", glottocode := some .atongIndia }

def farsi : Language :=
  { id := "farsi", name := "Farsi", glottocode := some .westernFarsi }

def kalaallisut : Language :=
  { id := "kalaallisut", name := "Kalaallisut", glottocode := some .kalaallisut }

def basque : Language :=
  { id := "basque", name := "Basque", glottocode := some .basque }

def chacobo : Language :=
  { id := "chacobo", name := "Chácobo", glottocode := some .chácobo }

def eastern_oromo : Language :=
  { id := "eastern_oromo", name := "Eastern Oromo", glottocode := some .easternOromo }

/-- The sample of languages investigated for the (reverse) HFF effects. The rows of Table 3, in the order of the source (alexeyenko-zeijlstra-2025, Table 3, p. 17). -/
def table3 : List Row := [
  { language := abkhaz,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := bulgarian,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := polish,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := russian,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := latin,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := lithuanian,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := mandarin,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := modern_greek,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := statimcets,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := tagalog,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := armenian,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := dutch,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := english,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := german,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := icelandic,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := estonian,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := finnish,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := hungarian,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := french,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := italian,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := portuguese,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := romanian,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := spanish,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := georgian,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := serbo_croatian,
    adjectiveOrder := [⟨.adjectiveNoun, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := atong,
    adjectiveOrder := [⟨.nounAdjective, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := farsi,
    adjectiveOrder := [⟨.nounAdjective, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := kalaallisut,
    adjectiveOrder := [⟨.nounAdjective, false, false, false⟩],
    intervention := [⟨.possible, false, false, false⟩] },
  { language := basque,
    adjectiveOrder := [⟨.nounAdjective, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := chacobo,
    adjectiveOrder := [⟨.nounAdjective, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] },
  { language := eastern_oromo,
    adjectiveOrder := [⟨.nounAdjective, false, false, false⟩],
    intervention := [⟨.impossible, false, false, false⟩] }]

end AlexeyenkoZeijlstra2025.StructureDataset
