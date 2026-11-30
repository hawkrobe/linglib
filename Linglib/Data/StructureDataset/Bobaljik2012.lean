module

public import Linglib.Data.Examples.Languages
public import Linglib.Data.StructureDataset.Schema

/-!
# `Bobaljik2012`: language samples

Auto-generated from `Linglib/Data/StructureDataset/Bobaljik2012.json` by
`scripts/gen_structure_dataset.py`. Do not edit by hand; edit the JSON and re-run the generator.
Declarations live in `namespace Bobaljik2012.StructureDataset`.
-/

@[expose] public section

namespace Bobaljik2012.StructureDataset

open CLDF.StructureDataset

/-- region: The broad geographic region under which the table groups the language (p. 229). -/
inductive Region where
  /-- `Africa`: Africa -/
  | africa
  /-- `Eurasia`: Eurasia -/
  | eurasia
  /-- `E Asia`: East Asia -/
  | eAsia
  /-- `Pacific`: the Pacific -/
  | pacific
  /-- `Americas`: the Americas -/
  | americas
  deriving DecidableEq, Repr

/-- family: The family heading under which Table B.1 groups the language, the book's classification without commitment to it (p. 16). -/
inductive Family where
  /-- `Indo-European`: Indo-European -/
  | indoEuropean
  /-- `Uralic`: Uralic -/
  | uralic
  /-- `Altaic`: Altaic -/
  | altaic
  /-- `Yeniseian`: Yeniseian -/
  | yeniseian
  /-- `Chukotko-Kamchatkan`: Chukotko-Kamchatkan -/
  | chukotkoKamchatkan
  /-- `Kartvelian`: Kartvelian -/
  | kartvelian
  /-- `NW Caucasian`: NW Caucasian -/
  | nwCaucasian
  /-- `Nakh-Dagestanian`: Nakh-Dagestanian -/
  | nakhDagestanian
  /-- `Semitic`: Semitic -/
  | semitic
  deriving DecidableEq, Repr

/-- CMPR TYP: The type of comparative construction the descriptions consulted indicate (pp. 229-230). -/
inductive CmprTyp where
  /-- `EX`: an 'exceed' comparative, with a verb meaning 'exceed' or 'surpass' -/
  | exceed
  /-- `CN`: a conjoined comparative, two conjoined clauses -/
  | conjoined
  /-- `ST`: a standard comparative, monoclausal with a marked standard of comparison -/
  | standard
  /-- `OTH`: none of the three main types -/
  | other
  deriving DecidableEq, Repr

/-- CMPR: The morphological expression of comparison on the adjective (pp. 230-231); a code in parentheses is described as optional. -/
inductive Cmpr where
  /-- `M`: a synthetic comparative, an affix or process on the adjective, for at least some adjectives -/
  | morphological
  /-- `PER`: no regular synthetic comparative; an adverb or other free element marks comparison -/
  | periphrastic
  /-- `ZERO`: no marking of comparison on the adjective -/
  | zero
  deriving DecidableEq, Repr

/-- SPRL: The morphosyntactic expression of the relative superlative (pp. 232-233). -/
inductive Sprl where
  /-- `M`: a synthetic superlative -/
  | morphological
  /-- `PER`: a periphrastic superlative -/
  | periphrastic
  /-- `ABS`: the source indicates only absolute superlatives -/
  | absolute
  /-- `ALL`: the comparative construction with a universal quantifier as the standard -/
  | universal
  /-- `CPR`: no clear morphosyntactic distinction between comparative and superlative -/
  | comparative
  /-- `DEF`: the comparative (or positive) with a marker of definiteness -/
  | definite
  /-- `VERY`: the comparative with an intensifier -/
  | intensified
  /-- `POS`: the positive, the superlative sense from context -/
  | positive
  /-- `NONE`: no fixed superlative construction -/
  | none
  /-- `n/i`: no information available -/
  | noInformation
  /-- `OTH`: see the note at the entry -/
  | other
  /-- `ZERO`: printed only for Zazaki in Table B.1; the legend defines ZERO for CMPR alone, as no marking on the adjective -/
  | zero
  deriving DecidableEq, Repr

/-- SUPPL: Whether there is evidence of suppletion in comparative or superlative formation (p. 233). -/
inductive Suppl where
  /-- `Y`: there is suppletion; YES in the legend and in the Uralic rows of Table B.1 -/
  | yes
  /-- `NO`: there is no suppletion -/
  | no
  /-- `MORE`: suppletion only in 'many/much - more' -/
  | more
  /-- `V`: suppletive verbs may replace an 'exceed' comparative -/
  | verb
  /-- `n/i`: no suppletion is indicated in the available description -/
  | notIndicated
  /-- `?`: printed '?', a mark the legend does not define -/
  | unclear
  deriving DecidableEq, Repr

/-- A row of a sample: a language with its codes for each parameter. -/
structure Row where
  /-- The language. -/
  language : Language
  /-- The codes for region. -/
  region : List (Coded Region)
  /-- The codes for family. -/
  family : List (Coded Family)
  /-- The codes for CMPR TYP. -/
  cmprTyp : List (Coded CmprTyp)
  /-- The codes for CMPR. -/
  cmpr : List (Coded Cmpr)
  /-- The codes for SPRL. -/
  sprl : List (Coded Sprl)
  /-- The codes for SUPPL. -/
  suppl : List (Coded Suppl)
  deriving DecidableEq, Repr

def tamashek : Language :=
  { id := "tamashek", name := "Tamashek", glottocode := some .tamasheq }

def hausa : Language :=
  { id := "hausa", name := "Hausa", glottocode := some .hausa }

def lele : Language :=
  { id := "lele", name := "Lele", glottocode := some .leleChad }

def mina : Language :=
  { id := "mina", name := "Mina", glottocode := some .minaCameroon }

def qimant : Language :=
  { id := "qimant", name := "Qimant", glottocode := some .qimant }

def somali : Language :=
  { id := "somali", name := "Somali", glottocode := some .somali }

def arabic_std : Language :=
  { id := "arabic_std", name := "Arabic (Standard)", glottocode := some .standardArabic }

def neo_aramaic : Language :=
  { id := "neo_aramaic", name := "Neo-Aramaic", glottocode := none }

def hebrew : Language :=
  { id := "hebrew", name := "Hebrew (Modern)", glottocode := some .modernHebrew }

def khoekhoe_nama : Language :=
  { id := "khoekhoe_nama", name := "Khoekhoe (Nama)", glottocode := some .namaNamibia }

def khwe : Language :=
  { id := "khwe", name := "Khwe", glottocode := some .kxoe }

def koromfe : Language :=
  { id := "koromfe", name := "Koromfe", glottocode := some .koromfé }

def ijo : Language :=
  { id := "ijo", name := "Ịjọ", glottocode := none }

def kana : Language :=
  { id := "kana", name := "Kana", glottocode := some .khana }

def ogbronuagum : Language :=
  { id := "ogbronuagum", name := "Ogbronuagum", glottocode := some .ogbronuagum }

def banda : Language :=
  { id := "banda", name := "Banda", glottocode := none }

def lingala : Language :=
  { id := "lingala", name := "Lingala", glottocode := some .kinshasaLingala }

def nandi : Language :=
  { id := "nandi", name := "Nandi", glottocode := some .nandi }

def sotho_northern : Language :=
  { id := "sotho_northern", name := "Sotho (Northern)", glottocode := some .pedi }

def zulu : Language :=
  { id := "zulu", name := "Zulu", glottocode := some .zulu }

def lango : Language :=
  { id := "lango", name := "Lango", glottocode := some .langoUganda }

def mbay : Language :=
  { id := "mbay", name := "Mbay", glottocode := some .mbay }

def koroboro_seno : Language :=
  { id := "koroboro_seno", name := "Koroboro Seno", glottocode := some .koyraboroSenniSonghai }

def kanuri : Language :=
  { id := "kanuri", name := "Kanuri", glottocode := some .centralKanuri }

def irish : Language :=
  { id := "irish", name := "Irish", glottocode := some .irish }

def greek_modern : Language :=
  { id := "greek_modern", name := "Greek (Modern)", glottocode := some .modernGreek }

def kashmiri : Language :=
  { id := "kashmiri", name := "Kashmiri", glottocode := some .kashmiri }

def persian_farsi : Language :=
  { id := "persian_farsi", name := "Persian (Farsi)", glottocode := some .westernFarsi }

def czech : Language :=
  { id := "czech", name := "Czech", glottocode := some .czech }

def finnish : Language :=
  { id := "finnish", name := "Finnish", glottocode := some .finnish }

def udmurt : Language :=
  { id := "udmurt", name := "Udmurt", glottocode := some .udmurt }

def nenets : Language :=
  { id := "nenets", name := "Nenets (Yurak)", glottocode := none }

def ket : Language :=
  { id := "ket", name := "Ket", glottocode := some .ket }

def even : Language :=
  { id := "even", name := "Even", glottocode := some .even }

def evenki : Language :=
  { id := "evenki", name := "Evenki", glottocode := some .evenki }

def khalkha : Language :=
  { id := "khalkha", name := "Khalkha", glottocode := some .halhMongolian }

def lezgian : Language :=
  { id := "lezgian", name := "Lezgian", glottocode := some .lezgian }

def hunzib : Language :=
  { id := "hunzib", name := "Hunzib", glottocode := some .hunzib }

def abkhaz : Language :=
  { id := "abkhaz", name := "Abkhaz", glottocode := some .abkhaz }

def bashkir : Language :=
  { id := "bashkir", name := "Bashkir", glottocode := some .bashkir }

def khakas : Language :=
  { id := "khakas", name := "Khakas", glottocode := some .khakas }

def tyvan : Language :=
  { id := "tyvan", name := "Tyvan", glottocode := some .tuvinian }

def itelmen : Language :=
  { id := "itelmen", name := "Itelmen", glottocode := some .westItelmen }

def chukchi : Language :=
  { id := "chukchi", name := "Chukchi", glottocode := some .chukchi }

def malayalam : Language :=
  { id := "malayalam", name := "Malayalam", glottocode := some .malayalam }

def ainu : Language :=
  { id := "ainu", name := "Ainu", glottocode := some .hokkaidoAinu }

def nivkh : Language :=
  { id := "nivkh", name := "Nivkh", glottocode := some .amurNivkh }

def burushaski : Language :=
  { id := "burushaski", name := "Burushaski", glottocode := some .burushaski }

def yukagir : Language :=
  { id := "yukagir", name := "Yukagir", glottocode := some .southernYukaghir }

def basque : Language :=
  { id := "basque", name := "Basque", glottocode := some .basque }

def asl : Language :=
  { id := "asl", name := "ASL", glottocode := some .americanSignLanguage }

def cantonese : Language :=
  { id := "cantonese", name := "Cantonese", glottocode := some .cantonese }

def kunming : Language :=
  { id := "kunming", name := "Kunming", glottocode := some .kunmingChinese }

def mandarin : Language :=
  { id := "mandarin", name := "Mandarin", glottocode := some .mandarinChinese }

def dzongkha : Language :=
  { id := "dzongkha", name := "Dzongkha", glottocode := some .dzongkha }

def kham : Language :=
  { id := "kham", name := "Kham", glottocode := none }

def limbu : Language :=
  { id := "limbu", name := "Limbu", glottocode := some .limbu }

def newar_dolokha : Language :=
  { id := "newar_dolokha", name := "Newar (Dolokha)", glottocode := some .dolakhaTauthaliJethalListiDoti }

def bisu : Language :=
  { id := "bisu", name := "Bisu", glottocode := some .bisu }

def mongsen_ao : Language :=
  { id := "mongsen_ao", name := "Mongsen Ao", glottocode := some .mongsen }

def mizo : Language :=
  { id := "mizo", name := "Mizo", glottocode := some .mizo }

def dumi : Language :=
  { id := "dumi", name := "Dumi", glottocode := some .dumi }

def lao : Language :=
  { id := "lao", name := "Lao", glottocode := some .lao }

def thai : Language :=
  { id := "thai", name := "Thai", glottocode := some .thai }

def japanese : Language :=
  { id := "japanese", name := "Japanese", glottocode := some .japanese }

def korean : Language :=
  { id := "korean", name := "Korean", glottocode := some .korean }

def mayali : Language :=
  { id := "mayali", name := "Mayali", glottocode := some .bininjKunWok }

def nunggubuyu : Language :=
  { id := "nunggubuyu", name := "Nunggubuyu", glottocode := some .wubuy }

def arrernte : Language :=
  { id := "arrernte", name := "Arrernte", glottocode := none }

def dyirbal : Language :=
  { id := "dyirbal", name := "Dyirbal", glottocode := some .dyirbal }

def gumbaynggir : Language :=
  { id := "gumbaynggir", name := "Gumbaynggir", glottocode := some .kumbainggar }

def warlpiri : Language :=
  { id := "warlpiri", name := "Warlpiri", glottocode := some .warlpiri }

def yindjibarndi : Language :=
  { id := "yindjibarndi", name := "Yindjibarndi", glottocode := some .yindjibarndi }

def kayardild : Language :=
  { id := "kayardild", name := "Kayardild", glottocode := some .kayardild }

def jingulu : Language :=
  { id := "jingulu", name := "Jingulu", glottocode := some .jingulu }

def amis : Language :=
  { id := "amis", name := "Amis", glottocode := some .amis }

def paiwan : Language :=
  { id := "paiwan", name := "Paiwan", glottocode := some .paiwan }

def puyuma : Language :=
  { id := "puyuma", name := "Puyuma", glottocode := some .puyuma }

def rukai : Language :=
  { id := "rukai", name := "Rukai", glottocode := some .rukai }

def seediq : Language :=
  { id := "seediq", name := "Seediq", glottocode := some .seediq }

def rapanui : Language :=
  { id := "rapanui", name := "Rapanui", glottocode := some .rapanui }

def maori : Language :=
  { id := "maori", name := "Maori", glottocode := some .maori }

def muna : Language :=
  { id := "muna", name := "Muna", glottocode := some .muna }

def pendau : Language :=
  { id := "pendau", name := "Pendau", glottocode := some .pendau }

def yapese : Language :=
  { id := "yapese", name := "Yapese", glottocode := some .yapese }

def palauan : Language :=
  { id := "palauan", name := "Palauan", glottocode := some .palauan }

def fijian_boumaa : Language :=
  { id := "fijian_boumaa", name := "Fijian (Boumaa)", glottocode := some .fijian }

def tuvaluan : Language :=
  { id := "tuvaluan", name := "Tuvaluan", glottocode := some .tuvalu }

def manam : Language :=
  { id := "manam", name := "Manam", glottocode := some .manam }

def sinaugoro : Language :=
  { id := "sinaugoro", name := "Sinaugoro", glottocode := some .sinaugoro }

def amele : Language :=
  { id := "amele", name := "Amele", glottocode := some .amele }

def klon : Language :=
  { id := "klon", name := "Klon", glottocode := some .klon }

def teiwa : Language :=
  { id := "teiwa", name := "Teiwa", glottocode := some .teiwa }

def mian : Language :=
  { id := "mian", name := "Mian", glottocode := some .mian }

def ekagi : Language :=
  { id := "ekagi", name := "Ekagi", glottocode := some .ekari }

def koiari : Language :=
  { id := "koiari", name := "Koiari", glottocode := some .grassKoiari }

def mauwake : Language :=
  { id := "mauwake", name := "Mauwake", glottocode := some .mauwake }

def arapesh : Language :=
  { id := "arapesh", name := "Arapesh", glottocode := none }

def skou : Language :=
  { id := "skou", name := "Skou", glottocode := some .skou }

def mundari : Language :=
  { id := "mundari", name := "Mundari", glottocode := some .mundari }

def santali : Language :=
  { id := "santali", name := "Santali", glottocode := some .santali }

def remo : Language :=
  { id := "remo", name := "Remo", glottocode := some .bondo }

def semalai : Language :=
  { id := "semalai", name := "Semalai", glottocode := some .semelai }

def palaung : Language :=
  { id := "palaung", name := "Palaung", glottocode := none }

def vietnamese : Language :=
  { id := "vietnamese", name := "Vietnamese", glottocode := some .vietnamese }

def khmer : Language :=
  { id := "khmer", name := "Khmer", glottocode := some .centralKhmer }

def sapuan : Language :=
  { id := "sapuan", name := "Sapuan", glottocode := some .sapuan }

def aleut : Language :=
  { id := "aleut", name := "Aleut", glottocode := some .aleut }

def west_greenlandic : Language :=
  { id := "west_greenlandic", name := "West Greenlandic", glottocode := some .kalaallisut }

def straits_salish : Language :=
  { id := "straits_salish", name := "Straits Salish", glottocode := some .northernStraitsSalish }

def navajo : Language :=
  { id := "navajo", name := "Navajo", glottocode := some .navajo }

def nishnaabemwin : Language :=
  { id := "nishnaabemwin", name := "Nishnaabemwin", glottocode := none }

def cherokee : Language :=
  { id := "cherokee", name := "Cherokee", glottocode := some .cherokee }

def kiowa : Language :=
  { id := "kiowa", name := "Kiowa", glottocode := some .kiowa }

def chimariko : Language :=
  { id := "chimariko", name := "Chimariko", glottocode := some .chimariko }

def kiliwa : Language :=
  { id := "kiliwa", name := "Kiliwa", glottocode := some .kiliwa }

def choctaw : Language :=
  { id := "choctaw", name := "Choctaw", glottocode := some .choctaw }

def crow : Language :=
  { id := "crow", name := "Crow", glottocode := some .crow }

def wappo : Language :=
  { id := "wappo", name := "Wappo", glottocode := some .wappo }

def nahuatl : Language :=
  { id := "nahuatl", name := "Nahuatl", glottocode := some .classicalNahuatl }

def comanche : Language :=
  { id := "comanche", name := "Comanche", glottocode := some .comanche }

def tumpisa_shoshone : Language :=
  { id := "tumpisa_shoshone", name := "Tümpisa Shoshone", glottocode := some .panamint }

def cupeno : Language :=
  { id := "cupeno", name := "Cupeño", glottocode := some .cupeño }

def sonora_yaqui : Language :=
  { id := "sonora_yaqui", name := "Sonora Yaqui", glottocode := some .yaqui }

def tohono_oodham : Language :=
  { id := "tohono_oodham", name := "Tohono O’odham", glottocode := some .tohonoOodham }

def tarascan : Language :=
  { id := "tarascan", name := "Tarascan", glottocode := some .purepecha }

def totonac : Language :=
  { id := "totonac", name := "Totonac", glottocode := some .yecuatlaTotonac }

def miskitu : Language :=
  { id := "miskitu", name := "Miskitu", glottocode := some .mískito }

def mixtec : Language :=
  { id := "mixtec", name := "Mixtec", glottocode := some .sanMiguelChalcatongo }

def wari : Language :=
  { id := "wari", name := "Wari’", glottocode := some .wari }

def yagua : Language :=
  { id := "yagua", name := "Yagua", glottocode := some .yagua }

def bare : Language :=
  { id := "bare", name := "Bare", glottocode := some .baré }

def tariana : Language :=
  { id := "tariana", name := "Tariana", glottocode := some .tariana }

def warekena : Language :=
  { id := "warekena", name := "Warekena", glottocode := none }

def paumari : Language :=
  { id := "paumari", name := "Paumarí", glottocode := some .paumari }

def apalai : Language :=
  { id := "apalai", name := "Apalai", glottocode := some .apalaí }

def hixkaryana : Language :=
  { id := "hixkaryana", name := "Hixkaryana", glottocode := some .hixkaryána }

def bororo : Language :=
  { id := "bororo", name := "Bororo", glottocode := some .bororo }

def kayapo : Language :=
  { id := "kayapo", name := "Kayapó", glottocode := some .mebengokre }

def piraha : Language :=
  { id := "piraha", name := "Pirahã", glottocode := some .pirahã }

def mbya_guarani : Language :=
  { id := "mbya_guarani", name := "Mbyá (Guaraní)", glottocode := some .mbyáGuaraní }

def urubu_kaapor : Language :=
  { id := "urubu_kaapor", name := "Urubu-Kaapor", glottocode := some .urubúKaapor }

def andoke : Language :=
  { id := "andoke", name := "Andoke", glottocode := some .andoque }

def aymara : Language :=
  { id := "aymara", name := "Aymara", glottocode := none }

def mapuche : Language :=
  { id := "mapuche", name := "Mapuche", glottocode := some .mapudungun }

def moseten : Language :=
  { id := "moseten", name := "Mosetén", glottocode := some .moseténChimané }

def urarina : Language :=
  { id := "urarina", name := "Urarina", glottocode := some .urarina }

def kwaza : Language :=
  { id := "kwaza", name := "Kwaza", glottocode := some .kwaza }

def albanian : Language :=
  { id := "albanian", name := "Albanian", glottocode := none }

def hittite : Language :=
  { id := "hittite", name := "Hittite", glottocode := some .hittite }

def tocharian : Language :=
  { id := "tocharian", name := "Tocharian", glottocode := none }

def armenian_classical : Language :=
  { id := "armenian_classical", name := "Armenian (Classical)", glottocode := some .classicalArmenian }

def armenian_middle : Language :=
  { id := "armenian_middle", name := "Armenian (Middle)", glottocode := some .middleArmenian }

def armenian_western : Language :=
  { id := "armenian_western", name := "Armenian (Western)", glottocode := some .westernArmenian }

def armenian_eastern : Language :=
  { id := "armenian_eastern", name := "Armenian (Eastern)", glottocode := some .easternArmenian }

def latvian : Language :=
  { id := "latvian", name := "Latvian", glottocode := some .latvian }

def lithuanian : Language :=
  { id := "lithuanian", name := "Lithuanian", glottocode := some .lithuanian }

def old_church_slavonic : Language :=
  { id := "old_church_slavonic", name := "Old Church Slavonic", glottocode := some .churchSlavic }

def belorussian : Language :=
  { id := "belorussian", name := "Belorussian", glottocode := some .belarusian }

def bulgarian : Language :=
  { id := "bulgarian", name := "Bulgarian", glottocode := some .bulgarian }

def macedonian : Language :=
  { id := "macedonian", name := "Macedonian", glottocode := some .macedonian }

def polish : Language :=
  { id := "polish", name := "Polish", glottocode := some .polish }

def russian : Language :=
  { id := "russian", name := "Russian", glottocode := some .russian }

def serbian_croatian : Language :=
  { id := "serbian_croatian", name := "Serbian/Croatian", glottocode := some .serbianCroatianBosnian }

def slovak : Language :=
  { id := "slovak", name := "Slovak", glottocode := some .slovak }

def slovenian : Language :=
  { id := "slovenian", name := "Slovenian", glottocode := some .slovenian }

def sorbian : Language :=
  { id := "sorbian", name := "Sorbian", glottocode := none }

def ukrainian : Language :=
  { id := "ukrainian", name := "Ukrainian", glottocode := some .ukrainian }

def old_irish : Language :=
  { id := "old_irish", name := "Old Irish", glottocode := some .oldIrish89thCentury }

def breton : Language :=
  { id := "breton", name := "Breton", glottocode := some .breton }

def manx : Language :=
  { id := "manx", name := "Manx", glottocode := some .manx }

def scottish_gaelic : Language :=
  { id := "scottish_gaelic", name := "Scottish Gaelic", glottocode := some .scottishGaelic }

def welsh : Language :=
  { id := "welsh", name := "Welsh", glottocode := some .welsh }

def latin : Language :=
  { id := "latin", name := "Latin", glottocode := some .latin }

def catalan : Language :=
  { id := "catalan", name := "Catalan", glottocode := some .catalan }

def french_old : Language :=
  { id := "french_old", name := "French (Old)", glottocode := some .oldFrench842Ca1400 }

def french_modern : Language :=
  { id := "french_modern", name := "French (Modern)", glottocode := some .french }

def italian : Language :=
  { id := "italian", name := "Italian", glottocode := some .italian }

def portuguese : Language :=
  { id := "portuguese", name := "Portuguese", glottocode := some .portuguese }

def romanian : Language :=
  { id := "romanian", name := "Romanian", glottocode := some .romanian }

def spanish : Language :=
  { id := "spanish", name := "Spanish", glottocode := some .spanish }

def gothic : Language :=
  { id := "gothic", name := "Gothic", glottocode := some .gothic }

def english_old : Language :=
  { id := "english_old", name := "English (Old)", glottocode := some .oldEnglishCa4501100 }

def icelandic_old : Language :=
  { id := "icelandic_old", name := "Icelandic (Old)", glottocode := some .oldNorse }

def afrikaans : Language :=
  { id := "afrikaans", name := "Afrikaans", glottocode := some .afrikaans }

def danish : Language :=
  { id := "danish", name := "Danish", glottocode := some .danish }

def dutch : Language :=
  { id := "dutch", name := "Dutch", glottocode := some .dutch }

def english_modern : Language :=
  { id := "english_modern", name := "English (Modern)", glottocode := some .english }

def faroese : Language :=
  { id := "faroese", name := "Faroese", glottocode := some .faroese }

def frisian : Language :=
  { id := "frisian", name := "Frisian", glottocode := some .westernFrisian }

def german : Language :=
  { id := "german", name := "German", glottocode := some .german }

def german_cimbrian : Language :=
  { id := "german_cimbrian", name := "German (Cimbrian)", glottocode := some .trediciCommuniCimbrian }

def icelandic_modern : Language :=
  { id := "icelandic_modern", name := "Icelandic (Modern)", glottocode := some .icelandic }

def norwegian : Language :=
  { id := "norwegian", name := "Norwegian", glottocode := some .norwegian }

def swedish : Language :=
  { id := "swedish", name := "Swedish", glottocode := some .swedish }

def yiddish : Language :=
  { id := "yiddish", name := "Yiddish", glottocode := some .easternYiddish }

def greek_ancient : Language :=
  { id := "greek_ancient", name := "Greek (Ancient)", glottocode := some .ionicAtticAncientGreek }

def sanskrit : Language :=
  { id := "sanskrit", name := "Sanskrit", glottocode := some .sanskrit }

def bagri : Language :=
  { id := "bagri", name := "Bagri", glottocode := some .bagri }

def hindi : Language :=
  { id := "hindi", name := "Hindi", glottocode := some .hindi }

def marathi : Language :=
  { id := "marathi", name := "Marathi", glottocode := some .marathi }

def nepali : Language :=
  { id := "nepali", name := "Nepali", glottocode := some .nepali }

def sinhalese : Language :=
  { id := "sinhalese", name := "Sinhalese", glottocode := some .sinhala }

def romani : Language :=
  { id := "romani", name := "Romani", glottocode := none }

def romani_vlax : Language :=
  { id := "romani_vlax", name := "Romani (Vlax)", glottocode := some .vlaxRomani }

def persian_old : Language :=
  { id := "persian_old", name := "Persian (Old)", glottocode := some .oldPersianCa600400BC }

def persian_middle : Language :=
  { id := "persian_middle", name := "Persian (Middle)", glottocode := some .pahlavi }

def sogdian : Language :=
  { id := "sogdian", name := "Sogdian", glottocode := some .sogdian }

def khotanese_gyazdian : Language :=
  { id := "khotanese_gyazdian", name := "Khotanese (Gyāźdian)", glottocode := some .khotanese }

def balochi : Language :=
  { id := "balochi", name := "Balochi", glottocode := none }

def gilyan : Language :=
  { id := "gilyan", name := "Gilyan", glottocode := some .gilaki }

def kurdish_kurmanji : Language :=
  { id := "kurdish_kurmanji", name := "Kurdish (Kurmanji)", glottocode := some .northernKurdish }

def kurdish_sorani : Language :=
  { id := "kurdish_sorani", name := "Kurdish (Sorani)", glottocode := some .centralKurdish }

def ossetian : Language :=
  { id := "ossetian", name := "Ossetian", glottocode := none }

def pashto : Language :=
  { id := "pashto", name := "Pashto", glottocode := none }

def shughni_rushan : Language :=
  { id := "shughni_rushan", name := "Shughni-Rushan", glottocode := some .shughni }

def tajik : Language :=
  { id := "tajik", name := "Tajik", glottocode := some .tajik }

def talysh : Language :=
  { id := "talysh", name := "Talysh", glottocode := some .northCentralTalysh }

def tat : Language :=
  { id := "tat", name := "Tat", glottocode := none }

def wakhi : Language :=
  { id := "wakhi", name := "Wakhi", glottocode := some .wakhi }

def yagnobi : Language :=
  { id := "yagnobi", name := "Yagnobi", glottocode := some .yagnobi }

def zazaki : Language :=
  { id := "zazaki", name := "Zazaki", glottocode := none }

def estonian : Language :=
  { id := "estonian", name := "Estonian", glottocode := some .estonian }

def ingrian : Language :=
  { id := "ingrian", name := "Ingrian", glottocode := some .ingrian }

def karelian : Language :=
  { id := "karelian", name := "Karelian", glottocode := some .karelian }

def livonian : Language :=
  { id := "livonian", name := "Livonian", glottocode := some .liv }

def lude : Language :=
  { id := "lude", name := "Lude", glottocode := some .ludian }

def veps : Language :=
  { id := "veps", name := "Veps", glottocode := some .veps }

def votic : Language :=
  { id := "votic", name := "Votic", glottocode := some .votic }

def saami_north : Language :=
  { id := "saami_north", name := "Saami (North)", glottocode := some .northSaami }

def saami_south : Language :=
  { id := "saami_south", name := "Saami (South)", glottocode := some .southSaami }

def saami_kildin : Language :=
  { id := "saami_kildin", name := "Saami (Kildin)", glottocode := some .kildinSaami }

def hungarian : Language :=
  { id := "hungarian", name := "Hungarian", glottocode := some .hungarian }

def khanty_ostyak : Language :=
  { id := "khanty_ostyak", name := "Khanty (Ostyak)", glottocode := none }

def mansi_vogul : Language :=
  { id := "mansi_vogul", name := "Mansi (Vogul)", glottocode := none }

def mari_cheremis : Language :=
  { id := "mari_cheremis", name := "Mari (Cheremis)", glottocode := none }

def mordva : Language :=
  { id := "mordva", name := "Mordva", glottocode := none }

def komi : Language :=
  { id := "komi", name := "Komi", glottocode := none }

def nganasan_tavgy : Language :=
  { id := "nganasan_tavgy", name := "Nganasan (Tavgy)", glottocode := some .nganasan }

def selkup : Language :=
  { id := "selkup", name := "Selkup", glottocode := some .selkup }

def manchu : Language :=
  { id := "manchu", name := "Manchu", glottocode := some .manchu }

def nanai : Language :=
  { id := "nanai", name := "Nanai", glottocode := some .nanai }

def negidal : Language :=
  { id := "negidal", name := "Negidal", glottocode := some .negidal }

def orochi : Language :=
  { id := "orochi", name := "Orochi", glottocode := some .oroch }

def orok : Language :=
  { id := "orok", name := "Orok", glottocode := some .orok }

def ulch : Language :=
  { id := "ulch", name := "Ulch", glottocode := some .ulch }

def azeri : Language :=
  { id := "azeri", name := "Azeri", glottocode := some .northAzerbaijani }

def chuvash : Language :=
  { id := "chuvash", name := "Chuvash", glottocode := some .chuvash }

def gagauz : Language :=
  { id := "gagauz", name := "Gagauz", glottocode := some .gagauz }

def karachay_balkar : Language :=
  { id := "karachay_balkar", name := "Karachay-Balkar", glottocode := some .karachayBalkar }

def karaim : Language :=
  { id := "karaim", name := "Karaim", glottocode := some .karaim }

def kazakh : Language :=
  { id := "kazakh", name := "Kazakh", glottocode := some .kazakh }

def kirghiz : Language :=
  { id := "kirghiz", name := "Kirghiz", glottocode := some .kirghiz }

def kumyk : Language :=
  { id := "kumyk", name := "Kumyk", glottocode := some .kumyk }

def nogai : Language :=
  { id := "nogai", name := "Nogai", glottocode := some .nogai }

def shor : Language :=
  { id := "shor", name := "Shor", glottocode := some .mrassuShorTutal }

def tatar : Language :=
  { id := "tatar", name := "Tatar", glottocode := some .tatar }

def turkish : Language :=
  { id := "turkish", name := "Turkish", glottocode := some .turkish }

def turkic_old : Language :=
  { id := "turkic_old", name := "Turkic (Old)", glottocode := some .oldTurkic }

def turkmen : Language :=
  { id := "turkmen", name := "Turkmen", glottocode := some .turkmen }

def uyghur : Language :=
  { id := "uyghur", name := "Uyghur", glottocode := some .uighur }

def uzbek : Language :=
  { id := "uzbek", name := "Uzbek", glottocode := some .northernUzbek }

def bonan : Language :=
  { id := "bonan", name := "Bonan", glottocode := some .bonan }

def buryat : Language :=
  { id := "buryat", name := "Buryat", glottocode := some .russiaBuriat }

def dagur : Language :=
  { id := "dagur", name := "Dagur", glottocode := some .dagur }

def kalmyk : Language :=
  { id := "kalmyk", name := "Kalmyk", glottocode := some .kalmyk }

def moghol : Language :=
  { id := "moghol", name := "Moghol", glottocode := some .mogholi }

def mongghul : Language :=
  { id := "mongghul", name := "Mongghul", glottocode := some .mongghul }

def oirat : Language :=
  { id := "oirat", name := "Oirat", glottocode := some .oiradKalmykDarkhat }

def ordos : Language :=
  { id := "ordos", name := "Ordos", glottocode := some .ordos }

def santa : Language :=
  { id := "santa", name := "Santa", glottocode := some .dongxiang }

def shira_yughur : Language :=
  { id := "shira_yughur", name := "Shira Yughur", glottocode := some .eastYugur }

def kott : Language :=
  { id := "kott", name := "Kott", glottocode := some .kott }

def yugh : Language :=
  { id := "yugh", name := "Yugh", glottocode := some .yugh }

def alutor : Language :=
  { id := "alutor", name := "Alutor", glottocode := some .alutor }

def kerek : Language :=
  { id := "kerek", name := "Kerek", glottocode := some .kerek }

def koryak : Language :=
  { id := "koryak", name := "Koryak", glottocode := some .koryak }

def georgian : Language :=
  { id := "georgian", name := "Georgian", glottocode := some .georgian }

def mingrelian : Language :=
  { id := "mingrelian", name := "Mingrelian", glottocode := some .mingrelian }

def laz_chan : Language :=
  { id := "laz_chan", name := "Laz (Chan)", glottocode := some .laz }

def svan : Language :=
  { id := "svan", name := "Svan", glottocode := some .svan }

def abaza : Language :=
  { id := "abaza", name := "Abaza", glottocode := some .abaza }

def adyghe : Language :=
  { id := "adyghe", name := "Adyghe", glottocode := some .westCircassian }

def kabardian : Language :=
  { id := "kabardian", name := "Kabardian", glottocode := some .kabardian }

def ubykh : Language :=
  { id := "ubykh", name := "Ubykh", glottocode := some .ubykh }

def chechen : Language :=
  { id := "chechen", name := "Chechen", glottocode := some .chechen }

def ingush : Language :=
  { id := "ingush", name := "Ingush", glottocode := some .ingush }

def batsbi : Language :=
  { id := "batsbi", name := "Batsbi", glottocode := some .bats }

def avar : Language :=
  { id := "avar", name := "Avar", glottocode := some .avar }

def andi : Language :=
  { id := "andi", name := "Andi", glottocode := some .andi }

def botlikh : Language :=
  { id := "botlikh", name := "Botlikh", glottocode := some .botlikh }

def bagvalal : Language :=
  { id := "bagvalal", name := "Bagvalal", glottocode := some .bagvalal }

def tsez : Language :=
  { id := "tsez", name := "Tsez", glottocode := some .tsez }

def tabasaran : Language :=
  { id := "tabasaran", name := "Tabasaran", glottocode := some .tabasaran }

def amharic : Language :=
  { id := "amharic", name := "Amharic", glottocode := some .amharic }

def arabic_gulf : Language :=
  { id := "arabic_gulf", name := "Arabic (Gulf)", glottocode := some .gulfArabic }

def arabic_moroccan : Language :=
  { id := "arabic_moroccan", name := "Arabic (Moroccan)", glottocode := some .moroccanArabic }

def assyrian_neo_aramaic : Language :=
  { id := "assyrian_neo_aramaic", name := "Assyrian Neo-Aramaic", glottocode := some .assyrianNeoAramaic }

def hebrew_biblical : Language :=
  { id := "hebrew_biblical", name := "Hebrew (Biblical)", glottocode := some .biblicalHebrew }

def maltese : Language :=
  { id := "maltese", name := "Maltese", glottocode := some .maltese }

/-- The broad sample of Appendix A: 148 languages chosen on a quasi-random basis, each with the type of its comparative construction, the expression of comparison on the adjective and of the relative superlative, and whether there is suppletion (section 1.3). The rows of Table A.1, in the order of the source (bobaljik-2012, Table A.1). -/
def broadSample : List Row := [
  { language := tamashek,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.verb, false, false, false⟩] },
  { language := hausa,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := lele,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mina,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := qimant,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := somali,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := arabic_std,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := neo_aramaic,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := hebrew,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.more, false, false, false⟩] },
  { language := khoekhoe_nama,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := khwe,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.positive, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := koromfe,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := ijo,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kana,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := ogbronuagum,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := banda,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := lingala,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := nandi,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := sotho_northern,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := zulu,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩, ⟨.morphological, true, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := lango,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mbay,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := koroboro_seno,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kanuri,
    region := [⟨.africa, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := irish,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := greek_modern,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := kashmiri,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := persian_farsi,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := czech,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := finnish,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := udmurt,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := nenets,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.unclear, false, false, false⟩] },
  { language := ket,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := even,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := evenki,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, true, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := khalkha,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := lezgian,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.more, true, false, false⟩] },
  { language := hunzib,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := abkhaz,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := bashkir,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := khakas,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tyvan,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := itelmen,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := chukchi,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := malayalam,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.intensified, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := ainu,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.periphrastic, false, true, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := nivkh,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.intensified, true, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := burushaski,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := yukagir,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := basque,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := asl,
    region := [⟨.eurasia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := cantonese,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := kunming,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.morphological, false, true, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mandarin,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := dzongkha,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, true, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kham,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := limbu,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := newar_dolokha,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := bisu,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := mongsen_ao,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.intensified, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mizo,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := dumi,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := lao,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := thai,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := japanese,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, true, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := korean,
    region := [⟨.eAsia, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.periphrastic, false, true, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := mayali,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := nunggubuyu,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.no, true, false, false⟩] },
  { language := arrernte,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := dyirbal,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := gumbaynggir,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := warlpiri,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := yindjibarndi,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kayardild,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := jingulu,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := amis,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := paiwan,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := puyuma,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, true, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, true, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := rukai,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, true, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := seediq,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := rapanui,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := maori,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.intensified, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := muna,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := pendau,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := yapese,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := palauan,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := fijian_boumaa,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tuvaluan,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.positive, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := manam,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := sinaugoro,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := amele,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩, ⟨.standard, true, false, false⟩],
    cmpr := [⟨.periphrastic, true, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := klon,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := teiwa,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.positive, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mian,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, true, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := ekagi,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := koiari,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mauwake,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := arapesh,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, true, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := skou,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mundari,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := santali,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := remo,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := semalai,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := palaung,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, true, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := vietnamese,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.other, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := khmer,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := sapuan,
    region := [⟨.pacific, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := aleut,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := west_greenlandic,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := straits_salish,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := navajo,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := nishnaabemwin,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := cherokee,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kiowa,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := chimariko,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, true, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kiliwa,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, true, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := choctaw,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := crow,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.other, false, false, false⟩],
    cmpr := [⟨.morphological, true, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := wappo,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := nahuatl,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := comanche,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, true, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tumpisa_shoshone,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := cupeno,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩, ⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.universal, false, true, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := sonora_yaqui,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tohono_oodham,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.intensified, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tarascan,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.other, false, false, false⟩],
    cmpr := [⟨.morphological, true, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := totonac,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := miskitu,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.absolute, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mixtec,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.no, true, false, false⟩] },
  { language := wari,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := yagua,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := bare,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tariana,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := warekena,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := paumari,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := apalai,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := hixkaryana,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.other, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := bororo,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kayapo,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.absolute, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := piraha,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mbya_guarani,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := urubu_kaapor,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := andoke,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.absolute, false, false, false⟩, ⟨.periphrastic, false, true, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := aymara,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩, ⟨.exceed, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mapuche,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.standard, false, false, false⟩],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.universal, true, false, false⟩],
    suppl := [] },
  { language := moseten,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.absolute, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := urarina,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.exceed, false, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kwaza,
    region := [⟨.americas, false, false, false⟩],
    family := [],
    cmprTyp := [⟨.conjoined, true, false, false⟩],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] }]

/-- The focused survey of Appendix B: 174 languages with morphological comparison or comparative suppletion and their relatives, each with the expression of comparison on the adjective and of the relative superlative, and whether there is suppletion (section 1.3). The rows of Table B.1, in the order of the source (bobaljik-2012, Table B.1). -/
def focusedSurvey : List Row := [
  { language := albanian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := hittite,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tocharian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, true, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := armenian_classical,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.universal, false, false, false⟩, ⟨.comparative, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := armenian_middle,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := armenian_western,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩, ⟨.morphological, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := armenian_eastern,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩, ⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := latvian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := lithuanian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := old_church_slavonic,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := belorussian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := bulgarian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := czech,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := macedonian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := polish,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := russian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := serbian_croatian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := slovak,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := slovenian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := sorbian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := ukrainian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := old_irish,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := breton,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := irish,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := manx,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := scottish_gaelic,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := welsh,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := latin,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := catalan,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := french_old,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := french_modern,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := italian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := portuguese,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := romanian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := spanish,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := gothic,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := english_old,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := icelandic_old,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := afrikaans,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := danish,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := dutch,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := english_modern,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := faroese,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := frisian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := german,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := german_cimbrian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := icelandic_modern,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := norwegian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := swedish,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := yiddish,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := greek_ancient,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := greek_modern,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := sanskrit,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := bagri,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := hindi,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := kashmiri,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.unclear, false, false, false⟩] },
  { language := marathi,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := nepali,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := sinhalese,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := romani,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := romani_vlax,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := persian_old,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := persian_middle,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := sogdian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := khotanese_gyazdian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := balochi,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := gilyan,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := kurdish_kurmanji,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩, ⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := kurdish_sorani,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := ossetian,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩, ⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := pashto,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩, ⟨.intensified, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := persian_farsi,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := shughni_rushan,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tajik,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.morphological, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := talysh,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tat,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := wakhi,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := yagnobi,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := zazaki,
    region := [],
    family := [⟨.indoEuropean, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.zero, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := estonian,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := finnish,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := ingrian,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := karelian,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := livonian,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩, ⟨.universal, false, false, false⟩, ⟨.definite, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := lude,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := veps,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := votic,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := saami_north,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := saami_south,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := saami_kildin,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := hungarian,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := khanty_ostyak,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mansi_vogul,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mari_cheremis,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mordva,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := komi,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := udmurt,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := nenets,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := nganasan_tavgy,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, true, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.unclear, false, false, false⟩] },
  { language := selkup,
    region := [],
    family := [⟨.uralic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := even,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := evenki,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, true, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := manchu,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := nanai,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, true, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := negidal,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.morphological, false, true, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := orochi,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := orok,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.universal, false, false, false⟩, ⟨.intensified, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := ulch,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := azeri,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := bashkir,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := chuvash,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := gagauz,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := karachay_balkar,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := karaim,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kazakh,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := khakas,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kirghiz,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kumyk,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := nogai,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := shor,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tatar,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := turkish,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := turkic_old,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, true, false, false⟩] },
  { language := turkmen,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, true, false, false⟩],
    sprl := [⟨.absolute, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tyvan,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := uyghur,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := uzbek,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := bonan,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := buryat,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.intensified, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := dagur,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kalmyk,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := khalkha,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := moghol,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := mongghul,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := oirat,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := ordos,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := santa,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := shira_yughur,
    region := [],
    family := [⟨.altaic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := ket,
    region := [],
    family := [⟨.yeniseian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kott,
    region := [],
    family := [⟨.yeniseian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.comparative, false, false, false⟩, ⟨.universal, false, false, false⟩],
    suppl := [⟨.yes, true, false, false⟩] },
  { language := yugh,
    region := [],
    family := [⟨.yeniseian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := itelmen,
    region := [],
    family := [⟨.chukotkoKamchatkan, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.none, false, false, false⟩],
    suppl := [⟨.no, false, false, false⟩] },
  { language := alutor,
    region := [],
    family := [⟨.chukotkoKamchatkan, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := chukchi,
    region := [],
    family := [⟨.chukotkoKamchatkan, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kerek,
    region := [],
    family := [⟨.chukotkoKamchatkan, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := koryak,
    region := [],
    family := [⟨.chukotkoKamchatkan, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := georgian,
    region := [],
    family := [⟨.kartvelian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := mingrelian,
    region := [],
    family := [⟨.kartvelian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := laz_chan,
    region := [],
    family := [⟨.kartvelian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := svan,
    region := [],
    family := [⟨.kartvelian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := abaza,
    region := [],
    family := [⟨.nwCaucasian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := abkhaz,
    region := [],
    family := [⟨.nwCaucasian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := adyghe,
    region := [],
    family := [⟨.nwCaucasian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, true, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := kabardian,
    region := [],
    family := [⟨.nwCaucasian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, true, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, true, false, false⟩] },
  { language := ubykh,
    region := [],
    family := [⟨.nwCaucasian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := chechen,
    region := [],
    family := [⟨.nakhDagestanian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := ingush,
    region := [],
    family := [⟨.nakhDagestanian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := batsbi,
    region := [],
    family := [⟨.nakhDagestanian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.morphological, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := avar,
    region := [],
    family := [⟨.nakhDagestanian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := andi,
    region := [],
    family := [⟨.nakhDagestanian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := botlikh,
    region := [],
    family := [⟨.nakhDagestanian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := bagvalal,
    region := [],
    family := [⟨.nakhDagestanian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := tsez,
    region := [],
    family := [⟨.nakhDagestanian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.noInformation, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := hunzib,
    region := [],
    family := [⟨.nakhDagestanian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := lezgian,
    region := [],
    family := [⟨.nakhDagestanian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.yes, true, false, false⟩] },
  { language := tabasaran,
    region := [],
    family := [⟨.nakhDagestanian, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := amharic,
    region := [],
    family := [⟨.semitic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := arabic_std,
    region := [],
    family := [⟨.semitic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := arabic_gulf,
    region := [],
    family := [⟨.semitic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := arabic_moroccan,
    region := [],
    family := [⟨.semitic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := assyrian_neo_aramaic,
    region := [],
    family := [⟨.semitic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := hebrew_biblical,
    region := [],
    family := [⟨.semitic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.zero, false, false, false⟩],
    sprl := [⟨.universal, false, false, false⟩, ⟨.definite, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] },
  { language := hebrew,
    region := [],
    family := [⟨.semitic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.periphrastic, false, true, false⟩],
    sprl := [⟨.periphrastic, false, false, false⟩],
    suppl := [⟨.yes, false, false, false⟩] },
  { language := maltese,
    region := [],
    family := [⟨.semitic, false, false, false⟩],
    cmprTyp := [],
    cmpr := [⟨.morphological, false, false, false⟩],
    sprl := [⟨.definite, false, false, false⟩],
    suppl := [⟨.notIndicated, false, false, false⟩] }]

end Bobaljik2012.StructureDataset
