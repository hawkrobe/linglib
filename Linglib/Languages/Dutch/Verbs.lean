module

public import Linglib.Morphology.Inflection.Paradigm.Agreement
public import Linglib.Syntax.Category.Auxiliary.Basic
public import Linglib.Syntax.Category.Verb.AuxiliarySelection
public import Linglib.Syntax.Category.Verb.Basic

/-!
# Dutch verbs

This file defines the Dutch verb as a lexical entry: the root `Verb` with the simplex verb it
is formed on and its formation, simplex, with a separable particle or with an inseparable
prefix, from which its infinitive and past participle follow. Broekhuis and Corver's grammar
forms the past participle with the circumfix *ge-…-d*, *ge-…-t* or *ge-…-en*: *gestraft*
'punished'. A verb with an unstressed prefix, *be-*, *ver-*, *ont-* or *her-*, never realizes
the *ge-* part, *ontdekt* 'discovered', while a particle precedes it, *opgebeld* 'called up'
and not *geopbeld*, which shows that the particle does not form a morphological unit with the
verb; under verb second the particle is stranded, *Jan belde Marie gisteren op* 'Jan called
Marie yesterday'.

The perfect auxiliary follows from the verb on a frame (`Dutch.Verbs.perfectAuxiliary`).
Transitive and intransitive verbs take *hebben*, and unaccusative verbs take *zijn* when they are
telic and *hebben* when they are atelic; a directional phrase makes a verb of motion unaccusative
and, if it bounds the path, telic, so *De jongen heeft gewandeld* 'the boy walked' but *De jongen
is naar Groningen gewandeld* 'the boy walked to Groningen'. *Blijven* 'stay', whose state
continues, takes *zijn*. Each entry records the auxiliaries its perfect takes, and the rule is
tested against them.

## Main definitions

* `Dutch.Verbs.Verb`: the entry.
* `Dutch.Verbs.Verb.pastParticiple`: the past participle, from the formation.
* `Dutch.Verbs.Verb.withPath`: the entry with a path phrase.
* `Dutch.Verbs.unaccusatives`: the entries the grammar classes as unaccusative.
* `Dutch.Verbs.perfectAuxiliary`: the auxiliary of the perfect of a verb on a frame.
* `Dutch.Verbs.inventory`: the entries.

## Main results

* `Dutch.Verbs.pastParticiple_particle`, `Dutch.Verbs.pastParticiple_prefix`: a particle
  precedes the *ge-* of the participle and a prefix replaces it.
* `Dutch.Verbs.opgebeld`, `Dutch.Verbs.ontdekt`: the grammar's examples.
* `Dutch.Verbs.perfect_withPath_intransitive`: a directional phrase gives an intransitive verb
  that selects it *zijn*.
* `Dutch.Verbs.perfectAuxiliary_mem`: the rule gives every entry an auxiliary its perfect takes.

## Implementation notes

* The participle of the simplex verb is stored without its *ge-*, as `German.Conjugation.Stem`
  stores it. An entry lists its third person singular present where an example has the finite
  verb, and does not conjugate further. The syntax of the particle, which the grammar and den
  Dikken analyse, is left to the studies.

## References

* [H. Broekhuis and N. Corver, *Syntax of Dutch, Volume I: Verbs and Verb Phrases 1:
  Characterization, Classification and Lexical Projection* (2026)][broekhuis-corver-2026e]
* [broekhuis-corver-2026f]
* [sorace-2000]
-/

@[expose] public section

namespace Dutch.Verbs

open ArgumentStructure
open _root_.Verb (PerfectAuxiliary)

/-- A verb is formed on a simplex verb either not at all, with a separable particle, which
precedes the *ge-* of the past participle, or with an unstressed inseparable prefix, whose past
participle has no *ge-*. -/
inductive Formation where
  | simplex
  | particle (form : String)
  | prefix (form : String)
  deriving DecidableEq, Repr

/-- The particle or prefix of a formation, empty for a simplex verb. -/
def Formation.form : Formation → String
  | .simplex => ""
  | .particle p => p
  | .prefix p => p

/-- A Dutch verb is the root entry with the simplex verb it is formed on and its formation. -/
structure Verb extends _root_.Verb where
  /-- The infinitive of the simplex verb. -/
  base : String
  /-- The past participle of the simplex verb without its *ge-*. -/
  participle : String
  /-- The formation. -/
  formation : Formation := .simplex
  /-- The third person singular present, where the entry lists it, as *laat* of *laten*. -/
  present : Option String := none
  deriving DecidableEq

namespace Verb

/-- The infinitive puts the particle or prefix before the simplex verb. -/
def infinitive (v : Verb) : String := v.formation.form ++ v.base

/-- The past participle has *ge-* on the simplex verb, after a particle, and replaced by a
prefix. -/
def pastParticiple (v : Verb) : String :=
  match v.formation with
  | .simplex => "ge" ++ v.participle
  | .particle p => p ++ "ge" ++ v.participle
  | .prefix p => p ++ v.participle

/-- The token of the past participle, which does not agree. -/
def participleWords (v : Verb) : List Word :=
  [{ form := v.pastParticiple, cat := .VERB
     features := .of (verbForm := some .Part) (tense := some .Past) }]

/-- A verb is separable when it is formed with a particle. -/
def IsSeparable (v : Verb) : Prop := ∃ p, v.formation = .particle p

instance (v : Verb) : Decidable v.IsSeparable :=
  match h : v.formation with
  | .particle p => isTrue ⟨p, h⟩
  | .simplex => isFalse fun ⟨_, h'⟩ ↦ by simp [h] at h'
  | .prefix _ => isFalse fun ⟨_, h'⟩ ↦ by simp [h] at h'

end Verb

/-- `simplex inf pp` is the simplex transitive verb with the infinitive `inf` and the past
participle `pp`, given with its *ge-*. -/
def simplex (inf pp : String) : Verb :=
  { morphs := [.root inf], valency := .ofFrame ArgumentFrame.np, base := inf,
    participle := match pp.toList with
      | 'g' :: 'e' :: r => String.ofList r
      | _ => pp }

/-- `particleVerb p v` is the verb formed on `v` with the separable particle `p`. -/
def particleVerb (p : String) (v : Verb) : Verb :=
  let w : Verb := { v with formation := .particle p }
  { w with morphs := [.root w.infinitive] }

/-- `prefixVerb p v` is the verb formed on `v` with the inseparable prefix `p`. -/
def prefixVerb (p : String) (v : Verb) : Verb :=
  let w : Verb := { v with formation := .prefix p }
  { w with morphs := [.root w.infinitive] }

/-- A particle precedes the *ge-* of the past participle. -/
theorem pastParticiple_particle (p : String) (v : Verb) :
    (particleVerb p v).pastParticiple = p ++ "ge" ++ v.participle := rfl

/-- A prefix replaces the *ge-* of the past participle. -/
theorem pastParticiple_prefix (p : String) (v : Verb) :
    (prefixVerb p v).pastParticiple = p ++ v.participle := rfl

theorem isSeparable_particleVerb_not_prefixVerb (p : String) (v : Verb) :
    (particleVerb p v).IsSeparable ∧ ¬ (prefixVerb p v).IsSeparable :=
  ⟨⟨p, rfl⟩, fun ⟨_, h⟩ ↦ by simp [prefixVerb] at h⟩

/-! ### Simplex verbs -/

/-- *straffen* 'punish', *gestraft*. -/
def straffen : Verb := simplex "straffen" "gestraft"

/-- *kussen* 'kiss', *gekust*. -/
def kussen : Verb := simplex "kussen" "gekust"

/-- *bellen* 'call', *gebeld*. -/
def bellen : Verb := simplex "bellen" "gebeld"

/-- *voeren* 'carry', *gevoerd*. -/
def voeren : Verb := simplex "voeren" "gevoerd"

/-- *halen* 'fetch', *gehaald*. -/
def halen : Verb := simplex "halen" "gehaald"

/-- *lezen* 'read', *gelezen*. -/
def lezen : Verb := simplex "lezen" "gelezen"

/-- *dekken* 'cover', *gedekt*. -/
def dekken : Verb := simplex "dekken" "gedekt"

/-- *dienen* 'serve', *gediend*. -/
def dienen : Verb := simplex "dienen" "gediend"

/-! ### Particle verbs -/

/-- *opbellen* 'call up', formed on *bellen* with *op*, *opgebeld*. -/
def opbellen : Verb := particleVerb "op" bellen

/-- *uitvoeren* 'carry out', formed on *voeren* with *uit*, *uitgevoerd*. -/
def uitvoeren : Verb := particleVerb "uit" voeren

/-- *afhalen* 'pick up', formed on *halen* with *af*, *afgehaald*. -/
def afhalen : Verb := particleVerb "af" halen

/-! ### Prefixed verbs -/

/-- *ontdekken* 'discover', formed on *dekken* with *ont-*, *ontdekt*. -/
def ontdekken : Verb := prefixVerb "ont" dekken

/-- *bedekken* 'cover', formed on *dekken* with *be-*, *bedekt*. -/
def bedekken : Verb := prefixVerb "be" dekken

/-- *verdienen* 'deserve, earn', formed on *dienen* with *ver-*, *verdiend*. -/
def verdienen : Verb := prefixVerb "ver" dienen

/-- *herhalen* 'repeat', formed on *halen* with *her-*, *herhaald*. -/
def herhalen : Verb := prefixVerb "her" halen

/-! ### Monadic verbs

The monadic verbs of [sorace-2000]'s Dutch examples and of the grammar's discussion of motion
verbs, each with the auxiliaries of its perfect. -/

/-- *komen* 'come', *kom - kwam - gekomen*, an unaccusative verb of motion to a goal. -/
def komen : Verb :=
  { simplex "komen" "gekomen" with
    perfectAuxiliaries := {.be},
    valency := .ofFrame ArgumentFrame.intransitive,
    direction := some .goal }

/-- *sterven* 'die' is an unaccusative verb denoting a transition, as in *De oude man is
gestorven*. -/
def sterven : Verb :=
  { simplex "sterven" "gestorven" with
    perfectAuxiliaries := {.be},
    valency := .ofFrame ArgumentFrame.intransitive [some {.changeOfState, .causallyAffected}] }

/-- *groeien* 'grow', an unaccusative verb of change along a scale of size. -/
def groeien : Verb :=
  { simplex "groeien" "gegroeid" with
    perfectAuxiliaries := {.be},
    valency := .ofFrame ArgumentFrame.intransitive,
    gradability := some { dimension := .generalSize } }

/-- *stijgen* 'rise', an unaccusative verb of change along a scale of height. -/
def stijgen : Verb :=
  { simplex "stijgen" "gestegen" with
    perfectAuxiliaries := {.be},
    valency := .ofFrame ArgumentFrame.intransitive,
    gradability := some { dimension := .height } }

/-- *blijven* 'stay' expresses that a state continues to exist (§1.2), with the auxiliary
*zijn*, as in *Was dan ook wat langer gebleven!* 'You should have stayed a bit longer!'. -/
def blijven : Verb :=
  { simplex "blijven" "gebleven" with
    perfectAuxiliaries := {.be},
    valency := .ofFrame ArgumentFrame.intransitive,
    phasal := some .continuation }

/-- *overblijven* 'remain, be left', formed on *blijven* with the particle *over*. -/
def overblijven : Verb := particleVerb "over" blijven

/-- *duren* 'last', stative. -/
def duren : Verb :=
  { simplex "duren" "geduurd" with
    perfectAuxiliaries := {.have},
    valency := .ofFrame ArgumentFrame.intransitive }

/-- *staan* 'stand' is a stative verb of location with *hebben*, as in *Jan heeft lang op het
perron gestaan*. -/
def staan : Verb :=
  { simplex "staan" "gestaan" with
    perfectAuxiliaries := {.have},
    valency := .ofFrame ArgumentFrame.intransitive }

/-- *bestaan* 'exist', formed on *staan* with the prefix *be-*. -/
def bestaan : Verb := prefixVerb "be" staan

/-- *blazen* 'blow', an intransitive activity with an agentive subject. -/
def blazen : Verb :=
  { simplex "blazen" "geblazen" with
    perfectAuxiliaries := {.have},
    valency := .ofFrame ArgumentFrame.intransitive [some activitySubjectProfile] }

/-- *werken* 'work', *gewerkt*, an intransitive activity with an agentive subject. -/
def werken : Verb :=
  { simplex "werken" "gewerkt" with
    perfectAuxiliaries := {.have},
    valency := .ofFrame ArgumentFrame.intransitive [some activitySubjectProfile] }

/-- *lopen* 'walk, run', *loop - liep - gelopen*, an intransitive verb of manner of motion. -/
def lopen : Verb :=
  { simplex "lopen" "gelopen" with
    perfectAuxiliaries := {.be, .have},
    valency := .ofFrames [ArgumentFrame.intransitive, ArgumentFrame.spatialPP],
    direction := some .place }

/-- *wandelen* 'walk' is an intransitive verb of manner of motion, as in *De jongen heeft
gewandeld*. -/
def wandelen : Verb :=
  { simplex "wandelen" "gewandeld" with
    perfectAuxiliaries := {.be, .have},
    valency := .ofFrames [ArgumentFrame.intransitive, ArgumentFrame.spatialPP],
    direction := some .place }

/-- *rollen* 'roll', an intransitive verb of manner of motion. -/
def rollen : Verb :=
  { simplex "rollen" "gerold" with
    perfectAuxiliaries := {.be, .have},
    valency := .ofFrames [ArgumentFrame.intransitive, ArgumentFrame.spatialPP],
    direction := some .place }

/-! ### The perfect auxiliary -/

/-- The predicate the entry `v` forms with a path phrase of reading `p`. -/
def Verb.withPath (v : Verb) (p : Locative) : Verb :=
  { v with toVerb := v.toVerb.withPath p }

@[simp] theorem Verb.toVerb_withPath (v : Verb) (p : Locative) :
    (v.withPath p).toVerb = v.toVerb.withPath p := rfl

/-- The verbs of the inventory that [broekhuis-corver-2026e] class as unaccusative: *groeien* and
*sterven* in the sample of unaccusative verbs (29), *stijgen* in the discussion of nominalization
in *-er*, *komen* in that of particle verbs with a prepositional object, and *staan* with the
location verbs. By Table 3 an unaccusative verb has a theme as its subject and no impersonal
passive, and its participle is used attributively when it is telic. -/
def unaccusatives : List Verb := [komen, sterven, groeien, stijgen, staan]

/-- The auxiliary of the perfect of `v` on the frame `fr` ([broekhuis-corver-2026e] §§2.1–2.2) is
*zijn* on an intransitive frame for a verb of motion with a direction, as a directional phrase
gives a verb of manner of motion one, and for an unaccusative verb that denotes a transition from
one state to another, to an endpoint or along a scale, the grammar's telic unaccusatives. It is
*hebben* otherwise, for transitive and intransitive verbs and for the unaccusative verbs without a
transition, and *zijn* for *blijven*, whose state continues. -/
def perfectAuxiliary (v : Verb) (fr : ArgumentFrame) : PerfectAuxiliary :=
  if v.phasal = some .continuation then .be
  else if fr.IsIntransitive ∧ ((∃ d ∈ v.direction, d ≠ .place) ∨ v ∈ unaccusatives ∧
      ((∃ θ ∈ v.slotProfile? .external, .changeOfState ∈ θ) ∨ v.gradability.isSome)) then .be
  else .have

/-- A directional phrase gives an intransitive verb that selects it *zijn*, as in *De jongen is
naar Groningen gewandeld* (§2.2, (274b)). -/
theorem perfect_withPath_intransitive {v : Verb} {p : Locative}
    (hv : v.valency.TakesSpatial) (hp : p.mode.direction ≠ .place) :
    perfectAuxiliary (v.withPath p) .intransitive = .be := by
  simp [perfectAuxiliary, Verb.withPath, _root_.Verb.withPath, hv, hp,
    ArgumentFrame.intransitive, ArgumentFrame.IsIntransitive]

/-- *Wandelen* takes *hebben*, with *zijn* under a directional phrase and *hebben* under a
locational one (§2.2, (273)–(275)). -/
example : perfectAuxiliary wandelen .intransitive = .have ∧
    perfectAuxiliary (wandelen.withPath (.ofCase .ill)) .intransitive = .be ∧
    perfectAuxiliary (wandelen.withPath (.ofCase .ine)) .intransitive = .have := by
  decide

/-- The present of the auxiliaries *zijn* and *hebben*, *ben* and *heb* in the first person
singular ([broekhuis-corver-2026e]). -/
def auxiliaryPresent : _root_.Verb.PerfectAuxiliary → Agreement.Paradigm String
  | .be => Agreement.Features.personNumberCells.zip
    ["ben", "bent", "is", "zijn", "zijn", "zijn"]
  | .have => Agreement.Features.personNumberCells.zip
    ["heb", "hebt", "heeft", "hebben", "hebben", "hebben"]

/-- The perfect with *zijn* or *hebben*: the auxiliary in the present indicative determines the
past participle. *hebben* has the infinitive of *na lang geregend te hebben* 'after raining for
a long time' ([broekhuis-corver-2026e]). -/
def perfect (a : _root_.Verb.PerfectAuxiliary) : Auxiliary.Construction where
  finite := [(.finite .Pres (some .Ind), auxiliaryPresent a)]
  others := match a with
    | .have => [⟨"hebben", .of (verbForm := some .Inf)⟩]
    | .be => []
  determines := .pastParticiple

/-! ### Verbs with a bare infinitival

A bare infinitival has neither *om* nor *te*. Its subject is controlled under *willen* and is
realized as an accusative noun phrase under the perception verb *zien* and the causative and
permissive verb *laten* ([broekhuis-corver-2026f]). The section also has two verbs for the end of
a verb cluster. -/

/-- The frame with a bare infinitival whose subject is controlled, as in *Jan wil een boek
kopen*. -/
def controlInfinitival : ArgumentFrame :=
  ⟨some .nominal, [.clausal { coding := {.infinitive}, subject := {.null} }]⟩

/-- The frame with a bare infinitival whose subject is an accusative noun phrase, as in *Jan zag
haar op de hei lopen*. -/
def accusativeInfinitival : ArgumentFrame :=
  ⟨some .nominal, [.clausal { coding := {.infinitive}, subject := {.overt (some .acc)} }]⟩

/-- *schrijven* 'write', a transitive verb, as in *Jan heeft de brief geschreven*. -/
def schrijven : Verb := simplex "schrijven" "geschreven"

/-- *liegen* 'lie, tell a lie', an intransitive verb. -/
def liegen : Verb :=
  { simplex "liegen" "gelogen" with valency := .ofFrame ArgumentFrame.intransitive }

/-- *willen* 'want' takes a finite clause or a bare infinitival with a controlled subject, and
not an infinitival with *te*. -/
def willen : Verb :=
  { simplex "willen" "gewild" with
    valency := .ofFrames [controlInfinitival, ArgumentFrame.finiteClause]
      (controllers := [some 0, none]),
    present := some "wil" }

/-- *zien* 'see' takes an object, as in *Jan zag het schilderij*, or a bare infinitival with an
accusative subject, as in *dat Jan Peter dat boek ziet lezen*. -/
def zien : Verb :=
  { simplex "zien" "gezien" with
    valency := .ofFrames [ArgumentFrame.np, accusativeInfinitival],
    present := some "ziet" }

/-- *laten* 'make, let' takes a bare infinitival with an accusative subject, as in *dat Marie
Peter het boek laat lezen*. It takes no nominal complement, so the noun phrase is the subject of
the infinitival and not an object of *laten*. -/
def laten : Verb :=
  { simplex "laten" "gelaten" with
    valency := .ofFrame accusativeInfinitival, present := some "laat" }

/-! ### The inventory -/

/-- `inventory` lists the entries. -/
def inventory : List Verb :=
  [straffen, kussen, bellen, voeren, halen, lezen, dekken, dienen,
   opbellen, uitvoeren, afhalen, ontdekken, bedekken, verdienen, herhalen,
   komen, sterven, groeien, stijgen, blijven, overblijven, duren, staan, bestaan, blazen, werken,
   lopen, wandelen, rollen, schrijven, liegen, laten, zien, willen]

/-- The rule gives every entry on its basic frame an auxiliary its perfect takes. -/
theorem perfectAuxiliary_mem : ∀ v ∈ inventory, v.perfectAuxiliaries.Nonempty →
    perfectAuxiliary v (v.valency.frames.headD .intransitive) ∈ v.perfectAuxiliaries := by
  decide

theorem form_eq_infinitive : ∀ v ∈ inventory, v.form = v.infinitive := by decide

theorem takesSpatial_of_direction_eq_place :
    ∀ v ∈ inventory, v.direction = some .place → v.valency.TakesSpatial := by
  decide

/-- *opgebeld* and *uitgevoerd*, with the particle before *ge-*. -/
theorem opgebeld :
    opbellen.pastParticiple = "opgebeld" ∧ uitvoeren.pastParticiple = "uitgevoerd" := by
  decide

/-- *ontdekt* and *verdiend*, without *ge-*. -/
theorem ontdekt :
    ontdekken.pastParticiple = "ontdekt" ∧ verdienen.pastParticiple = "verdiend" := by
  decide

theorem ge_after_formation_iff :
    ∀ v ∈ inventory,
      (['g', 'e'] <+: (v.pastParticiple.toList.drop v.formation.form.length) ↔
        v.IsSeparable ∨ v.formation = .simplex) := by
  decide

end Dutch.Verbs
