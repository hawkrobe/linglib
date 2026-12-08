module

public import Linglib.Morphology.Inflection.Paradigm.Agreement
public import Linglib.Syntax.Category.Auxiliary.Basic
public import Linglib.Languages.German.Case
public import Linglib.Languages.German.Conjugation
public import Linglib.Syntax.Category.Verb.Basic
public import Linglib.Syntax.Category.Verb.CaseFrame
public import Linglib.Syntax.Voice.Basic
public import Linglib.Syntax.Clause.ParticipantCoding
public import Linglib.Syntax.Voice.Alternation

/-!
# German verbs

This file defines the German verb as a lexical entry: the root `Verb` with its case frame and its
stem, the infinitive, third person singular present and past and past participle its conjugation
is built from. The stem of a weak verb is built from its
infinitive and that of a verb with a prefix from the verb it is formed on, by the rules of
`German.Conjugation`, so that *bestraft* comes from *strafen* and *zeigt an* from *zeigen*; a
strong verb gives its own principal parts. A verb whose only object is in the dative, as *danken*
'thank' and *gratulieren* 'congratulate' are, records the dative in its case frame. A verb of
motion records the direction of its theme's path, from which, with its frame, the auxiliary of its
perfect follows (`German.perfectAuxiliary`).

The entries are the verbs the studies use: a few causative and attitude verbs, *bauen* 'build',
the simple, change-of-state and prefixed verbs of Benz's resultatives and nominalizations, the
sixteen occasion verbs whose presuppositions Solstad and Bott test for projection, and the
predicates of Schwarzer's experiments, four that take a *dass*-clause and four that do not,
*helfen* 'help', whose dative passive Zaenen, Maling and Thráinsson set beside the Icelandic one,
and the intransitive verbs of Durrell's rule for the perfect auxiliary (§12.3.2). The
present tense of *kaufen* 'buy' is the paradigm Dalrymple and Kaplan use for indeterminate
agreement.

## Main definitions

* `German.Verb`: the entry, the root `Verb` with its case frame and its stem.
* `German.Verb.ofStem`: the entry with the forms of a stem.
* `German.Verb.withPath`: the entry with a path phrase.
* `German.Verbs.allVerbs`: the entries.
* `German.Verbs.kaufen`: the present tense of *kaufen*.

## References

* [durrell-2011]
* [benz-2025]
* [solstad-bott-2024]
* [schwarzer-2026]
* [zaenen-maling-thrainsson-1985]
* [dalrymple-kaplan-2000]
-/

@[expose] public section

namespace German

/-- A German verb is the root entry with its case frame and its stem. -/
structure Verb extends _root_.Verb, _root_.Verb.CaseFrame Case where
  subject := .nom
  /-- The stem, from which the verb conjugates. -/
  stem : Conjugation.Stem
  deriving BEq

/-- `Verb.ofStem s` is the entry cited by the infinitive of `s`, with its forms and no further
lexical information. -/
def Verb.ofStem (s : Conjugation.Stem) : Verb := { morphs := [.root s.infinitive], stem := s }

/-- The token of the past participle, which does not agree as part of the perfect. -/
def Verb.participleWords (v : Verb) : List Word :=
  [{ form := v.stem.pastParticiple, cat := .VERB
     features := .of (verbForm := some .Part) (tense := some .Past) }]

/-- The predicate the entry `v` forms with a path phrase of reading `p`. -/
def Verb.withPath (v : Verb) (p : Locative) : Verb :=
  { v with toVerb := v.toVerb.withPath p }

@[simp] theorem Verb.toVerb_withPath (v : Verb) (p : Locative) :
    (v.withPath p).toVerb = v.toVerb.withPath p := rfl

namespace Verbs

open ArgumentStructure Conjugation

/-! ### Voice -/

/-- The passive of a frame with the auxiliary *werden* and the past participle. -/
def werdenPassive (fr : ArgumentFrame := .np) : Voice :=
  (Voice.passive fr).marked [.free "werden"]

/-! ### Causative verbs -/

/-- *lassen* 'let' is a permissive causative with a small clause, as in *Sie ließ ihn gehen* 'she
let him go'. -/
def lassen : Verb :=
  { Verb.ofStem (strong "lassen" "lässt" "ließ" "gelassen") with
    valency := .ofFrame ArgumentFrame.smallClause.withObject (controller := some 1)
    objects := [.acc] }

/-- *machen* 'make' is the productive causative, as in *Das macht mich traurig* 'that makes me
sad'. -/
def machen : Verb :=
  { Verb.ofStem (weak "machen") with
    valency := .ofFrame ArgumentFrame.smallClause.withObject (controller := some 1)
    objects := [.acc] }

/-- *töten* 'kill' is a lexical causative formed on the adjective *tot* 'dead'. -/
def toeten : Verb :=
  { Verb.ofStem (weak "töten") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *bauen* 'build' is a transitive verb of creation, as in *Borromini baute diese Kirche*
'Borromini built this church'. -/
def bauen : Verb :=
  { Verb.ofStem (weak "bauen") with valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-! ### Verbs of Benz's resultatives and nominalizations -/

/-- *hämmern* 'hammer' is a transitive verb. -/
def haemmern : Verb :=
  { Verb.ofStem (weak "hämmern") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *malen* 'paint' is a transitive verb. -/
def malen : Verb :=
  { Verb.ofStem (weak "malen") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *bemalen* 'paint over' is formed on *malen* with the inseparable *be-*, and its object
undergoes a change of state. -/
def bemalen : Verb :=
  { Verb.ofStem (malen.stem.inseparable "be") with
    valency := .ofFrame ArgumentFrame.np [none, some accomplishmentObjectProfile],
    objects := [.acc] }

/-- *küssen* 'kiss' is a transitive verb. -/
def kuessen : Verb :=
  { Verb.ofStem (weak "küssen") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *führen* 'lead' is a transitive verb. -/
def fuehren : Verb :=
  { Verb.ofStem (weak "führen") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *einführen* 'introduce' is formed on *führen* with the separable *ein-*, and its object
undergoes a change of state. -/
def einfuehren : Verb :=
  { Verb.ofStem (fuehren.stem.separable "ein") with
    valency := .ofFrame ArgumentFrame.np [none, some accomplishmentObjectProfile],
    objects := [.acc] }

/-- *rauben* 'rob' is a transitive verb. -/
def rauben : Verb :=
  { Verb.ofStem (weak "rauben") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *verkaufen* 'sell' is formed on *kaufen* with the inseparable *ver-*. -/
def verkaufen : Verb :=
  { Verb.ofStem ((weak "kaufen").inseparable "ver") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *rennen* 'run' is an irregular weak verb and a verb of manner of motion, which displaces its
subject with no direction. -/
def rennen : Verb :=
  { Verb.ofStem (strong "rennen" "rennt" "rannte" "gerannt") with
    perfectAuxiliaries := {.be},
    valency := .ofFrames [ArgumentFrame.intransitive, ArgumentFrame.spatialPP],
    direction := some .place }

/-- *brechen* 'break' is a transitive verb. -/
def brechen : Verb :=
  { Verb.ofStem (strong "brechen" "bricht" "brach" "gebrochen") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *zerbrechen* 'break' is a lexical causative formed on *brechen* with the inseparable *zer-*. -/
def zerbrechen : Verb :=
  { Verb.ofStem (brechen.stem.inseparable "zer") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *frieren* 'freeze' expresses a change of state its subject undergoes, *der See ist gefroren*
'the lake has frozen', and is also an impersonal verb, *es hat in der Nacht gefroren* 'there was
a frost in the night' ([durrell-2011] §12.3.2c). -/
def frieren : Verb :=
  { Verb.ofStem (strong "frieren" "friert" "fror" "gefroren") with
    perfectAuxiliaries := {.be, .have},
    valency := .of [(ArgumentFrame.intransitive, [0]), (ArgumentFrame.impersonal, [])]
      [some {.changeOfState, .causallyAffected}] }

/-- *schießen* 'shoot' is a transitive verb. -/
def schiessen : Verb :=
  { Verb.ofStem (strong "schießen" "schießt" "schoss" "geschossen") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *schämen* 'be ashamed' is inherently reflexive, *sich schämen*. -/
def schaemen : Verb :=
  { Verb.ofStem (weak "schämen") with valency := .ofFrame ArgumentFrame.intransitive }

/-- *beobachten* 'observe' is formed with the inseparable *be-*. -/
def beobachten : Verb :=
  { Verb.ofStem ((weak "obachten").inseparable "be") with
    valency := .ofFrame ArgumentFrame.np,
    objects := [.acc] }

/-- *verbinden* 'connect' is formed on *binden* with the inseparable *ver-*. -/
def verbinden : Verb :=
  { Verb.ofStem ((strong "binden" "bindet" "band" "gebunden").inseparable "ver") with
    valency := .ofFrame ArgumentFrame.np,
    objects := [.acc] }

/-! ### Attitude verbs -/

/-- *hoffen* 'hope' is a positive preferential attitude verb. -/
def hoffen : Verb :=
  { Verb.ofStem (weak "hoffen") with
    valency := .ofFrame ArgumentFrame.finiteClause
    attitude := some (.preferential .positive) }

/-- *wünschen* 'wish' is a positive preferential attitude verb. -/
def wuenschen : Verb :=
  { Verb.ofStem (weak "wünschen") with
    valency := .ofFrame ArgumentFrame.finiteClause
    attitude := some (.preferential .positive) }

/-- *fürchten* 'fear' is a negative preferential attitude verb. -/
def fuerchten : Verb :=
  { Verb.ofStem (weak "fürchten") with
    valency := .ofFrame ArgumentFrame.finiteClause
    attitude := some (.preferential .negative) }

/-- *befürchten* 'be afraid of' is formed on *fürchten* with the inseparable *be-*. -/
def befuerchten : Verb :=
  { Verb.ofStem (fuerchten.stem.inseparable "be") with
    valency := .ofFrame ArgumentFrame.finiteClause
    attitude := some (.preferential .negative) }

/-- *sorgen* 'worry' is used reflexively, *sich sorgen*, and is based on uncertainty. A reflexive
verb, it forms no passive ([durrell-2011] §15.2). -/
def sorgen : Verb :=
  { Verb.ofStem (weak "sorgen") with
    valency := .ofFrame ArgumentFrame.finiteClause
    attitude := some (.preferential .negative) }

/-! ### Occasion verbs

An occasion verb presupposes an earlier eventuality of its object's that occasions the action:
*bestrafen* 'punish' presupposes a wrong, *belohnen* 'reward' a merit. -/

/-- *bestrafen* 'punish' is formed on *strafen* with the inseparable *be-*. -/
def bestrafen : Verb :=
  { Verb.ofStem ((weak "strafen").inseparable "be") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *belohnen* 'reward' is formed on *lohnen* with the inseparable *be-*. -/
def belohnen : Verb :=
  { Verb.ofStem ((weak "lohnen").inseparable "be") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *loben* 'praise' is a weak verb. -/
def loben : Verb :=
  { Verb.ofStem (weak "loben") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *kritisieren* 'criticize' is a verb in *-ieren*. -/
def kritisieren : Verb :=
  { Verb.ofStem (weak "kritisieren") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *danken* 'thank' takes its object in the dative. -/
def danken : Verb :=
  { Verb.ofStem (weak "danken") with
    valency := .ofFrame ArgumentFrame.np, objects := [.dat] }

/-- *verklagen* 'sue' is formed on *klagen* with the inseparable *ver-*. -/
def verklagen : Verb :=
  { Verb.ofStem ((weak "klagen").inseparable "ver") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *gratulieren* 'congratulate' takes its object in the dative. -/
def gratulieren : Verb :=
  { Verb.ofStem (weak "gratulieren") with
    valency := .ofFrame ArgumentFrame.np, objects := [.dat] }

/-- *zurechtweisen* 'reprimand' is formed on *weisen* with the separable *zurecht-*. -/
def zurechtweisen : Verb :=
  { Verb.ofStem ((strong "weisen" "weist" "wies" "gewiesen").separable "zurecht") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *anzeigen* 'report (to the authorities)' is formed on *zeigen* with the separable *an-*. -/
def anzeigen : Verb :=
  { Verb.ofStem ((weak "zeigen").separable "an") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *auszeichnen* 'honour (with an award)' is formed on *zeichnen* with the separable *aus-*. -/
def auszeichnen : Verb :=
  { Verb.ofStem ((weak "zeichnen").separable "aus") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *belangen* 'prosecute' is formed on *langen* with the inseparable *be-*. -/
def belangen : Verb :=
  { Verb.ofStem ((weak "langen").inseparable "be") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *ehren* 'honour' is a weak verb. -/
def ehren : Verb :=
  { Verb.ofStem (weak "ehren") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *entlassen* 'dismiss' is formed on *lassen* with the inseparable *ent-*. -/
def entlassen : Verb :=
  { Verb.ofStem (lassen.stem.inseparable "ent") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *rächen* 'avenge' is used reflexively with *an*, *sich rächen an* 'take revenge on', the
reflexive its accusative object. -/
def raechen : Verb :=
  { Verb.ofStem (weak "rächen") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *revanchieren* 'return the favour' is used reflexively with *bei*, *sich revanchieren bei*,
the reflexive its accusative object. -/
def revanchieren : Verb :=
  { Verb.ofStem (weak "revanchieren") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *zur Verantwortung ziehen* 'hold accountable' is a phrase whose noun phrase stands where a
separable particle would. -/
def zurVerantwortungZiehen : Verb :=
  { Verb.ofStem
      { infinitive := "zur Verantwortung ziehen", present := "zieht zur Verantwortung",
        past := "zog zur Verantwortung", participle := "zur Verantwortung gezogen",
        prefixGe := false } with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-! ### Predicates of Schwarzer's experiments -/

/-- *beenden* 'end' is formed on *enden* with the inseparable *be-*, and takes a noun phrase and no
*dass*-clause. -/
def beenden : Verb :=
  { Verb.ofStem ((weak "enden").inseparable "be") with
    valency := .ofFrame ArgumentFrame.np,
    objects := [.acc] }

/-- *streichen* 'cancel' takes a noun phrase and no *dass*-clause. -/
def streichen : Verb :=
  { Verb.ofStem (strong "streichen" "streicht" "strich" "gestrichen") with
    valency := .ofFrame ArgumentFrame.np,
    objects := [.acc] }

/-- *übereilen* 'rush' is formed on *eilen* with the inseparable *über-*, and takes a noun phrase
and no *dass*-clause. -/
def uebereilen : Verb :=
  { Verb.ofStem ((weak "eilen").inseparable "über") with
    valency := .ofFrame ArgumentFrame.np, objects := [.acc] }

/-- *entwickeln* 'develop' is formed on *wickeln* with the inseparable *ent-*, and takes a noun
phrase and no *dass*-clause. -/
def entwickeln : Verb :=
  { Verb.ofStem ((weak "wickeln").inseparable "ent") with
    valency := .ofFrame ArgumentFrame.np,
    objects := [.acc] }

/-- *veranlassen* 'induce' is a weak verb formed with *ver-* on the noun *Anlass* 'occasion', and
takes a noun phrase or a *dass*-clause. -/
def veranlassen : Verb :=
  { Verb.ofStem ((weak "anlassen").inseparable "ver") with
    valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.finiteClause],
      objects := [.acc] }

/-- *vergessen* 'forget' takes a noun phrase or a *dass*-clause; its *ver-* is not separable from
a simple verb of today. -/
def vergessen : Verb :=
  { Verb.ofStem
      { infinitive := "vergessen", present := "vergisst", past := "vergaß",
        participle := "vergessen", prefixGe := false } with
    valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.finiteClause],
    objects := [.acc] }

/-- *erwarten* 'expect' is formed on *warten* with the inseparable *er-*, and takes a noun phrase
or a *dass*-clause. -/
def erwarten : Verb :=
  { Verb.ofStem ((weak "warten").inseparable "er") with
    valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.finiteClause],
    objects := [.acc] }

/-- *beschließen* 'decide' is formed on *schließen* with the inseparable *be-*, and takes a noun
phrase or a *dass*-clause. -/
def beschliessen : Verb :=
  { Verb.ofStem ((strong "schließen" "schließt" "schloss" "geschlossen").inseparable "be") with
    valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.finiteClause],
      objects := [.acc] }

/-! ### Verbs with a dative object -/

/-- *helfen* 'help' takes its object in the dative, which stays dative in the passive *Ihm wurde
geholfen* 'he was helped' ([zaenen-maling-thrainsson-1985] (78)). -/
def helfen : Verb :=
  { Verb.ofStem (strong "helfen" "hilft" "half" "geholfen") with
    valency := .ofFrame ArgumentFrame.np, objects := [.dat] }

/-! ### The entries -/

/-! ### Intransitive verbs of motion and state

The verbs by which [durrell-2011] §12.3.2 illustrates the choice between *haben* and *sein* in the
perfect, with the principal parts of Table 12.12. -/

/-- *laufen* 'run' is a strong verb of manner of motion, which displaces its subject with no
direction. -/
def laufen : Verb :=
  { Verb.ofStem (strong "laufen" "läuft" "lief" "gelaufen") with
    perfectAuxiliaries := {.be},
    valency := .ofFrames [ArgumentFrame.intransitive, ArgumentFrame.spatialPP],
    direction := some .place }

/-- *ankommen* 'arrive' is formed on *kommen* with the separable *an-*, a verb of motion to a goal:
*Um die Zeit werden wir schon angekommen sein*. -/
def ankommen : Verb :=
  { Verb.ofStem ((strong "kommen" "kommt" "kam" "gekommen").separable "an") with
    perfectAuxiliaries := {.be},
    valency := .ofFrame ArgumentFrame.intransitive,
    direction := some .goal }

/-- *tanzen* 'dance' names the activity as such, *Ich habe als junger Mann viel getanzt*, and
expresses movement from one place to another only with a directional phrase, *Er ist aus dem
Zimmer getanzt* (§12.3.2c). -/
def tanzen : Verb :=
  { Verb.ofStem (weak "tanzen") with
    perfectAuxiliaries := {.be, .have},
    valency := .ofFrames [ArgumentFrame.intransitive, ArgumentFrame.spatialPP]
      [some activitySubjectProfile, none]}

/-- *arbeiten* 'work' denotes a continuous action, *Ich habe gestern lange gearbeitet*. -/
def arbeiten : Verb :=
  { Verb.ofStem (weak "arbeiten") with
    perfectAuxiliaries := {.have},
    valency := .ofFrame ArgumentFrame.intransitive [some activitySubjectProfile] }

/-- *bleiben* 'stay, remain' denotes the continuation of a state, *Wir sind in Dessau geblieben*. -/
def bleiben : Verb :=
  { Verb.ofStem (strong "bleiben" "bleibt" "blieb" "geblieben") with
    perfectAuxiliaries := {.be},
    valency := .ofFrame ArgumentFrame.intransitive,
    phasal := some .continuation }

/-- *liegen* 'lie' denotes a state, *ich habe gelegen* in standard German in Germany, where South
German commonly has *ich bin gelegen*. -/
def liegen : Verb :=
  { Verb.ofStem (strong "liegen" "liegt" "lag" "gelegen") with
    perfectAuxiliaries := {.have},
    valency := .ofFrame ArgumentFrame.intransitive }

/-- `allVerbs` lists the entries. -/
def allVerbs : List Verb :=
  [lassen, machen, toeten, bauen,
   haemmern, malen, bemalen, kuessen, fuehren, einfuehren, rauben, verkaufen, rennen,
   brechen, zerbrechen, frieren, schiessen, schaemen, beobachten, verbinden,
   hoffen, wuenschen, fuerchten, befuerchten, sorgen,
   bestrafen, belohnen, loben, kritisieren, danken, verklagen, gratulieren, zurechtweisen,
   anzeigen, auszeichnen, belangen, ehren, entlassen, raechen, revanchieren,
   zurVerantwortungZiehen,
   beenden, streichen, uebereilen, entwickeln, veranlassen, vergessen, erwarten, beschliessen,
   helfen, laufen, ankommen, tanzen, arbeiten, bleiben, liegen]

theorem form_eq_infinitive : ∀ v ∈ allVerbs, v.form = v.stem.infinitive := by decide

/-- The case frame of an entry gives a case to each core object of its basic diathesis. -/
theorem length_objects_eq_length_coreObjects :
    ∀ v ∈ allVerbs, ∀ d ∈ v.valency.basic?, v.objects.length = d.coreObjects.length := by
  decide

/-! ### The auxiliaries of the perfect -/

/-- The present indicative of the auxiliaries *sein* and *haben*, *bin* and *habe* in the first
person singular ([durrell-2011]). -/
def auxiliaryPresent : _root_.Verb.PerfectAuxiliary → Agreement.Paradigm String
  | .be => Agreement.Features.personNumberCells.zip
    ["bin", "bist", "ist", "sind", "seid", "sind"]
  | .have => Agreement.Features.personNumberCells.zip
    ["habe", "hast", "hat", "haben", "habt", "haben"]

/-- The stems of the auxiliaries of the perfect, *sein* with the present participle *seiend*, the
third person singular of the present read from the paradigm. -/
def auxiliaryStem (a : _root_.Verb.PerfectAuxiliary) : Stem :=
  let third := ((auxiliaryPresent a).realize (.personNumber .third .singular)).get
    (by cases a <;> decide)
  match a with
  | .be => { strong "sein" third "war" "gewesen" with presentParticiple := "seiend" }
  | .have => strong "haben" third "hatte" "gehabt"

/-- The perfect with *sein* or *haben*: the auxiliary in the present indicative determines the
past participle, and has the infinitive of the perfect infinitive, *gesehen haben* and
*angekommen sein* ([durrell-2011] §13.1.2). -/
def perfect (a : _root_.Verb.PerfectAuxiliary) : Auxiliary.Construction where
  finite := [(.finite .Pres (some .Ind), auxiliaryPresent a)]
  others := [⟨(auxiliaryStem a).infinitive, .of (verbForm := some .Inf)⟩]
  determines := .pastParticiple

/-! ### Roles from case

German codes the sole argument of a monovalent verb like A, in the nominative, and P in the
accusative. Read from case, a verb with a nominative subject and a dative object has an S and an
oblique, where the number of its core arguments gives an A and a P. -/

/-- German codes A and the sole argument of a monovalent verb in the nominative and P in the
accusative. -/
def coding : TransitiveCoding (Option Case) := ⟨some .nom, some .acc, some .nom, by decide⟩

/-- Where every object of an entry is accusative, the roles its basic diathesis has by case are
those it has by the number of its core arguments. -/
theorem roles_coded_eq_construction :
    ∀ v ∈ allVerbs, (∀ c ∈ v.objects, c = .acc) → ∀ d ∈ v.valency.diatheses.head?,
      coding.roles (v.toCaseFrame.coded d) = d.codingFrame := by
  decide

/-- The basic diathesis of a verb with a dative object is intransitive by case and transitive by
the number of its core arguments. -/
theorem not_transitive_roles_coded_of_dative :
    ∀ v ∈ [danken, gratulieren, helfen], ∀ d ∈ v.valency.diatheses.head?,
      ¬ (coding.roles (v.toCaseFrame.coded d)).Transitive ∧ d.codingFrame.Transitive := by
  decide

/-- The diatheses of the entries with no nominative term are the impersonal ones, with an
expletive subject. -/
theorem impersonal_roles_coded_iff :
    ∀ v ∈ allVerbs, ∀ d ∈ v.valency.diatheses,
      (coding.roles (v.toCaseFrame.coded d)).Impersonal ↔ d.external = some .expletive := by
  decide

/-- `kaufen` gives the present tense of *kaufen* 'buy'. -/
def kaufen : Person × Number → Option String := weakPresent "kaufen"

end Verbs

end German
