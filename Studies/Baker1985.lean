module

public import Linglib.Data.Examples.Baker1985
public import Linglib.Morphology.Morph.Attach
public import Linglib.Syntax.Voice.Classification
public import Linglib.Syntax.Voice.Derivation
public import Linglib.Data.Examples.Gloss
public import Linglib.Data.Examples.Readers
public import Linglib.Data.Languages

/-!
# Baker 1985: the Mirror Principle

[baker-1985]'s Mirror Principle (4): morphological derivations must directly reflect syntactic
derivations. Passive, causative, applicative and reciprocal formation each add an affix to the
verb and rearrange the grammatical functions of its arguments, so the order of the affixes
outward from the root is the order in which the syntactic components applied. Given the
independently known behaviour of each process, this explains why Chamorro's plural agreement
*fan-* registers the surface subject outside the passive marker, the semantic subject inside
the causative marker, and an intermediate subject between the two; why a reciprocal inside a
causative links the root's agent and patient while a causative inside a reciprocal links the
causer to the patient in Quechua but to the agent in Bemba, whose causative makes the old
subject the object; and why an applied argument becomes the passive subject only with the
applied affix inside the passive affix, so that the patient-subject reading is out in
Chi-Mwi:ni and in only in Kinyarwanda, whose passive reaches a second object independently:
the passives of *give* with either object as subject fix that setting.

Baker argues (§6) that the principle should not be stipulated but follow from an architecture
in which the morphological and the syntactic effect of a process are one thing. A
`Derivation` here is that one thing, a list of processes each with the affix it adds, from
which the word (`word`, its morphs in order) and the grammatical functions (`runs`, the runs of
voices moving the participants) are both read. The word is built from the inside
outward (6a), each affix attached on its side to the form built so far. The order of its morphs
determines the sequence of processes (7) when the affixes are all on one side of the root. A
prefix and a suffix give one word in either order of attachment, so for a word with an
agreement prefix and a passive suffix the order of derivation is claimed and not read off the
order of the morphs (fn. 18). The universal restriction on
agreement (27) holds by construction: agreement registers the subject of the stage at which it
applies. The applied argument becomes the passive subject in one order of the two affixes and not
the other because the two composite voices differ.

## Main definitions

* `passiveAt`, `causativeChamorro`, `causativeQuechua`, `applicativeOf`, `reciprocalOf`: the
  GF-rules as the voice of each frame, Baker's schemas with the remaining material carried
  along.
* `Stage`: the substrate's `Voice.Stage` over the paper's participants.
* `Process`, `Grammar`, `runs`, `outcomes`: the paper's processes, a language's settings, and
  the runs and stages a sequence of processes admits.
* `Derivation`, `word`: a derivation and the word it builds.
* `verb?`, `processes`, `derivation`, `initialOf`: an example's verb, its processes and its
  derivation, read off the gloss line.

## Implementation notes

* An example's processes are read off the glosses of its verb: those before the root, from the
  root outward, and then those after it (§2.1). The Chamorro passive *-in-* is an infix; the paper
  treats it as a prefix in a generalized sense (§3.1, §5) and glosses it before the root, so the
  gloss line gives the order of derivation. The two examples with the infix print the verb with a
  segmentation its gloss does not match, so their morphs are not read and only their processes
  are.
* The process-marking affixes of each row are on one side of its root. Seven rows also have a
  subject agreement prefix, which is not among the processes here, so their words are of the
  prefix-and-suffix kind whose structure fn. 18 claims.
* Baker's passive (12) keeps the demoted subject as an oblique where [creissels-2024]'s
  `Voice.passive` records it as implicit; the two agree on the fate of every core term
  (`passiveAt_fateOfRole`). His applicative (53) promotes an initial oblique where
  `Voice.applicative` introduces the applied participant.
* Reflexive-reciprocal formation (44) makes the object the new subject and binds the old
  subject's role to it. Here both participants occupy the subject slot after the rule, and the
  dependency is recorded between them.
* The applicative (53) leaves the function of the old object open. Here it stays an object, after
  the applied one, which is what lets a passive that reaches a second object promote it.
* The paper attributes the absence of a patient subject under the order passive, then
  applicative, to a condition on applicatives outside the Mirror Principle, relating the applied
  role to agency. That condition is not formalized, so the order is derivable here.

## References

* [baker-1985]
* [gibson-1980] — Chamorro
* [muysken-1981] — Quechua
* [givon-1976] — Bemba
* [comrie-1982], [kisseberth-abasheikh-1977], [kimenyi-1980] — Huichol, Chi-Mwi:ni,
  Kinyarwanda
* [creissels-2024]
-/

@[expose] public section

namespace Baker1985

open Morphology
open ArgumentFrame (Slot Position)

/-! ### Grammatical-function rules

Each rule is the voice of the frame it applies to, Baker's schema with the "…" material
carried along ([baker-1985] §2.2): the subject is the external argument, the objects are the
nominal complements and the obliques the adpositional ones. -/

/-- A nominal position demoted to an oblique. -/
def demote : Position → Position
  | .nominal => .adpositional
  | p => p

/-- Passive (12) promoting the `j`-th complement, if nominal: it becomes the subject and the old
subject an oblique after the remaining complements. -/
def passiveAt (j : ℕ) (fr : ArgumentFrame) : Option Voice :=
  if fr.complements[j]? = some .nominal then some <|
    .of fr ⟨some .nominal, fr.complements.eraseIdx j ++ [.adpositional]⟩ <|
      some (.complement (fr.complements.length - 1)) ::
        (List.range fr.complements.length).map fun i ↦
          some (if i = j then .external else .complement (if i < j then i else i - 1))
  else none

/-- The Chamorro-type causative (18), (50): a causer is the new subject, the old subject becomes
the object and the old objects become obliques. -/
def causativeChamorro (fr : ArgumentFrame) : Voice :=
  .of fr ⟨some .nominal, .nominal :: fr.complements.map demote⟩ <|
    some (.complement 0) :: (List.range fr.complements.length).map (fun i ↦
      some (.complement (i + 1))) ++ [some .external]

/-- The Quechua-type causative (42): of a transitive, the objects stay and the old subject
becomes an oblique; of an intransitive, the Chamorro type. -/
def causativeQuechua (fr : ArgumentFrame) : Voice :=
  if fr.HasNominal then
    .of fr ⟨some .nominal, fr.complements ++ [.adpositional]⟩ <|
      some (.complement fr.complements.length) ::
        (List.range fr.complements.length).map (some ∘ .complement) ++ [some .external]
  else causativeChamorro fr

/-- The applicative (53) makes the first oblique the object and the old object a second object
after it. -/
def applicativeOf (fr : ArgumentFrame) : Option Voice :=
  (fr.complements.findIdx? fun p ↦ decide p.IsAdpositional).map fun j ↦
    .of fr ⟨some .nominal, .nominal :: fr.complements.eraseIdx j⟩ <|
      some .external :: (List.range fr.complements.length).map fun i ↦
        some (.complement (if i = j then 0 else if i < j then i + 1 else i))

/-- Reflexive-reciprocal formation (44): the object is bound to the subject and becomes the
subject. -/
def reciprocalOf (fr : ArgumentFrame) : Option Voice :=
  (fr.complements.findIdx? fun p ↦ decide p.IsNominal).map fun j ↦
    .of fr ⟨some .nominal, fr.complements.eraseIdx j⟩ <|
      some .external :: (List.range fr.complements.length).map fun i ↦
        some (if i = j then .external else .complement (if i < j then i else i - 1))

/-- Both causative types treat an intransitive alike (§4.1), as [creissels-2024]'s causative. -/
theorem causativeChamorro_intransitive : causativeChamorro .intransitive = Voice.causative := by
  decide

theorem causativeQuechua_intransitive : causativeQuechua .intransitive = Voice.causative := by
  decide

/-- Of a transitive, reflexive-reciprocal formation cumulates the A and the P as
[creissels-2024]'s reflexive and reciprocal do, though it links both to the subject where they
leave the object implicit. -/
theorem reciprocalOf_np_fateOfRole (r : TermRole) :
    ∀ v ∈ reciprocalOf .np, v.fateOfRole r = Voice.reflexive.fateOfRole r ∧
      v.fateOfRole r = Voice.reciprocal.fateOfRole r := by
  cases r <;> decide

/-- Baker's passive and [creissels-2024]'s agree on the fate of every core term. -/
theorem passiveAt_fateOfRole (r : TermRole) :
    ∀ v ∈ passiveAt 0 .np, v.fateOfRole r = Voice.passive.fateOfRole r := by
  cases r <;> decide

/-- Baker's applicative is valency-increasing, as [creissels-2024]'s. -/
theorem applicativeOf_isValencyIncreasing :
    ∀ v ∈ applicativeOf .np_pp, v.IsValencyIncreasing := by
  decide

/-! ### Participants and stages -/

/-- The nominals a clause may host are the root's agent and patient, NP1 and NP2 of the paper's
schemas, the oblique an applicative promotes, NP3, the causer a causative introduces, and the
recipient of a verb of giving. -/
inductive Arg
  | agent
  | patient
  | applied
  | causer
  | recipient
  deriving DecidableEq, Repr

/-- A derivational stage over the paper's participants. -/
abbrev Stage := Voice.Stage Arg

/-! ### The universal restriction on agreement

Of the four combinations of an agreement morpheme's position relative to a GF-rule morpheme
with the level of grammatical functions it references, (27), only two occur: agreement inside
the GF-rule morpheme references semantic functions and agreement outside it surface functions.
With the morphological and the syntactic effect of a process one thing, the restriction holds
by construction ([baker-1985] §6): agreement attached before a GF-rule registers the subject
before the rule applied, and agreement attached after it the subject after. -/

/-- Agreement inside the GF-rule morpheme registers the semantic subject (27a). -/
theorem registered_agree_voice (s : Stage) (v : Voice) (a : Option Arg) :
    s.registered [.agree, .voice v a] = s.subjects := by
  simp [Voice.Stage.registered]

/-- Agreement outside the GF-rule morpheme registers the surface subject (27d). -/
theorem registered_voice_agree (s : Stage) (v : Voice) (a : Option Arg) :
    s.registered [.voice v a, .agree] = (s.apply v a).subjects := by
  simp [Voice.Stage.registered]

/-! ### Processes and grammars -/

/-- The paper's processes are the GF-rules (§2.2) and number agreement (§3.1). -/
inductive Process
  | passive
  | causative
  | applicative
  | reciprocal
  | agreement
  deriving DecidableEq, Repr

/-- Of the two causative types (§4.1), the Quechua type leaves a transitive root's object in
place and demotes its subject, and the Chamorro type makes the old subject the object. -/
inductive CausativeType
  | quechua
  | chamorro
  deriving DecidableEq, Repr

/-- A language's settings are its causative type and whether its passive can promote the second
of two objects (58). -/
structure Grammar where
  /-- The causative type. -/
  causative : CausativeType
  /-- Whether the passive can promote the second of two objects. -/
  passiveSecond : Bool := false
  deriving DecidableEq, Repr

/-- The causative voice of a frame under the grammar. -/
def Grammar.causativeOf : Grammar → ArgumentFrame → Voice
  | ⟨.chamorro, _⟩ => causativeChamorro
  | ⟨.quechua, _⟩ => causativeQuechua

/-- The passive voices of a frame under the grammar. -/
def Grammar.passivesOf (g : Grammar) (fr : ArgumentFrame) : List Voice :=
  (passiveAt 0 fr).toList ++ if g.passiveSecond then (passiveAt 1 fr).toList else []

/-- The steps a process may take at a stage: the GF-rules apply their voices, the causative
introducing the causer, and number agreement applies to a clause with no object (16). -/
def Process.steps (g : Grammar) : Process → Stage → List (Voice.Step Arg)
  | .passive, s => (g.passivesOf s.frame).map (.voice ·)
  | .causative, s => [.voice (g.causativeOf s.frame) (some .causer)]
  | .applicative, s => (applicativeOf s.frame).toList.map (.voice ·)
  | .reciprocal, s => (reciprocalOf s.frame).toList.map (.voice ·)
  | .agreement, s => if s.frame.HasNominal then [] else [.agree]

/-- The runs a sequence of processes admits from a stage. -/
def runs (g : Grammar) : List Process → Stage → List (List (Voice.Step Arg))
  | [], _ => [[]]
  | p :: ps, s => (p.steps g s).flatMap fun x ↦ (runs g ps (s.step x)).map (x :: ·)

/-- The stages a sequence of processes can reach from a stage. -/
def outcomes (g : Grammar) (ps : List Process) (s : Stage) : List Stage :=
  (runs g ps s).map s.run

/-- The initial stage of a root has the agent as subject, the patient as object if transitive,
and the oblique an applicative will promote. -/
def initial (transitive applied : Bool) : Stage where
  frame := ⟨some .nominal,
    (if transitive then [.nominal] else []) ++ if applied then [.adpositional] else []⟩
  slots := (.agent, .external) :: (if transitive then [(.patient, .complement 0)] else []) ++
    if applied then [(.applied, .complement (if transitive then 1 else 0))] else []

/-- An applied argument becomes subject only with the applicative affix inside the passive (§4.2).
-/
theorem applied_subject_needs_applicative_first (g : Grammar) (transitive applied : Bool) :
    ∀ st ∈ outcomes g [.passive, .applicative] (initial transitive applied),
      .applied ∉ st.subjects := by
  rcases g with ⟨c, ps⟩
  cases c <;> cases ps <;> cases transitive <;> cases applied <;> decide +kernel

/-- With the applied affix inside the passive affix, the applied argument is the subject. -/
theorem applied_subject_of_applicative_first (g : Grammar) :
    ∃ st ∈ outcomes g [.applicative, .passive] (initial true true),
      st.subjects = [.applied] := by
  rcases g with ⟨c, ps⟩
  cases c <;> cases ps <;> decide +kernel

-- the two orders differ as composite voices: a passive and then an applicative sends the
-- oblique's slot to a slot other than the subject's
theorem image_comp_passive_applicative_ne_external (g : Grammar) (transitive : Bool) :
    ∀ v ∈ g.passivesOf (initial transitive true).frame,
      ∀ w ∈ applicativeOf v.derived.toArgumentFrame,
        (v.comp w).image (.complement (if transitive then 1 else 0)) ≠ some .external := by
  rcases g with ⟨c, ps⟩
  cases c <;> cases ps <;> cases transitive <;> decide +kernel

-- an applicative and then a passive sends the oblique's slot to the subject's
theorem exists_image_comp_applicative_passive_eq_external (g : Grammar) :
    ∃ v ∈ applicativeOf (initial true true).frame,
      ∃ w ∈ g.passivesOf v.derived.toArgumentFrame,
        (v.comp w).image (.complement 1) = some .external := by
  rcases g with ⟨c, ps⟩
  cases c <;> cases ps <;> decide +kernel

-- §4.2: under the order applicative, then passive, the patient is the subject only where the
-- passive reaches a second object
theorem patient_subject_of_applicative_first_iff (g : Grammar) :
    (∃ st ∈ outcomes g [.applicative, .passive] (initial true true), st.subjects = [.patient]) ↔
      g.passiveSecond = true := by
  rcases g with ⟨c, ps⟩
  cases c <;> cases ps <;> decide +kernel

-- §4.2: the order passive, then applicative, with the patient as subject is consistent with the
-- Mirror Principle
theorem patient_subject_of_passive_first (g : Grammar) :
    ∃ st ∈ outcomes g [.passive, .applicative] (initial true true), st.subjects = [.patient] := by
  rcases g with ⟨c, ps⟩
  cases c <;> cases ps <;> decide +kernel

/-! ### Derivations and words -/

/-- A derivation lists the processes with the affix each adds, in order of application; it is the
single object whose two projections are the word and the grammatical functions
([baker-1985] §6). -/
abbrev Derivation := List (Process × Morph)

/-- The word a derivation builds on a root attaches each affix on its side, in order of
application (§2.1). -/
def word (root : Morph) (d : Derivation) : List Morph := Morph.attachAll root (d.map (·.2))

/-- (7): when each process has its own morph and the morphs are all on one side of the root, the
order of the morphs of the word determines the sequence of processes. -/
theorem word_injective (root : Morph) {μ : Process → Morph} (hμ : Function.Injective μ)
    {s : Morph.Side} (hside : ∀ p, (μ p).kind.side? = some s) :
    Function.Injective fun ps : List Process ↦ word root (ps.map fun p ↦ (p, μ p)) := by
  intro ps₁ ps₂ h
  have key (ps : List Process) : ∀ m ∈ ps.map μ, m.kind.side? = some s := by simp [hside]
  have := Morph.attachAll_injOn root s (key ps₁) (key ps₂)
    (by simpa only [word, List.map_map, Function.comp_def] using h)
  exact List.map_injective_iff.mpr hμ this

-- fn. 18: a prefix and a suffix give one word in either order of attachment.
theorem word_comm (root : Morph) (p q : Process) (a b : String) :
    word root [(p, .pref a), (q, .suff b)] = word root [(q, .suff b), (p, .pref a)] :=
  Morph.attach_attach_comm (w := [root]) (a := .pref a) (b := .suff b) rfl rfl

/-! ### The paper's examples -/

/-- The verb of an example, the word its span marks. -/
def verb? (x : Examples.Example) : Option GlossedWord :=
  (x.datum.spans.find? (Examples.label? · = some .verb)).bind fun p ↦ (p.words x.datum).head?

/-- The process a gloss label marks; the benefactive and the instrumental are applicatives. -/
def process? (g : List Char) : Option Process :=
  match String.ofList g with
  | "PASS" => some .passive
  | "CAUS" => some .causative
  | "APPL" | "BEN" | "INSTR" => some .applicative
  | "RECP" | "REFL" => some .reciprocal
  | "PL" => some .agreement
  | _ => none

/-- An example's processes in order of application: those the glosses of its verb mark before
the root, from the root outward, and then those after it. The root is the first lexical gloss. -/
def processes (x : Examples.Example) : List Process :=
  (verb? x).elim [] fun w ↦
    ((w.glosses.takeWhile fun g ↦ decide (Gloss.IsLabel g)).reverse.filterMap process?) ++
      ((w.glosses.dropWhile fun g ↦ decide (Gloss.IsLabel g)).drop 1).filterMap process?

/-- The form of a morpheme, decapitalized. -/
def form (m : GlossedMorpheme) : String := String.ofList (m.morpheme.map Gloss.toLower)

/-- The morphemes of a verb before its root, outermost first. -/
def prefixes (w : GlossedWord) : List GlossedMorpheme :=
  w.glossedMorphemes.takeWhile fun m ↦ decide (Gloss.IsLabel m.gloss)

/-- The morphemes of a verb after its root, innermost first. -/
def suffixes (w : GlossedWord) : List GlossedMorpheme :=
  (w.glossedMorphemes.dropWhile fun m ↦ decide (Gloss.IsLabel m.gloss)).drop 1

/-- The root morph of a verb. -/
def rootMorph (w : GlossedWord) : Morph :=
  .root (((w.glossedMorphemes.find? fun m ↦ !decide (Gloss.IsLabel m.gloss)).map form).getD "")

/-- The morphs of a verb are its prefixes, root and suffixes in surface order. -/
def morphs (w : GlossedWord) : List Morph :=
  (prefixes w).map (Morph.pref <| form ·) ++ rootMorph w :: (suffixes w).map (Morph.suff <| form ·)

/-- The derivation of a verb lists its process-marking affixes in order of application, the
prefixes from the root outward and then the suffixes, each bound on its side. -/
def derivation (w : GlossedWord) : Derivation :=
  ((prefixes w).reverse.filterMap fun m ↦ (process? m.gloss).map (·, Morph.pref (form m))) ++
    (suffixes w).filterMap fun m ↦ (process? m.gloss).map (·, Morph.suff (form m))

/-- The initial stage of a verb of giving has the agent as subject, the recipient as first
object and the theme, here the patient, as second (58a). -/
def initialGive : Stage where
  frame := .np_np
  slots := [(.agent, .external), (.recipient, .complement 0), (.patient, .complement 1)]

/-- An example's initial stage has the valence recorded for its root, with an oblique when an
applicative applies. -/
def initialOf (x : Examples.Example) : Stage :=
  match x.valence with
  | some .ditransitive => initialGive
  | v => initial (v = some .transitive) (.applicative ∈ processes x)

/-- In a row's language settings, Chamorro, Bemba, Huichol and Chi-Mwi:ni have the Chamorro
causative and Quechua its own, and Kinyarwanda's passive reaches a second object. -/
def grammar? (r : Datum) : Option Grammar :=
  r.byLanguage [(.chamorro, ⟨.chamorro, false⟩), (.bembaZambia, ⟨.chamorro, false⟩),
    (.huichol, ⟨.chamorro, false⟩), (.chimwiini, ⟨.chamorro, false⟩),
    (.quechuan, ⟨.quechua, false⟩), (.kinyarwanda, ⟨.chamorro, true⟩)]

/-- The word the derivation of a verb builds linearizes to its process-marking morphs around the
root in the order the example prints them, for each verb printed with the segmentation of its
gloss. -/
theorem rows_word :
    ∀ x : Examples.Example, ∀ w ∈ verb? x, w.IsValid →
      (word (rootMorph w) (derivation w)).Sublist (morphs w) := by
  decide +kernel

-- The process-marking morphs of every such verb are on one side of its root.
theorem rows_one_sided :
    ∀ x : Examples.Example, ∀ w ∈ verb? x, w.IsValid →
      ∃ s, ∀ m ∈ (derivation w).map Prod.snd, m.kind.side? = some s := by
  decide +kernel

-- The processes of such a verb are those of its derivation, and all but the two examples with
-- the Chamorro passive infix are such.
theorem rows_processes :
    (∀ x : Examples.Example, ∀ w ∈ verb? x, w.IsValid →
      (derivation w).map Prod.fst = processes x) ∧
    (Examples.Example.all.filter fun x ↦ (verb? x).any fun w ↦ decide w.IsValid).length = 14 := by
  decide +kernel

/-- The level of grammatical functions an agreement references is the surface subject, the
semantic subject, or an intermediate one. -/
inductive Level
  | surface
  | semantic
  | intermediate
  deriving DecidableEq, Repr

/-- The subject an example reports its agreement registering. -/
def level? (x : Examples.Example) : Option Level :=
  x.agreementController.map fun
    | .surface => .surface
    | .semantic => .semantic
    | .intermediate => .intermediate

/-- The level of a single registration is the surface subject, the semantic subject, or
neither. -/
def level (start : Stage) (x : List (Voice.Step Arg)) : Option Level :=
  match start.registered x with
  | [a] => some (if a ∈ (start.run x).subjects then .surface
      else if a ∈ start.subjects then .semantic else .intermediate)
  | _ => none

/-- Every Chamorro row's *fan-* registers the subject the paper says it does: the surface
subject outside the passive, the semantic subject inside the causative, and the subject
between passive and causative in their combination. -/
theorem rows_agreement :
    ∀ x : Examples.Example, ∀ g ∈ grammar? x.datum, ∀ w ∈ level? x,
      ∀ y ∈ runs g (processes x) (initialOf x), level (initialOf x) y = some w := by
  decide +kernel

/-- The dependency an example's translation records. -/
def links? (x : Examples.Example) : Option (Arg × Arg) :=
  x.links.map fun
    | .agentPatient => (.agent, .patient)
    | .causerPatient => (.causer, .patient)
    | .causerAgent => (.causer, .agent)

/-- Reciprocal formation links the root's agent and patient when it applies before the
causative, and the causer to the patient (Quechua) or the agent (Bemba) when after. -/
theorem rows_links :
    ∀ x : Examples.Example, ∀ g ∈ grammar? x.datum, ∀ l ∈ links? x,
      ∀ y ∈ runs g (processes x) (initialOf x), (initialOf x).links y = [l] := by
  decide +kernel

/-- The surface subject an example reports. -/
def surfaceSubject? (x : Examples.Example) : Option Arg :=
  x.surfaceSubject.map fun
    | .appliedObject => .applied
    | .patient | .theme => .patient
    | .recipient => .recipient

/-- A passive of an applicative is acceptable exactly when some run of the affix order makes
the reported argument the subject: the applied object everywhere, the patient only in
Kinyarwanda. -/
theorem rows_subject :
    ∀ x : Examples.Example, ∀ g ∈ grammar? x.datum, ∀ a ∈ surfaceSubject? x,
      (x.datum.judgment = .acceptable ↔
        ∃ st ∈ outcomes g (processes x) (initialOf x), st.subjects = [a]) := by
  decide +kernel

-- (58): the passives of *give* with either object as subject are derived exactly by the
-- grammars whose passive reaches a second object, the setting under which (57d) is derived
theorem passiveSecond_iff_give_passives (g : Grammar) :
    (∀ x ∈ [Examples.Example.kinyarwanda_58b, .kinyarwanda_58c], ∀ a ∈ surfaceSubject? x,
        ∃ st ∈ outcomes g (processes x) (initialOf x), st.subjects = [a]) ↔
      g.passiveSecond = true := by
  rcases g with ⟨c, ps⟩
  cases c <;> cases ps <;> decide +kernel

end Baker1985
