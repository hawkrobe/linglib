module

public import Linglib.Languages.English.Verbs.Basic

/-!
# English causative verbs

The English periphrastic causatives are *cause*, *make*, *let*, *have*, *get*, *force* and
*prevent*, and the lexical causatives here are *kill*, *break* and *tear*. Karttunen counts
*cause*, *make*, *have* and *force* among the verbs whose affirmation implies the complement, and
*prevent* among those whose affirmation implies its negation.

## References

* [karttunen-1971]
* [levin-1993]
* [majid-boster-bowerman-2008]
* [spalek-mcnally-2026]
-/

@[expose] public section

namespace English.Verbs

open ArgumentStructure Aspect Data.VerbClasses

/-! ### Causative (Periphrastic) -/

/-- *cause* takes an object and an infinitive, *cause the vase to fall*. -/
def cause : Verb where
  morphs := [.root "cause"]
  levin := some Levin1993.Index.cause
  valency := .ofFrame toInfinitive.withObject (controller := some 1)
  implicative := ⟨.some .positive, none⟩

/-- *make* takes an object and a bare infinitive, *make him leave*. Levin does not class it (the
*make* of 26.1 is the verb of creation and that of 29.3 the dub verb). -/
def make : Verb where
  morphs := [.root "make"]
  levin := some Levin1993.Index.make
  past := "made"
  valency := .ofFrame ArgumentFrame.smallClause.withObject (controller := some 1)
  implicative := ⟨.some .positive, none⟩
  levinExcluded := {LevinClass.build, .dub}

/-- *let* is the permissive causative, *let him leave*. -/
def let_ : Verb where
  morphs := [.root "let"]
  levin := none
  past := "let"
  valency := .ofFrame ArgumentFrame.smallClause.withObject (controller := some 1)

/-- *have* in its causative use takes an object and a bare infinitive, *have him leave*. -/
def have_caus : Verb where
  morphs := [.root "have"]
  levin := none
  thirdSg := "has"
  past := "had"
  valency := .ofFrame ArgumentFrame.smallClause.withObject (controller := some 1)
  implicative := ⟨.some .positive, none⟩
  senseTag := .causative

/-- *get* in its causative use takes an object and an infinitive, *get him to leave*. Levin does
not class it (the *get* of 13.5.1 is the verb of obtaining). -/
def get_caus : Verb where
  morphs := [.root "get"]
  levin := some Levin1993.Index.get
  past := "got"
  pastPart := "gotten"
  valency := .ofFrame toInfinitive.withObject (controller := some 1)
  senseTag := .causative
  levinExcluded := {LevinClass.get}

/-- *force* takes an object and an infinitive, *force him to leave*. -/
def force : Verb where
  morphs := [.root "force"]
  levin := none
  valency := .ofFrame toInfinitive.withObject (controller := some 1)
  implicative := ⟨.some .positive, none⟩

/-- *prevent* takes an object and a *from*-gerund, *prevent him from leaving*. -/
def prevent : Verb where
  morphs := [.root "prevent"]
  levin := none
  valency := .ofFrame ArgumentFrame.gerund.withObject (controller := some 1)
  implicative := ⟨.some .negative, none⟩

/-! ### Lexical Causatives -/

/-- "kill" — Levin 42.1 murder verbs. -/
def kill : Verb where
  morphs := [.root "kill"]
  levin := some Levin1993.Index.kill
  valency := .ofFrame ArgumentFrame.np

/-- "break" — Levin 45.1 break verbs, a change in "material integrity" with no specification
    of how the change comes about ([levin-1993]:241). -/
def break_ : Verb where
  morphs := [.root "break"]
  levin := some Levin1993.Index.«break»
  past := "broke"
  pastPart := "broken"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2])]

/-- *tear* is a break verb (Levin's 45.1). It implies separation in contrary directions, often
with some force, is compatible with careful action, and imposes few conditions on its patient, so
that even thick solids can be torn ([spalek-mcnally-2026]). In [majid-boster-bowerman-2008] ten
of twenty-eight languages have a verb used only for tearing cloth by hand, and English speakers
extend *tear* to pulling yarn apart. -/
def tear_ : Verb where
  morphs := [.root "tear"]
  levin := some Levin1993.Index.tear
  past := "tore"
  pastPart := "torn"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2])]

end English.Verbs
