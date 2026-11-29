module

public import Linglib.Semantics.Polarity.Environment
public import Linglib.Semantics.Composition.Parse
public import Linglib.Semantics.Composition.Polarity
public import Linglib.Semantics.Composition.Sorts
public import Linglib.Syntax.CCG.Application
public import Linglib.Data.Examples.Readers
public import Linglib.Data.Examples.Homer2021
public import Studies.Chierchia2004
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Group.Action.End

/-!
# Domains of polarity items

A polarity item is evaluated in its *domains*, the constituents that contain it and the polarity
head of their own clause. The *environment* of the item in a domain is the meaning of the domain
as a function of the meaning of the item, and the item is *acceptable* in the domain when the
environment has the monotonicity that the item requires: *quoi que ce soit* and *any* require a
downward-entailing environment, and *some* requires an environment that is not downward entailing.
An item is licensed only if it is acceptable in one of its domains.

A second downward-entailing expression in a domain undoes the first. *Quoi que ce soit* is
anti-licensed under *pas impossible*, two expressions that share every domain, and licensed again
when its own clause is negated; *some* is anti-licensed under a clausemate negation, licensed
under a further *impossible*, and anti-licensed again under *not impossible*. A scalar implicature
makes a domain non-monotone: under *not … and*, *any* is anti-licensed and *some* licensed, and
under *not … or* the reverse holds.

The sentences with one item and no connective are read from their text. The words of a row are
found by their written forms, each word has a category and an item of the semantic type of the
category, and the derivations over the words are listed by the rules of application. A clause
with its polarity head has one category and a predicate phrase below its polarity head another,
so the domains of the item in a derivation are the constituents of the first category that
contain it. Each word lists a projectivity signature and whether it keeps or swaps the least and
the greatest meaning, and the product of these along the path from the item to a domain decides
the domain: a signature of negative sign makes it downward entailing, and keeping the two bounds
makes it not so.

Occurrences of *some* and *any* are *entangled*: an item is marked as licensed in a domain only if
it is acceptable there and every other item of the domain counts as acceptable there, being
acceptable or marked as licensed in a smaller constituent. Below *impossible*, *anyone …
something* is licensed, *something* being marked as licensed in its own clause first, and
*someone … anything* is not. Below *not sure*, which is downward entailing without being
anti-additive, *someone … anything* is anti-licensed, where a *some* blocked only by
anti-additivity would be licensed. *Any* is acceptable in a constituent exactly where *some* is not.

## Implementation notes

* The licensing conditions are stated as the source states them, as necessary conditions: an
  acceptable item or reading meets them, and separately each starred one fails them. For the
  rows read from their text the two are one statement, acceptability exactly when licensed.
* An item enters through the monotonicity it requires of a domain, as the source states its
  acceptability. A constant environment is downward entailing, so *any* is acceptable in it and
  *some* is not; none of the domains of the paper's sentences is constant.
* The entries of the language files do not classify items, and the rows are not linked to them.
* A world records a fact independent of the polarity item and which of two things the subject did.
  The environment of a domain is a function of the meaning of the indefinite, a quantifier over
  things, evaluated at the things the subject did: the abstraction over the position of the item.
* A clause with its polarity head is of category `s` and a predicate phrase below its polarity
  head of category `v`, both of the type of propositions. A polarity head makes an `s` of a `v`:
  the positive finite forms are the identity and the negative ones complementation. *Impossible*,
  *sure* and *claim* make a `v` of an `s`, so a predicate without the polarity head of its clause
  is not a domain. The subject, the complementizer and the *when*-clause make an `s` of an `s`
  and are the identity, which gives the domains above the polarity phrase. The final adjunct of
  the French sentences modifies a `v` and is the identity; it attaches to either predicate
  phrase, so these sentences have two derivations, with the same domains.
* The written forms, the categories, the meanings of the words and their classes are given by
  hand, a form being a stretch of words. The item is a trace of the type of quantifiers.
* The classes decide every domain of the sentences read but the whole conditional of the sentence
  with *if* and a clausemate negation: a conditional neither keeps nor swaps the bounds, taking
  the greatest meaning to its consequent. That *some* is acceptable there is shown from its
  environment, which is not constant.
* The modals quantify over a fixed modal base, the worlds in which something was done. *Sure* and
  *claim* are both necessity, only their upward monotonicity mattering. Over the base of the
  sentences with two indefinites, *not sure* is not anti-additive: in every world of the base the
  first person or the second did something, in some the first did nothing, and in some the second
  did nothing.
* A conditional is the material conditional, and *if* takes its antecedent first, so the
  antecedent is a domain and the whole conditional the next. This is downward entailing in the
  antecedent,
  which is all the sign needs, where a natural-language conditional is only Strawson downward
  entailing.
* The environments of *not … and* and *not … or* are the strong values of [chierchia-2004],
  negation being its *doubt*. The source works the strengthened meaning through for *not every*;
  the connectives are treated here in the same way. Tense adds no scalar alternatives, so the
  strengthened TP has the meaning of the strengthened polarity phrase.
* In the sentences with two indefinites, a world records which of two people did which of two
  things, every two items are entangled, and the constituents are numbered from the bottom of the
  clausal spine. A constituent below the position of the subject denotes a proposition for each
  value of its trace.

## TODO

* The sentences with a connective and those with two indefinites are not read from their text:
  their paths and logical forms are chosen from the recorded connective, subject, object, clause
  and superordinate expression.
* The entanglement of *some* with itself and of *any* with itself, and *at most five people sold
  someone anything*, which needs a model of counting.
* The disruption by *not every*, which needs a model of individuals, and the rescuing of *some* by
  a quantifier in the specifier of TP or by inferences that are not downward entailing.
* Strong negative polarity items such as *a single*.

## References

* [homer-2021]
* [chierchia-2004]
* [szabolcsi-2004]
-/

@[expose] public section

namespace Homer2021

open Set NaturalLogic PolarityItem Chierchia2004 WithStrong

/-- A world: a fact independent of the polarity item, and which of two things the subject did. -/
abbrev World := Bool × Finset (Fin 2)

/-- *The subject did `Q`*, the quantifier `Q` evaluated at the things the subject did, as a
function of the meaning of the indefinite. -/
def did (Q : Quantifier (Fin 2)) : Set World := {w | Q w.2}

@[simp]
theorem did_bot : did ⊥ = ∅ :=
  rfl

@[simp]
theorem did_top : did ⊤ = univ :=
  rfl

/-! ### The items -/

/-- The monotonicity that a polarity item requires of a domain with respect to its position. -/
inductive Requirement where
  /-- Downward entailing, the requirement of *any* and *quoi que ce soit*, (30). -/
  | de
  /-- Not downward entailing, the requirement of *some*, (43). -/
  | nonDE
  /-- Not anti-additive, the requirement of *some* if only anti-additivity blocks it, as in
  [szabolcsi-2004]. -/
  | nonAA
  deriving DecidableEq

/-- (14): an item is acceptable in a constituent when the constituent has the monotonicity the
item requires with respect to its position, `f` being the meaning of the constituent as a
function of the meaning of the item. -/
def Requirement.Acceptable {σ P : Type*} [BooleanAlgebra σ] [BooleanAlgebra P] :
    Requirement → (σ → P) → Prop
  | .de, f => Antitone f
  | .nonDE, f => ¬Antitone f
  | .nonAA, f => ¬Negation.HasStrength f .antiAdditive

/-- The requirement of *quoi que ce soit*. -/
abbrev quoiQueCeSoit : Requirement := .de

/-- The requirement of *some*. -/
abbrev someItem : Requirement := .nonDE

/-- The requirement of *any*. -/
abbrev anyItem : Requirement := .de

/-- The requirement of *some* on which only anti-additivity blocks it. -/
abbrev someoneItem : Requirement := .nonAA

/-- The requirement of the item of a row. -/
def itemClass : Examples.Item → Requirement
  | .quoiQueCeSoit => quoiQueCeSoit
  | .any => anyItem
  | .some => someItem

/-- The judgment on which a row's item is evaluated: the narrowest scope of *some*, the sentence
otherwise. -/
def judgment? (e : Datum) : Option Judgment :=
  match Examples.item e with
  | some .some => Examples.reading e .narrowestScope
  | _ => some e.judgment

/-! ### Flip-flop, from the text of the rows -/

namespace Text

open ManySorted ManySorted.Language Interpreter NaturalLogic

/-- The atomic categories: a clause with its polarity head, a predicate phrase below its polarity
head, the indefinite, and a consequent clause. -/
inductive Atom
  | s | v | q | c
  deriving DecidableEq, Repr

/-- The type of propositions. -/
abbrev st : Ty Base := .fn .s .t

/-- The semantic type of an atomic category. -/
def atomTy : Atom → Ty Base
  | .q => .ett
  | _ => st

/-- The domains: two things, and the worlds. -/
abbrev Dm : Base → Type := Base.Dom (Fin 2) World

/-- The classes of a word: a projectivity signature, and whether it keeps or swaps the bounds. -/
abbrev Cls : Type := ProjectivitySignature × SignType

/-- The lexical items. -/
inductive Entry : Ty Base → Type
  | did : Entry (.ett ⇒ st)
  | id : Entry (st ⇒ st)
  | not : Entry (st ⇒ st)
  | impossible : Entry (st ⇒ st)
  | necessity : Entry (st ⇒ st)
  | cond : Entry (st ⇒ st ⇒ st)
  | consequent : Entry st

/-- The values of the items. -/
def Entry.val : {a : Ty Base} → Entry a → a.Dom Dm
  | _, .did => fun (Q : (Fin 2 → Prop) → Prop) (w : World) ↦ Q fun y ↦ y ∈ w.2
  | _, .id => fun (p : World → Prop) ↦ p
  | _, .not => fun (p : World → Prop) w ↦ ¬p w
  | _, .impossible => fun (p : World → Prop) _ ↦ ∀ w : World, w.2.Nonempty → ¬p w
  | _, .necessity => fun (p : World → Prop) _ ↦ ∀ w : World, w.2.Nonempty → p w
  | _, .cond => fun (p q : World → Prop) w ↦ p w → q w
  | _, .consequent => fun (w : World) ↦ w.1 = true

/-- The classes of the items in their successive arguments. -/
def Entry.classes : {a : Ty Base} → Entry a → List Cls
  | _, .did => [(.addMult, 1)]
  | _, .id => [(.addMult, 1)]
  | _, .not => [(.antiAddMult, -1)]
  | _, .impossible => [(.antiAdd, -1)]
  | _, .necessity => [(.mono, 1)]
  | _, .cond => [(.anti, 0)]
  | _, .consequent => []

theorem Entry.signed : ∀ {a : Ty Base} (x : Entry a), Signed Dm x.classes a x.val
  | _, .did => ⟨fun _ _ ↦ ⟨ProjectivitySignature.holdsFor_addMult_iff.2
      ⟨⟨fun _ _ ↦ rfl, rfl⟩, fun _ _ ↦ rfl, rfl⟩, rfl, rfl⟩, fun _ ↦ trivial⟩
  | _, .id => ⟨fun _ _ ↦ ⟨ProjectivitySignature.holdsFor_addMult_iff.2
      ⟨⟨fun _ _ ↦ rfl, rfl⟩, fun _ _ ↦ rfl, rfl⟩, rfl, rfl⟩, fun _ ↦ trivial⟩
  | _, .not => ⟨fun _ _ ↦ ⟨ProjectivitySignature.holdsFor_antiAddMult_iff.2
      ⟨⟨fun _ _ ↦ funext fun _ ↦ propext not_or, funext fun _ ↦ propext not_true⟩,
        fun _ _ ↦ funext fun _ ↦ propext Classical.not_and_iff_not_or_not,
        funext fun _ ↦ propext not_false_iff⟩,
      funext fun _ ↦ propext not_false_iff, funext fun _ ↦ propext not_true⟩, fun _ ↦ trivial⟩
  | _, .impossible => ⟨fun _ _ ↦ ⟨ProjectivitySignature.holdsFor_antiAdd_iff.2
      ⟨fun p q ↦ funext fun _ ↦ propext ⟨fun h ↦ ⟨fun w hw hp ↦ h w hw (.inl hp),
          fun w hw hq ↦ h w hw (.inr hq)⟩, fun h w hw hpq ↦ hpq.elim (h.1 w hw) (h.2 w hw)⟩,
        funext fun _ ↦ propext ⟨fun h ↦ h (false, {0}) ⟨0, by simp⟩ trivial, False.elim⟩⟩,
      funext fun _ ↦ propext ⟨fun _ ↦ trivial, fun _ _ _ h ↦ h⟩,
      funext fun _ ↦ propext ⟨fun h ↦ h (false, {0}) ⟨0, by simp⟩ trivial, False.elim⟩⟩,
    fun _ ↦ trivial⟩
  | _, .necessity => ⟨fun _ _ ↦ ⟨ProjectivitySignature.holdsFor_mono_iff.2
      fun _ _ h _ hp w hw ↦ h w (hp w hw),
      funext fun _ ↦ propext ⟨fun h ↦ h (false, {0}) ⟨0, by simp⟩, False.elim⟩,
      funext fun _ ↦ propext ⟨fun _ ↦ trivial, fun _ _ _ ↦ trivial⟩⟩, fun _ ↦ trivial⟩
  | _, .cond => ⟨fun _ _ ↦ ⟨ProjectivitySignature.holdsFor_anti_iff.2
      fun _ _ h _ w hq hp ↦ hq (h w hp), trivial⟩, fun _ ↦ trivial⟩
  | _, .consequent => trivial

/-- The trace that stands for the indefinite is of the type of quantifiers. -/
abbrev Γ : ℕ → Ty Base := fun _ ↦ .ett

/-- The grammar of application over the categories. -/
abbrev G : ManySorted.Language (CCG.Cat Atom) := CCG.applicationGrammar Atom

/-- A leaf at a category: an item or a trace of the type of the category. -/
abbrev CLeaf (c : CCG.Cat Atom) : Type := Leaf Entry Γ (c.toTy atomTy)

/-- The value of a leaf, a trace beside the indefinite being empty. -/
def leafVal {a : Ty Base} (l : Leaf Entry Γ a) : a.Dom Dm :=
  Leaf.val (D := Dm) (fun x _ ↦ x.val) l fun _ _ ↦ False

/-- A context of the indefinite in a clause. -/
abbrev Dom : Type := Context G CLeaf (.atom .q) (.atom .s)

/-- The contexts of the indefinite in a derivation of a clause. -/
def itemContexts (d : G.Term CLeaf (.of (.atom .s))) : List Dom :=
  d.leafContexts.filterMap fun
    | ⟨.atom .q, .trace n, C⟩ => if n = 1 then some C else none
    | _ => none

/-- The domains of the indefinite in a derivation: its contexts in the constituents that are
clauses with their polarity head, innermost first. -/
def domains (d : G.Term CLeaf (.of (.atom .s))) : List Dom :=
  (itemContexts d).flatMap fun C ↦ C.prefixes.filterMap fun
    | ⟨.atom .s, P⟩ => some P
    | _ => none

/-- The environment of the indefinite in a domain: the meaning of the domain as a function of
the meaning of the indefinite. -/
def env (P : Dom) : ((Fin 2 → Prop) → Prop) → World → Prop :=
  Context.realize (CCG.applicationStructure atomTy Dm) (fun {_} l ↦ leafVal l) P

/-- The classes of a domain: those of the context of the indefinite in it. -/
def cls (P : Dom) : Cls :=
  contextClass (fun {_} x ↦ Entry.classes x) (CCG.toApplicationContext atomTy P)

theorem holdsAt_cls (P : Dom) :
    HoldsAt Dm (τ := .ett) (a := st) trivial trivial (cls P) (env P) := by
  have h := contextClass_sound (D := Dm) (sigs := fun {_} x ↦ Entry.classes x)
    (ρ := fun {_} l ↦ leafVal l) (fun x ↦ Entry.signed x) (s := .ett) trivial
    (CCG.toApplicationContext atomTy P) trivial
  have he : Context.realize (inferInstance : (application (B := Base)).Structure (Ty.Dom Dm))
      (fun {_} l ↦ leafVal l) (CCG.toApplicationContext atomTy P) = env P :=
    funext fun x ↦ CCG.realize_toApplicationContext atomTy (fun {_} l ↦ leafVal l) P x
  exact he ▸ h

-- a domain whose signature is of negative sign is downward entailing
theorem antitone_env {P : Dom} (h : (cls P).1.sign = -1) : Antitone (env P) :=
  (holdsAt_cls P).1.antitone_of_sign_eq_neg_one h

-- a domain that keeps the bounds is not downward entailing
theorem not_antitone_env {P : Dom} (h : (cls P).2 = 1) : ¬Antitone (env P) := by
  have hb := (holdsAt_cls P).2
  rw [h] at hb
  exact MapsBounds.not_antitone hb fun he ↦
    (show (False : Prop) = True from congrFun he ((false, ∅) : World)).mpr trivial

/-- What the classes of a domain decide of an item's requirement: a signature of negative sign
makes the domain downward entailing, and keeping the bounds makes it not so. -/
def verdict : Requirement → Cls → Option Bool
  | .de, c => if c.1.sign = -1 then some true else if c.2 = 1 then some false else none
  | .nonDE, c => if c.2 = 1 then some true else if c.1.sign = -1 then some false else none
  | .nonAA, _ => none

theorem acceptable_of_verdict {r : Requirement} {P : Dom} (h : verdict r (cls P) = some true) :
    r.Acceptable (env P) := by
  cases r with
  | de =>
    by_cases h1 : (cls P).1.sign = -1
    · exact antitone_env h1
    · by_cases h2 : (cls P).2 = 1 <;> simp [verdict, h1, h2] at h
  | nonDE =>
    by_cases h2 : (cls P).2 = 1
    · exact not_antitone_env h2
    · by_cases h1 : (cls P).1.sign = -1 <;> simp [verdict, h1, h2] at h
  | nonAA => simp [verdict] at h

theorem not_acceptable_of_verdict {r : Requirement} {P : Dom}
    (h : verdict r (cls P) = some false) : ¬r.Acceptable (env P) := by
  cases r with
  | de =>
    by_cases h1 : (cls P).1.sign = -1
    · simp [verdict, h1] at h
    · by_cases h2 : (cls P).2 = 1
      · exact not_antitone_env h2
      · simp [verdict, h1, h2] at h
  | nonDE =>
    by_cases h2 : (cls P).2 = 1
    · simp [verdict, h2] at h
    · by_cases h1 : (cls P).1.sign = -1
      · exact fun hn ↦ hn (antitone_env h1)
      · simp [verdict, h1, h2] at h
  | nonAA => simp [verdict] at h

/-- The words of the sentences, by their part in the clausal spine. -/
inductive Wd
  | subj | comp | whenClause | pos | neg | notThat | pred | predFin | impossible | necessity
  | adjunct | cond | consequent | item
  deriving DecidableEq, Repr

/-- The category of a functor that looks right. -/
abbrev rightCat (x y : Atom) : CCG.Cat Atom := .slash .right (.atom x) .dot (.atom y)

/-- The categories and items of the words. A clause with its polarity head is of category `s`,
and a predicate phrase below its polarity head of category `v`. -/
def lexicon : Wd → List (Sigma CLeaf)
  | .subj | .comp | .whenClause => [⟨rightCat .s .s, .word .id⟩]
  | .pos => [⟨rightCat .s .v, .word .id⟩]
  | .neg => [⟨rightCat .s .v, .word .not⟩]
  | .notThat => [⟨rightCat .s .s, .word .not⟩]
  | .pred => [⟨rightCat .v .q, .word .did⟩]
  | .predFin => [⟨rightCat .s .q, .word .did⟩]
  | .impossible => [⟨rightCat .v .s, .word .impossible⟩]
  | .necessity => [⟨rightCat .v .s, .word .necessity⟩]
  | .adjunct => [⟨.slash .left (.atom .v) .dot (.atom .v), .word .id⟩]
  | .cond => [⟨.slash .right (rightCat .s .c) .dot (.atom .s), .word .cond⟩]
  | .consequent => [⟨.atom .c, .word .consequent⟩]
  | .item => [⟨.atom .q, .trace 1⟩]

/-- The written forms of the words, a longer form before a form it begins with. -/
def forms : List (List String × Wd) :=
  [(["quoi", "que", "ce", "soit"], .item), (["something"], .item),
    (["when", "fred", "speaks", "french"], .whenClause),
    (["jean"], .subj), (["jean-paul"], .subj), (["john"], .subj),
    (["que"], .comp), (["that"], .comp),
    (["il", "n'est", "pas"], .neg), (["il", "est"], .pos), (["est"], .pos),
    (["n'ait", "pas"], .neg), (["ait"], .pos),
    (["it", "is", "not"], .neg), (["it", "is"], .pos),
    (["i", "don't"], .neg), (["i'm", "not"], .neg), (["doesn't"], .neg),
    (["not", "that"], .notThat),
    (["fait"], .pred), (["understand"], .pred), (["understands"], .predFin),
    (["impossible"], .impossible), (["claim"], .necessity), (["sure"], .necessity),
    (["pour", "aider", "la", "mafia"], .adjunct), (["pour", "aider"], .adjunct),
    (["s'il"], .cond), (["if"], .cond),
    (["je", "lui", "présenterai", "mes", "excuses"], .consequent),
    (["he", "has", "no", "notion", "of", "french", "at", "all"], .consequent)]

/-- The words of a text: at each point the first form that is a prefix of what is left. -/
def segment : ℕ → List String → Option (List Wd)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, ws =>
    match forms.find? fun p ↦ p.1.isPrefixOf ws with
    | some p => (segment fuel (ws.drop p.1.length)).map (p.2 :: ·)
    | none => none

/-- The words of a row, by their written forms. -/
def wordsOf (e : Datum) : Option (List Wd) :=
  let ws := (Datum.wordsOf e.primaryText).map String.ofList
  segment ws.length ws

/-- The derivations of a clause over a string of words. -/
def derivations (ws : List Wd) : List (G.Term CLeaf (.of (.atom .s))) :=
  (parses (L := G) lexicon ws).filterMap fun
    | ⟨.atom .s, d⟩ => some d
    | _ => none

/-- What the classes of the domains of a row decide of its item, over the derivations of its
text. -/
def verdicts (e : Datum) : List (Option Bool) :=
  match Examples.item e, wordsOf e with
  | some i, some ws =>
    (derivations ws).flatMap fun d ↦ (domains d).map fun P ↦ verdict (itemClass i) (cls P)
  | _, _ => []

/-- The item of a row is licensed when it is acceptable in some domain of some derivation of the
text of the row. -/
def Licensed (e : Datum) : Prop :=
  ∃ i ∈ Examples.item e, ∃ ws ∈ wordsOf e, ∃ d ∈ derivations ws, ∃ P ∈ domains d,
    (itemClass i).Acceptable (env P)

theorem licensed_of_mem_verdicts {e : Datum} (h : some true ∈ verdicts e) : Licensed e := by
  unfold verdicts at h
  cases hi : Examples.item e with
  | none => simp [hi] at h
  | some i =>
    cases hw : wordsOf e with
    | none => simp [hi, hw] at h
    | some ws =>
      simp only [hi, hw, List.mem_flatMap, List.mem_map] at h
      obtain ⟨d, hd, P, hP, hv⟩ := h
      exact ⟨i, hi, ws, hw, d, hd, P, hP, acceptable_of_verdict hv⟩

theorem not_licensed_of_verdicts {e : Datum} (h : ∀ v ∈ verdicts e, v = some false) :
    ¬Licensed e := by
  rintro ⟨i, hi, ws, hw, d, hd, P, hP, ha⟩
  refine not_acceptable_of_verdict (h _ ?_) ha
  have hi' : Examples.item e = some i := hi
  have hw' : wordsOf e = some ws := hw
  simp only [verdicts, hi', hw', List.mem_flatMap, List.mem_map]
  exact ⟨d, hd, P, hP, rfl⟩

/-- The lexicon reads a row when it has a form for each stretch of the text. -/
def readable (e : Datum) : Bool := (wordsOf e).isSome

theorem readable_rows : (Examples.all.filter readable).map (·.id) =
    ["homer2021_ex18", "homer2021_ex19", "homer2021_ex24", "homer2021_ex32", "homer2021_ex41a",
      "homer2021_ex42a", "homer2021_ex42b", "homer2021_ex46a", "homer2021_ex46b",
      "homer2021_ex48a", "homer2021_ex48b", "homer2021_ex48c"] := by
  decide +kernel

/-- The words of *if Jean-Paul doesn't understand something, he has no notion of French at
all*. -/
def conditionalWords : List Wd := [.cond, .subj, .neg, .pred, .item, .consequent]

/-- Forward application of a derivation to a derivation. -/
def fwd {x y : CCG.Cat Atom} (f : G.Term CLeaf (.of (.slash .right x .dot y)))
    (a : G.Term CLeaf (.of y)) : G.Term CLeaf (.of x) :=
  .func (σ := .prod (.of (.slash .right x .dot y)) (.of y))
    (CCG.Rule.forward (x := x) (y := y) (m := .dot) [] rfl :
      CCG.Rule CCG.RuleSystem.application (.slash .right x .dot y) y x) (.prod f a)

/-- The frame of a functor on the left applied forward to the hole. -/
def fwdFn {x y : CCG.Cat Atom} (f : G.Term CLeaf (.of (.slash .right x .dot y))) :
    Frame G CLeaf y x where
  σ := .prod (.of (.slash .right x .dot y)) (.of y)
  func := (CCG.Rule.forward (x := x) (y := y) (m := .dot) [] rfl :
    CCG.Rule CCG.RuleSystem.application (.slash .right x .dot y) y x)
  place := .right .here
  others := (f, ⟨⟩)

/-- The frame of the hole applied forward to an argument on its right. -/
def fwdArg {x y : CCG.Cat Atom} (a : G.Term CLeaf (.of y)) :
    Frame G CLeaf (.slash .right x .dot y) x where
  σ := .prod (.of (.slash .right x .dot y)) (.of y)
  func := (CCG.Rule.forward (x := x) (y := y) (m := .dot) [] rfl :
    CCG.Rule CCG.RuleSystem.application (.slash .right x .dot y) y x)
  place := .left .here
  others := (⟨⟩, a)

/-- A leaf of a category. -/
abbrev lf (c : CCG.Cat Atom) (l : CLeaf c) : G.Term CLeaf (.of c) := .var l

/-- The category of *if*. -/
abbrev condCat : CCG.Cat Atom := .slash .right (rightCat .s .c) .dot (.atom .s)

/-- `[[if [Jean-Paul [doesn't [understand t₁]]]] consequent]`. -/
def conditional : G.Term CLeaf (.of (.atom .s)) :=
  fwd (fwd (lf condCat (.word .cond))
    (fwd (lf (rightCat .s .s) (.word .id))
      (fwd (lf (rightCat .s .v) (.word .not))
        (fwd (lf (rightCat .v .q) (.word .did)) (lf (.atom .q) (.trace 1))))))
    (lf (.atom .c) (.word .consequent))

theorem derivations_conditionalWords : derivations conditionalWords = [conditional] := rfl

/-- The polarity phrase of the conditional clause, as a domain. -/
def conditionalPolarity : Dom :=
  ((Quiver.Path.nil : Context G CLeaf (.atom .q) (.atom .q)).cons
    (fwdFn (lf (rightCat .v .q) (.word .did)))).cons (fwdFn (lf (rightCat .s .v) (.word .not)))

/-- The conditional clause with its subject, as a domain. -/
def conditionalClause : Dom :=
  Quiver.Path.cons conditionalPolarity (fwdFn (lf (rightCat .s .s) (.word .id)))

/-- The whole conditional, as a domain. -/
def conditionalSentence : Dom :=
  Quiver.Path.cons (Quiver.Path.cons conditionalClause (fwdFn (lf condCat (.word .cond))))
    (fwdArg (lf (.atom .c) (.word .consequent)))

theorem domains_conditional :
    domains conditional = [conditionalPolarity, conditionalClause, conditionalSentence] := rfl

-- the classes do not decide the conditional, which neither keeps nor swaps the bounds: its
-- environment is not constant, being true where the consequent fails and the indefinite is `⊤`,
-- and false there where the indefinite is `⊥`
theorem licensed_ex46b : Licensed Examples.ex46b := by
  have hw : wordsOf Examples.ex46b = some conditionalWords := by decide +kernel
  refine ⟨.some, rfl, conditionalWords, hw, conditional,
    by rw [derivations_conditionalWords]; exact List.mem_singleton_self _, conditionalSentence,
    by rw [domains_conditional]; simp, fun ha ↦ ?_⟩
  have h := ha (bot_le : (⊥ : (Fin 2 → Prop) → Prop) ≤ ⊤) ((false, ∅) : World)
  exact Bool.false_ne_true (h (fun hn ↦ (hn trivial).elim) not_false)

private theorem of_decided_true {e : Datum} {j : Judgment} (hv : some true ∈ verdicts e)
    (hj : j.band = .accepted) : j.band = .accepted ↔ Licensed e :=
  iff_of_true hj (licensed_of_mem_verdicts hv)

private theorem of_decided_false {e : Datum} {j : Judgment}
    (hv : ∀ v ∈ verdicts e, v = some false) (hj : j.band ≠ .accepted) :
    j.band = .accepted ↔ Licensed e :=
  iff_of_false hj (not_licensed_of_verdicts hv)

/-- A row that the lexicon reads is judged acceptable exactly when its item is acceptable in
some domain of some derivation of its text: *quoi que ce soit* in (18), (19), (24) and (32), and
*some* on its narrowest scope in (41a), (42), (46) and (48). -/
theorem licensed_iff_accepted : ∀ e ∈ Examples.all, readable e = true → ∀ j ∈ judgment? e,
    (j.band = .accepted ↔ Licensed e) := by
  simp only [Examples.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro - j ⟨⟩; exact of_decided_false (by decide +kernel) (by decide)
  · rintro - j ⟨⟩; exact of_decided_true (by decide +kernel) (by decide)
  · rintro - j ⟨⟩; exact of_decided_true (by decide +kernel) (by decide)
  · rintro - j ⟨⟩; exact of_decided_true (by decide +kernel) (by decide)
  · rintro - j ⟨⟩; exact of_decided_false (by decide +kernel) (by decide)
  · rintro - j ⟨⟩; exact of_decided_true (by decide +kernel) (by decide)
  · rintro - j ⟨⟩; exact of_decided_true (by decide +kernel) (by decide)
  · rintro - j ⟨⟩; exact of_decided_true (by decide +kernel) (by decide)
  · rintro - j ⟨⟩; exact iff_of_true (by decide) licensed_ex46b
  · rintro - j ⟨⟩; exact of_decided_true (by decide +kernel) (by decide)
  · rintro - j ⟨⟩; exact of_decided_false (by decide +kernel) (by decide)
  · rintro - j ⟨⟩; exact of_decided_true (by decide +kernel) (by decide)
  all_goals exact fun hr ↦ absurd hr (by decide +kernel)

end Text

/-- *Quoi que ce soit* is anti-licensed under *pas impossible*, two clausemate downward-entailing
expressions, and licensed again when its own clause is negated; *some* is anti-licensed under
clausemate negation, rescued by a superordinate *impossible*, and anti-licensed again under a
superordinate *not impossible*. -/
theorem flipFlop :
    (¬Text.Licensed Examples.ex18 ∧ Text.Licensed Examples.ex32) ∧
      ¬Text.Licensed Examples.ex41a ∧ Text.Licensed Examples.ex48a ∧
        ¬Text.Licensed Examples.ex48b :=
  ⟨⟨Text.not_licensed_of_verdicts (by decide +kernel),
      Text.licensed_of_mem_verdicts (by decide +kernel)⟩,
    Text.not_licensed_of_verdicts (by decide +kernel),
    Text.licensed_of_mem_verdicts (by decide +kernel),
    Text.not_licensed_of_verdicts (by decide +kernel)⟩

-- under *not that*, *impossible* and a clausemate negation, *some* is licensed although the
-- sentence, its largest domain, is downward entailing with respect to it, since a smaller domain
-- is not
theorem localist_ppi :
    (∀ ws ∈ Text.wordsOf Examples.ex48c, ∀ d ∈ Text.derivations ws,
        ∀ P ∈ (Text.domains d).getLast?, Antitone (Text.env P)) ∧
      Text.Licensed Examples.ex48c :=
  ⟨fun ws hws d hd P hP ↦ Text.antitone_env
      ((by decide +kernel : ∀ ws ∈ Text.wordsOf Examples.ex48c, ∀ d ∈ Text.derivations ws,
        ∀ P ∈ (Text.domains d).getLast?, (Text.cls P).1.sign = -1) ws hws d hd P hP),
    Text.licensed_of_mem_verdicts (by decide +kernel)⟩

/-! ### Disruption by scalar implicatures -/

/-- *John drank wine*. -/
def wine : Set World := {w | w.1}

theorem wine_nonempty : wine.Nonempty := ⟨(true, ∅), rfl⟩

theorem wine_ne_univ : wine ≠ univ :=
  (ne_univ_iff_exists_notMem _).2 ⟨(false, ∅), by simp [wine]⟩

theorem wine_inter_did_ssubset (Q : Quantifier (Fin 2)) : wine ∩ did Q ⊂ wine ∪ did Q := by
  refine (ssubset_iff_of_subset (inter_subset_left.trans subset_union_left)).2 ?_
  by_cases hQ : Q ∅
  · exact ⟨(false, ∅), Or.inr (by simpa [did] using hQ), fun h ↦ by simpa [wine] using h.1⟩
  · exact ⟨(true, ∅), Or.inl rfl, fun h ↦ hQ (by simpa [did] using h.2)⟩

/-- *John didn't drink wine `conn` `Q`*: Chierchia's strong value of the polarity phrase, *doubt*
being complementation, as a function of the meaning `Q` of the indefinite. -/
noncomputable def notConn (conn : Set World → WithStrong (Set World → Set World))
    (Q : Quantifier (Fin 2)) : WithStrong (Set World) :=
  doubt.strongApply ((conn wine).strongApply (.lexical (did Q) {did Q}))

theorem notConn_conj_strong (Q : Quantifier (Fin 2)) :
    (notConn conj Q).strong = (wine ∩ did Q)ᶜ ∩ (wine ∪ did Q) :=
  doubt_conj_strong wine_nonempty (wine_inter_did_ssubset Q)

theorem notConn_disj_strong (Q : Quantifier (Fin 2)) :
    (notConn disj Q).strong = (wine ∪ did Q)ᶜ :=
  doubt_disj_strong wine_nonempty wine_ne_univ

theorem antitone_notConn_conj_ordinary : Antitone fun Q ↦ (notConn conj Q).ordinary := by
  intro _ _ h
  simp only [notConn, strongApply_ordinary, doubt, conj, lexical]
  exact compl_subset_compl.2 (inter_subset_inter_right _ (fun _ hw ↦ h _ hw))

theorem not_antitone_notConn_conj : ¬Antitone fun Q ↦ (notConn conj Q).strong := fun h ↦ by
  have := h (bot_le : ⊥ ≤ (⊤ : Quantifier (Fin 2)))
    (show ((false, ∅) : World) ∈ (notConn conj ⊤).strong by simp [notConn_conj_strong, wine])
  simp [notConn_conj_strong, wine] at this

theorem not_monotone_notConn_conj : ¬Monotone fun Q ↦ (notConn conj Q).strong := fun h ↦ by
  have := h (bot_le : ⊥ ≤ (⊤ : Quantifier (Fin 2)))
    (show ((true, ∅) : World) ∈ (notConn conj ⊥).strong by simp [notConn_conj_strong, wine])
  simp [notConn_conj_strong, wine] at this

theorem notConn_disj_strong_eq_ordinary (Q : Quantifier (Fin 2)) :
    (notConn disj Q).strong = (notConn disj Q).ordinary := by
  rw [notConn_disj_strong]
  simp [notConn, strongApply_ordinary, doubt, disj, lexical]

theorem antitone_notConn_disj : Antitone fun Q ↦ (notConn disj Q).strong := fun _ _ h ↦ by
  simp only [notConn_disj_strong]
  exact compl_subset_compl.2 (union_subset_union_right _ (fun _ hw ↦ h _ hw))

/-- A layer of meaning between two domains. -/
abbrev Layer := Environment (Set World) (Set World)

-- (50e), (56d)
/-- *John didn't drink wine and something*: the strengthened polarity phrase and TP. -/
noncomputable def notAnd : Path (Quantifier (Fin 2)) (Set World) :=
  ⟨⟨fun Q ↦ (notConn conj Q).strong, .all, ProjectivitySignature.holdsFor_all _⟩, [1]⟩

-- (51b), (56e)
/-- *John didn't drink wine or something*: the strengthened polarity phrase and TP. -/
noncomputable def notOr : Path (Quantifier (Fin 2)) (Set World) :=
  ⟨⟨fun Q ↦ (notConn disj Q).strong, .anti,
    ProjectivitySignature.holdsFor_anti_iff.2 antitone_notConn_disj⟩,
    [1]⟩

theorem not_antitone_notAnd {t : List Layer} (ht : t ∈ notAnd.layers.tails) :
    ¬Antitone (notAnd.environment t) := fun ha ↦ by
  simp [notAnd] at ht
  rcases ht with rfl | rfl <;> exact not_antitone_notConn_conj (by simpa [notAnd,
    Function.End.one_def] using ha)

theorem antitone_notOr {t : List Layer} (ht : t ∈ notOr.layers.tails) :
    Antitone (notOr.environment t) := by
  simp [notOr] at ht
  rcases ht with rfl | rfl <;>
    exact Environment.antitone_of_sign_eq_neg_one _ (by simp [notOr]; decide)

theorem not_licenses_notAnd : ¬notAnd.Licenses anyItem.Acceptable :=
  fun ⟨_, ht, ha⟩ ↦ not_antitone_notAnd ht ha

theorem licenses_notAnd : notAnd.Licenses someItem.Acceptable :=
  ⟨[], by simp, not_antitone_notAnd (by simp)⟩

theorem licenses_notOr : notOr.Licenses anyItem.Acceptable :=
  ⟨[], by simp, antitone_notOr (by simp)⟩

theorem not_licenses_notOr : ¬notOr.Licenses someItem.Acceptable :=
  fun ⟨_, ht, ha⟩ ↦ ha (antitone_notOr ht)

/-- *John didn't drink wine and …* is downward entailing with respect to the indefinite, but not
once strengthened by its implicature that John drank one of them, so *any* is anti-licensed and
*some* licensed in it; *John didn't drink wine or …* is its own strengthened meaning, and the
reverse holds. -/
theorem disruption :
    (Antitone (fun Q ↦ (notConn conj Q).ordinary) ∧
      ¬notAnd.Licenses anyItem.Acceptable ∧ notAnd.Licenses someItem.Acceptable) ∧
    ((∀ Q, (notConn disj Q).strong = (notConn disj Q).ordinary) ∧
      notOr.Licenses anyItem.Acceptable ∧ ¬notOr.Licenses someItem.Acceptable) :=
  ⟨⟨antitone_notConn_conj_ordinary, not_licenses_notAnd, licenses_notAnd⟩,
    notConn_disj_strong_eq_ordinary, licenses_notOr, not_licenses_notOr⟩

/-! ### Entanglement -/

/-- A world of the sentences with two indefinites: which of two people did which of two things. -/
abbrev World₂ := Finset (Fin 2 × Fin 2)

/-- The meaning of a constituent: a proposition for each value of the trace of the subject. -/
abbrev Clause := Fin 2 → Set World₂

/-- *`x` did `Q`*. -/
def did₂ (x : Fin 2) (Q : Quantifier (Fin 2)) : Set World₂ := {w | Q {y | (x, y) ∈ w}}

/-- The subject `Q` binding its trace in `c`. -/
def subject (Q : Quantifier (Fin 2)) (c : Clause) : Clause := fun _ ↦ {w | Q {x | w ∈ c x}}

/-- The modal base: the worlds in which someone did something. -/
def modalBase₂ : Set World₂ := {w | w.Nonempty}

/-- *It is impossible that `c`*. -/
def impossible₂ (c : Clause) : Clause := fun x ↦ {_w | Disjoint modalBase₂ (c x)}

/-- *I'm not sure that `c`*. -/
def notSure (c : Clause) : Clause := fun x ↦ {_w | ¬modalBase₂ ⊆ c x}

/-- *Someone*, *something*, *anyone* and *anything*: some of the two people or things. -/
def someOne : Quantifier (Fin 2) := Quantifier.Det.some univ

/-- A logical form with polarity items indexed by `ι`, all entangled with one another, as
occurrences of *some* and *any* are: the item at each index, the constituents in which
acceptability is evaluated, numbered from the bottom, the lowest of them containing each item, and
the meaning of each constituent as a function of the meanings of the items. -/
structure LF (ι : Type) [DecidableEq ι] where
  item : ι → Requirement
  height : ℕ
  position : ι → ℕ
  meaning : ℕ → (ι → Quantifier (Fin 2)) → Clause

namespace LF

variable {ι : Type} [DecidableEq ι] (L : LF ι)

/-- The environment of the constituent `j` with respect to the item `i`: its meaning as a function
of the meaning of `i`, the other items meaning what they mean. -/
def env (i : ι) (j : ℕ) (Q : Quantifier (Fin 2)) : Clause :=
  L.meaning j (Function.update (fun _ ↦ someOne) i Q)

/-- The item `i` is acceptable in the constituent `j`. -/
def Acceptable (i : ι) (j : ℕ) : Prop := (L.item i).Acceptable (L.env i j)

mutual

/-- The item `i` is marked as licensed in the constituent `j`, a domain of it, when it is
acceptable there and every other item there counts as acceptable there. -/
inductive Marked : ι → ℕ → Prop
  | intro {i : ι} {j : ℕ} (hp : L.position i ≤ j) (hj : j < L.height) (ha : L.Acceptable i j)
      (h : ∀ i', i' ≠ i → L.position i' ≤ j → CountsAsAcceptable i' j) : Marked i j

/-- The item `i` counts as acceptable in the constituent `j` when it is acceptable there or has
been marked as licensed in a smaller constituent. -/
inductive CountsAsAcceptable : ι → ℕ → Prop
  | acceptable {i : ι} {j : ℕ} (h : L.Acceptable i j) : CountsAsAcceptable i j
  | marked {i : ι} {j k : ℕ} (hk : k < j) (h : Marked i k) : CountsAsAcceptable i j

end

/-- The logical form is licensed when every item is marked as licensed in one of its domains. -/
def Licensed : Prop := ∀ i, ∃ j, L.Marked i j

/-- Without cyclic evaluation: every item is acceptable in one of its domains together with every
other item there. -/
def LicensedSimultaneously : Prop :=
  ∀ i, ∃ j, L.position i ≤ j ∧ j < L.height ∧ L.Acceptable i j ∧
    ∀ i', i' ≠ i → L.position i' ≤ j → L.Acceptable i' j

-- no item is marked as licensed when, in each domain, an item acceptable there finds another
-- item that is not
theorem not_marked
    (h : ∀ j i, L.position i ≤ j → L.Acceptable i j →
      ∃ i', i' ≠ i ∧ L.position i' ≤ j ∧ ¬L.Acceptable i' j) (i : ι) (j : ℕ) :
    ¬L.Marked i j := by
  induction j using Nat.strong_induction_on generalizing i with
  | _ j ih =>
    rintro ⟨hp, -, ha, h'⟩
    obtain ⟨i', hne, hp', hna⟩ := h j i hp ha
    rcases h' i' hne hp' with ha' | ⟨hk, hm⟩
    exacts [hna ha', ih _ hk i' hm]

-- cyclic evaluation licenses every logical form that simultaneous evaluation does
theorem LicensedSimultaneously.licensed (h : L.LicensedSimultaneously) : L.Licensed := fun i ↦
  let ⟨j, hp, hj, ha, h'⟩ := h i
  ⟨j, .intro hp hj ha fun i' hi' hp' ↦ .acceptable (h' i' hi' hp')⟩

-- with a single item, the item is licensed exactly when it is acceptable in one of its domains
theorem licensed_iff_of_subsingleton [Subsingleton ι] :
    L.Licensed ↔ ∀ i, ∃ j, L.position i ≤ j ∧ j < L.height ∧ L.Acceptable i j :=
  forall_congr' fun i ↦ exists_congr fun j ↦ by
    refine ⟨?_, fun ⟨hp, hj, ha⟩ ↦ .intro hp hj ha fun i' hi' ↦ absurd (Subsingleton.elim i' i) hi'⟩
    rintro ⟨hp, hj, ha, -⟩
    exact ⟨hp, hj, ha⟩

end LF

section Acceptability

variable {σ P : Type} [BooleanAlgebra σ] [BooleanAlgebra P] {f : σ → P}

theorem not_antitone_of_monotone (h : Monotone f) (hne : f ⊥ ≠ f ⊤) : ¬Antitone f :=
  fun ha ↦ hne (le_antisymm (h bot_le) (ha bot_le))

theorem not_acceptable_someItem (h : Antitone f) : ¬someItem.Acceptable f :=
  fun ha ↦ ha h

-- (30), (43)
theorem complementary : anyItem.Acceptable f ↔ ¬someItem.Acceptable f :=
  not_not.symm

end Acceptability

/-! #### Monotonicity of the constituents -/

theorem monotone_did₂ (x : Fin 2) : Monotone (did₂ x) := fun _ _ h _ hw ↦ h _ hw

theorem monotone_subject_left (c : Clause) : Monotone fun Q ↦ subject Q c :=
  fun _ _ h _ _ hw ↦ h _ hw

theorem monotone_subject_right : Monotone (subject someOne) :=
  fun _ _ h _ _ hw ↦ Quantifier.Det.monotone_some univ (fun x hx ↦ h x hx) hw

theorem antitone_impossible₂ : Antitone impossible₂ := fun _ _ h x _ hd ↦
  Disjoint.mono_right (h x) hd

theorem antitone_notSure : Antitone notSure := fun _ _ h x _ hn hs ↦ hn (hs.trans (h x))

@[simp]
theorem modalBase₂_ne_empty : modalBase₂ ≠ ∅ :=
  Nonempty.ne_empty ⟨({(0, 0)} : World₂), by simp [modalBase₂]⟩

theorem not_modalBase₂_subset_empty : ¬modalBase₂ ⊆ ∅ := fun h ↦
  modalBase₂_ne_empty (subset_empty_iff.1 h)

/-! #### The logical forms -/

-- the object is item `0`, the subject item `1`

/-- *It is impossible that `subj` stole `obj`*, the subject above its clause: the polarity phrase,
TP and CP of the embedded clause, and the polarity phrase and TP of the matrix. -/
def impossibleSubjObj (obj subj : Requirement) : LF (Fin 2) where
  item := ![obj, subj]
  height := 5
  position := ![0, 1]
  meaning
    | 0, Q => fun x ↦ did₂ x (Q 0)
    | 1, Q | 2, Q => subject (Q 1) fun x ↦ did₂ x (Q 0)
    | _, Q => impossible₂ (subject (Q 1) fun x ↦ did₂ x (Q 0))

-- (92b), (93)
/-- *It is impossible that someone stole anything*, with *someone* below *impossible*. -/
def impossibleSomeoneAnything := impossibleSubjObj anyItem someItem

-- (103b), (105a)
/-- *It is impossible that anyone stole something*, with *something* below *impossible*. -/
def impossibleAnyoneSomething := impossibleSubjObj someItem anyItem

-- (98), (102a)
/-- *It's impossible that someone isn't eating anything*, with *someone* below the negation. -/
def impossibleNotSomeoneAnything : LF (Fin 2) where
  item := ![anyItem, someItem]
  height := 5
  position := ![0, 0]
  meaning
    | 0, Q | 1, Q | 2, Q => (subject (Q 1) fun x ↦ did₂ x (Q 0))ᶜ
    | _, Q => impossible₂ (subject (Q 1) fun x ↦ did₂ x (Q 0))ᶜ

-- (98), (102b)
/-- *It's impossible that someone isn't eating anything*, with *someone* above the negation. -/
def impossibleSomeoneNotAnything : LF (Fin 2) where
  item := ![anyItem, someItem]
  height := 5
  position := ![0, 1]
  meaning
    | 0, Q => fun x ↦ (did₂ x (Q 0))ᶜ
    | 1, Q | 2, Q => subject (Q 1) fun x ↦ (did₂ x (Q 0))ᶜ
    | _, Q => impossible₂ (subject (Q 1) fun x ↦ (did₂ x (Q 0))ᶜ)

/-- *I'm not sure that `subj` understood `obj`*, both items in the embedded polarity phrase. -/
def notSureSubjObj (obj subj : Requirement) : LF (Fin 2) where
  item := ![obj, subj]
  height := 5
  position := ![0, 0]
  meaning
    | 0, Q | 1, Q | 2, Q => subject (Q 1) fun x ↦ did₂ x (Q 0)
    | _, Q => notSure (subject (Q 1) fun x ↦ did₂ x (Q 0))

-- (122b), (122c)
/-- *I'm not sure that someone understood anything*. -/
def notSureSomeoneAnything := notSureSubjObj anyItem someItem

/-! #### Acceptability in the logical forms -/

theorem monotone_did₂_fun : Monotone fun Q (x : Fin 2) ↦ did₂ x Q := fun _ _ h x ↦ monotone_did₂ x h

theorem impossible₂_bot_ne_top {f : Quantifier (Fin 2) → Clause} (h0 : f ⊥ = ⊥) (h1 : f ⊤ = ⊤) :
    impossible₂ (f ⊥) ≠ impossible₂ (f ⊤) := fun h ↦ by
  have := congrArg (fun c ↦ (∅ : World₂) ∈ c 0) h
  simp [impossible₂, h0, h1] at this

theorem did₂_fun_bot : (fun x ↦ did₂ x ⊥) = ⊥ :=
  rfl

theorem did₂_fun_top : (fun x ↦ did₂ x ⊤) = ⊤ :=
  rfl

@[simp]
theorem subject_bot (c : Clause) : subject ⊥ c = ⊥ :=
  rfl

@[simp]
theorem subject_top (c : Clause) : subject ⊤ c = ⊤ :=
  rfl

@[simp]
theorem subject_someOne_bot : subject someOne ⊥ = ⊥ := by
  ext; simp [subject, someOne, Quantifier.Det.some]

@[simp]
theorem subject_someOne_top : subject someOne ⊤ = ⊤ := by
  ext; simp [subject, someOne, Quantifier.Det.some]

-- the environments, the other item meaning what it means: in the embedded clause the item is in an
-- upward-entailing environment, below *impossible* or *not sure* in a downward-entailing one

section ImpossibleSubjObj

variable {obj subj : Requirement}

theorem monotone_impossibleSubjObj_env {i : Fin 2} {j : ℕ} (hj : j ≤ 2) :
    Monotone ((impossibleSubjObj obj subj).env i j) := by
  interval_cases j <;> fin_cases i
  · exact monotone_did₂_fun
  · exact fun _ _ _ ↦ le_rfl
  all_goals first
    | exact monotone_subject_right.comp monotone_did₂_fun
    | exact monotone_subject_left fun x ↦ did₂ x someOne

theorem antitone_impossibleSubjObj_env_zero (k : ℕ) :
    Antitone ((impossibleSubjObj obj subj).env 0 (k + 3)) :=
  antitone_impossible₂.comp_monotone (monotone_subject_right.comp monotone_did₂_fun)

theorem antitone_impossibleSubjObj_env_one (k : ℕ) :
    Antitone ((impossibleSubjObj obj subj).env 1 (k + 3)) := by
  have ha : Antitone fun Q ↦ impossible₂ (subject Q fun x ↦ did₂ x someOne) :=
    antitone_impossible₂.comp_monotone (monotone_subject_left _)
  exact ha

-- in the embedded clause the environment of the object is not constant
theorem not_antitone_impossibleSubjObj_env_zero {j : ℕ} (hj : j ≤ 2) :
    ¬Antitone ((impossibleSubjObj obj subj).env 0 j) := by
  interval_cases j
  · exact not_antitone_of_monotone monotone_did₂_fun (by
      show (fun x ↦ did₂ x ⊥) ≠ fun x ↦ did₂ x ⊤
      rw [did₂_fun_bot, did₂_fun_top]; exact bot_ne_top)
  all_goals exact not_antitone_of_monotone (monotone_subject_right.comp monotone_did₂_fun) (by
    show subject someOne (fun x ↦ did₂ x ⊥) ≠ subject someOne (fun x ↦ did₂ x ⊤)
    rw [did₂_fun_bot, did₂_fun_top, subject_someOne_bot, subject_someOne_top]; exact bot_ne_top)

-- nor is that of the subject in the constituents that contain it
theorem not_antitone_impossibleSubjObj_env_one {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ 2) :
    ¬Antitone ((impossibleSubjObj obj subj).env 1 j) := by
  interval_cases j <;>
    exact not_antitone_of_monotone (monotone_subject_left fun x ↦ did₂ x someOne) (by
      show subject ⊥ (fun x ↦ did₂ x someOne) ≠ subject ⊤ fun x ↦ did₂ x someOne
      rw [subject_bot, subject_top]; exact bot_ne_top)

end ImpossibleSubjObj

-- (92b)
theorem not_licensed_impossibleSomeoneAnything : ¬impossibleSomeoneAnything.Licensed := fun h ↦ by
  obtain ⟨j, hj⟩ := h 0
  refine LF.not_marked _ (fun j i _ ha ↦ ?_) 0 j hj
  rcases le_or_gt j 2 with hj2 | hj2
  · have h0 : ¬impossibleSomeoneAnything.Acceptable 0 j :=
      not_antitone_impossibleSubjObj_env_zero hj2
    fin_cases i
    · exact absurd ha h0
    · exact ⟨0, by decide, Nat.zero_le _, h0⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj2
    have h1 : ¬impossibleSomeoneAnything.Acceptable 1 (k + 3) :=
      not_acceptable_someItem (antitone_impossibleSubjObj_env_one k)
    fin_cases i
    · exact ⟨1, by decide, by simp [impossibleSomeoneAnything, impossibleSubjObj], h1⟩
    · exact absurd ha h1

theorem marked_impossibleAnyoneSomething : impossibleAnyoneSomething.Marked 0 0 :=
  .intro le_rfl (by decide) (not_antitone_of_monotone
    (monotone_impossibleSubjObj_env (by decide)) (show (fun x ↦ did₂ x ⊥) ≠ fun x ↦ did₂ x ⊤ by
      rw [did₂_fun_bot, did₂_fun_top]; exact bot_ne_top)) fun i' hi' hp ↦ by
    fin_cases i'
    · exact absurd rfl hi'
    · exact absurd hp (by decide)

-- (103b)
theorem licensed_impossibleAnyoneSomething : impossibleAnyoneSomething.Licensed := fun i ↦ by
  fin_cases i
  · exact ⟨0, marked_impossibleAnyoneSomething⟩
  · refine ⟨3, .intro (by decide) (by decide)
      (antitone_impossibleSubjObj_env_one 0) fun i' hi' _ ↦ ?_⟩
    fin_cases i'
    · exact .marked (by decide) marked_impossibleAnyoneSomething
    · exact absurd rfl hi'

theorem not_licensedSimultaneously_impossibleAnyoneSomething :
    ¬impossibleAnyoneSomething.LicensedSimultaneously := fun h ↦ by
  obtain ⟨j, hp, -, ha, h'⟩ := h 1
  rcases le_or_gt j 2 with hj2 | hj2
  · exact not_antitone_impossibleSubjObj_env_one
      (by simpa [impossibleAnyoneSomething, impossibleSubjObj] using hp) hj2 ha
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj2
    exact not_acceptable_someItem (antitone_impossibleSubjObj_env_zero k)
      (h' 0 (by decide) (Nat.zero_le _))

/-- With *some* and *any* entangled, *it is impossible that someone stole anything* is
anti-licensed and *it is impossible that anyone stole something* licensed, *something* being
marked as licensed in its own clause before *anyone* is evaluated; evaluated together rather than
cyclically, the second would be anti-licensed as well. -/
theorem cyclicity :
    ¬impossibleSomeoneAnything.Licensed ∧ impossibleAnyoneSomething.Licensed ∧
      ¬impossibleAnyoneSomething.LicensedSimultaneously :=
  ⟨not_licensed_impossibleSomeoneAnything, licensed_impossibleAnyoneSomething,
    not_licensedSimultaneously_impossibleAnyoneSomething⟩

-- (98), (102a): below the negation the environments are downward entailing, below *impossible*
-- upward entailing again
theorem not_licensed_impossibleNotSomeoneAnything :
    ¬impossibleNotSomeoneAnything.Licensed := fun h ↦ by
  obtain ⟨j, hj⟩ := h 0
  refine LF.not_marked _ (fun j i _ ha ↦ ?_) 0 j hj
  rcases le_or_gt j 2 with hj2 | hj2
  · have h1 : ¬impossibleNotSomeoneAnything.Acceptable 1 j := by
      have ha' : Antitone fun Q ↦ (subject Q fun x ↦ did₂ x someOne)ᶜ :=
        compl_anti.comp_monotone (monotone_subject_left _)
      have hc : Antitone (impossibleNotSomeoneAnything.env 1 j) := by
        interval_cases j <;> exact ha'
      exact not_acceptable_someItem hc
    fin_cases i
    · exact ⟨1, by decide, Nat.zero_le _, h1⟩
    · exact absurd ha h1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj2
    have h0 : ¬impossibleNotSomeoneAnything.Acceptable 0 (k + 3) :=
      not_antitone_of_monotone (f := fun Q ↦ impossible₂
        (subject someOne fun x ↦ did₂ x Q)ᶜ) (antitone_impossible₂.comp
          (compl_anti.comp_monotone (monotone_subject_right.comp monotone_did₂_fun))) (by
        show impossible₂ (subject someOne fun x ↦ did₂ x ⊥)ᶜ ≠
          impossible₂ (subject someOne fun x ↦ did₂ x ⊤)ᶜ
        rw [did₂_fun_bot, did₂_fun_top, subject_someOne_bot, subject_someOne_top, compl_bot,
          compl_top]
        intro h
        have := congrArg (fun c ↦ (∅ : World₂) ∈ c 0) h
        simp [impossible₂] at this)
    fin_cases i
    · exact absurd ha h0
    · exact ⟨0, by decide, Nat.zero_le _, h0⟩

theorem marked_impossibleSomeoneNotAnything : impossibleSomeoneNotAnything.Marked 0 0 := by
  have ha : Antitone fun Q (x : Fin 2) ↦ (did₂ x Q)ᶜ := fun _ _ h x ↦ compl_le_compl
    (monotone_did₂ x h)
  refine .intro le_rfl (by decide) ha fun i' hi' hp ↦ ?_
  fin_cases i'
  · exact absurd rfl hi'
  · exact absurd hp (by decide)

-- (98), (102b): *someone* above the negation is marked as licensed in the embedded TP once
-- *anything* is in the polarity phrase below it
theorem licensed_impossibleSomeoneNotAnything : impossibleSomeoneNotAnything.Licensed :=
  fun i ↦ by
  fin_cases i
  · exact ⟨0, marked_impossibleSomeoneNotAnything⟩
  · refine ⟨1, .intro le_rfl (by decide) (not_antitone_of_monotone
      (f := fun Q ↦ subject Q fun x ↦ (did₂ x someOne)ᶜ) (monotone_subject_left _) (by simp))
      fun i' hi' _ ↦ ?_⟩
    fin_cases i'
    · exact .marked (by decide) marked_impossibleSomeoneNotAnything
    · exact absurd rfl hi'

section NotSureSubjObj

variable {obj subj : Requirement}

theorem monotone_notSureSubjObj_env {i : Fin 2} {j : ℕ} (hj : j ≤ 2) :
    Monotone ((notSureSubjObj obj subj).env i j) := by
  interval_cases j <;> fin_cases i
  all_goals first
    | exact monotone_subject_right.comp monotone_did₂_fun
    | exact monotone_subject_left fun x ↦ did₂ x someOne

theorem antitone_notSureSubjObj_env_zero (k : ℕ) :
    Antitone ((notSureSubjObj obj subj).env 0 (k + 3)) :=
  antitone_notSure.comp_monotone (monotone_subject_right.comp monotone_did₂_fun)

theorem antitone_notSureSubjObj_env_one (k : ℕ) :
    Antitone ((notSureSubjObj obj subj).env 1 (k + 3)) := by
  have ha : Antitone fun Q ↦ notSure (subject Q fun x ↦ did₂ x someOne) :=
    antitone_notSure.comp_monotone (monotone_subject_left _)
  exact ha

-- in the embedded clause the environment of the object is not constant
theorem not_antitone_notSureSubjObj_env_zero {j : ℕ} (hj : j ≤ 2) :
    ¬Antitone ((notSureSubjObj obj subj).env 0 j) := by
  interval_cases j <;>
    exact not_antitone_of_monotone (monotone_subject_right.comp monotone_did₂_fun) (by
      show subject someOne (fun x ↦ did₂ x ⊥) ≠ subject someOne (fun x ↦ did₂ x ⊤)
      rw [did₂_fun_bot, did₂_fun_top, subject_someOne_bot, subject_someOne_top]
      exact bot_ne_top)

-- below *not sure* the environment of the subject is not anti-additive: in every world of the
-- modal base the first person or the second did something, but in some the first did nothing and
-- in some the second did nothing
theorem not_isAntiAdditive_notSureSubjObj_env :
    ¬Negation.HasStrength ((notSureSubjObj obj subj).env 1 3) .antiAdditive := fun h ↦ by
  have := congrArg (fun c ↦ (∅ : World₂) ∈ c 0)
    (h (Quantifier.Det.some {0}) (Quantifier.Det.some {1}))
  simp [LF.env, notSureSubjObj, notSure, subject, did₂, modalBase₂, someOne,
    Quantifier.Det.some] at this
  refine absurd (this.2 ⟨⟨{(1, 0)}, by simp, by simp⟩, ⟨{(0, 0)}, by simp, by simp⟩⟩) ?_
  rintro ⟨w, ⟨⟨x, y⟩, hxy⟩, h0, h1⟩
  fin_cases x
  exacts [h0 ⟨y, hxy⟩, h1 ⟨y, hxy⟩]

end NotSureSubjObj

-- (122b), (122c)
theorem not_licensed_notSureSomeoneAnything : ¬notSureSomeoneAnything.Licensed := fun h ↦ by
  obtain ⟨j, hj⟩ := h 0
  refine LF.not_marked _ (fun j i _ ha ↦ ?_) 0 j hj
  rcases le_or_gt j 2 with hj2 | hj2
  · have h0 : ¬notSureSomeoneAnything.Acceptable 0 j :=
      not_antitone_notSureSubjObj_env_zero hj2
    fin_cases i
    · exact absurd ha h0
    · exact ⟨0, by decide, Nat.zero_le _, h0⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj2
    have h1 : ¬notSureSomeoneAnything.Acceptable 1 (k + 3) :=
      not_acceptable_someItem (antitone_notSureSubjObj_env_one k)
    fin_cases i
    · exact ⟨1, by decide, Nat.zero_le _, h1⟩
    · exact absurd ha h1

-- with the anti-additive classification, *someone* and *anything* are both acceptable below
-- *not sure*
theorem licensed_notSureSubjObj_someone :
    (notSureSubjObj anyItem someoneItem).Licensed := by
  have h0 : (notSureSubjObj anyItem someoneItem).Acceptable
      0 3 := antitone_notSureSubjObj_env_zero 0
  have h1 : (notSureSubjObj anyItem someoneItem).Acceptable
      1 3 := not_isAntiAdditive_notSureSubjObj_env (obj := anyItem) (subj := someoneItem)
  intro i
  refine ⟨3, .intro (by fin_cases i <;> decide) (by decide) (by fin_cases i <;> assumption)
    fun i' hi' _ ↦ .acceptable ?_⟩
  fin_cases i <;> fin_cases i' <;> first | exact absurd rfl hi' | assumption

/-- Below *not sure*, downward entailing without being anti-additive, *someone … anything* is
anti-licensed when downward entailment blocks *some*, and would be licensed if only
anti-additivity blocked it. -/
theorem downwardEntailment :
    ¬notSureSomeoneAnything.Licensed ∧ (notSureSubjObj anyItem someoneItem).Licensed :=
  ⟨not_licensed_notSureSomeoneAnything, licensed_notSureSubjObj_someone⟩

/-! ### The judgments -/

/-- The path of the item of a row with a connective: its strengthened polarity phrase. -/
noncomputable def path? (e : Datum) : Option (Path (Quantifier (Fin 2)) (Set World)) :=
  match Examples.connective e with
  | some .and => some notAnd
  | some .or => some notOr
  | none => none

/-- The licensing of a row's item in its path. -/
noncomputable def licensing? (e : Datum) : Option Prop :=
  (path? e).bind fun p ↦ (Examples.item e).map fun i ↦ p.Licenses (itemClass i).Acceptable

private theorem of_licensed {j : Judgment} {p : Prop} (hj : j.band ≠ .rejected) (hp : p) :
    (j.band = .accepted → p) ∧ (j.band = .rejected → ¬p) :=
  ⟨fun _ ↦ hp, fun h ↦ absurd h hj⟩

private theorem of_not_licensed {j : Judgment} {p : Prop} (hj : j.band ≠ .accepted) (hp : ¬p) :
    (j.band = .accepted → p) ∧ (j.band = .rejected → ¬p) :=
  ⟨fun h ↦ absurd h hj, fun _ ↦ hp⟩

private theorem rows_licensing : ∀ e ∈ Examples.all, ∀ p ∈ licensing? e, ∀ j ∈ judgment? e,
    (j.band = .accepted → p) ∧ (j.band = .rejected → ¬p) := by
  simp only [Examples.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rintro p ⟨⟩ j ⟨⟩
  exacts [of_not_licensed (by decide) not_licenses_notAnd,
    of_licensed (by decide) licenses_notOr,
    of_licensed (by decide) licenses_notAnd,
    of_not_licensed (by decide) not_licenses_notOr]

-- the licensing condition is necessary, (30) and (43): an item judged acceptable has a domain in
-- which it is acceptable
theorem licensed_of_accepted : ∀ e ∈ Examples.all, ∀ p ∈ licensing? e, ∀ j ∈ judgment? e,
    j.band = .accepted → p :=
  fun e he p hp j hj ↦ (rows_licensing e he p hp j hj).1

-- and it excludes each item the paper stars: none of its domains is one in which it is acceptable
theorem not_licensed_of_rejected : ∀ e ∈ Examples.all, ∀ p ∈ licensing? e, ∀ j ∈ judgment? e,
    j.band = .rejected → ¬p :=
  fun e he p hp j hj ↦ (rows_licensing e he p hp j hj).2

theorem readCount_licensing : Datum.ReadCount licensing? Examples.all 4 := by
  decide +kernel

/-- The requirement of a subject. -/
def subjectClass : Examples.Subject → Requirement
  | .someone => someItem
  | .anyone => anyItem

/-- The requirement of an object. -/
def objectClass : Examples.Object → Requirement
  | .anything => anyItem
  | .something => someItem

/-- The logical form of a reading of a row with two items, read from its subject, object,
superordinate expression and clausemate negation, and from the scopes the reading names. -/
def lf? (e : Datum) (r : Examples.Reading) : Option (LF (Fin 2)) :=
  match Examples.subject e, Examples.object e, Examples.superordinate e, Examples.clause e, r with
  | some s, some o, some .impossible, some .positive, .imposSome =>
      some (impossibleSubjObj (objectClass o) (subjectClass s))
  | some .someone, some .anything, some .impossible, some .negative, .imposNegSomeAny =>
      some impossibleNotSomeoneAnything
  | some .someone, some .anything, some .impossible, some .negative, .imposSomeNegAny =>
      some impossibleSomeoneNotAnything
  | some s, some o, some .notSure, some .positive, .negSome =>
      some (notSureSubjObj (objectClass o) (subjectClass s))
  | _, _, _, _, _ => none

private theorem rows_entanglement : ∀ e ∈ Examples.all, ∀ r, ∀ j ∈ Examples.reading e r,
    ∀ L ∈ lf? e r, (j.band = .accepted → L.Licensed) ∧ (j.band = .rejected → ¬L.Licensed) := by
  simp only [Examples.all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rintro (_ | _ | _ | _ | _) j ⟨⟩ L ⟨⟩
  exacts [of_not_licensed (by decide) not_licensed_impossibleSomeoneAnything,
    of_not_licensed (by decide) not_licensed_impossibleNotSomeoneAnything,
    of_licensed (by decide) licensed_impossibleSomeoneNotAnything,
    of_licensed (by decide) licensed_impossibleAnyoneSomething,
    of_not_licensed (by decide) not_licensed_notSureSomeoneAnything]

-- the final condition is necessary, (118): a reading judged acceptable has every item marked as
-- licensed in one of its domains
theorem licensed_of_accepted_reading : ∀ e ∈ Examples.all, ∀ r, ∀ j ∈ Examples.reading e r,
    ∀ L ∈ lf? e r, j.band = .accepted → L.Licensed :=
  fun e he r j hj L hL ↦ (rows_entanglement e he r j hj L hL).1

-- and it excludes each reading the paper stars
theorem not_licensed_of_rejected_reading : ∀ e ∈ Examples.all, ∀ r, ∀ j ∈ Examples.reading e r,
    ∀ L ∈ lf? e r, j.band = .rejected → ¬L.Licensed :=
  fun e he r j hj L hL ↦ (rows_entanglement e he r j hj L hL).2

-- the readings that the rows judge and that have a logical form
theorem readCount_entanglement :
    (Examples.all.map fun e ↦ (Finset.univ.filter fun r ↦
      (Examples.reading e r).isSome ∧ (lf? e r).isSome).card).sum = 5 := by
  decide +kernel

end Homer2021
