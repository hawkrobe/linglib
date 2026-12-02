/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Finset.Prod
public import Linglib.Semantics.Exhaustification.Basic
public import Linglib.Syntax.Reflex
public import Linglib.Languages.Tangale.TAM
public import Linglib.Languages.Tangale.Focus
public import Linglib.Data.Examples.HartmannZimmermann2004
public import Linglib.Data.Examples.Readers

/-!
# Hartmann and Zimmermann (2004): Focus strategies in Chadic

Tangale marks a focused subject by placing it after the verb, a focused intransitive predicate
by the verbal suffix *-i*, and a focus on the verb, the verb phrase or the object of a transitive
perfective clause by a prosodic boundary after the verb, which blocks vowel elision and left line
delinking there. In the progressive, a focus that is not on the subject is not marked at all.
We define `realize`, the marking of each focus configuration, and the paper's two models of what
a marking says about the focus, each as the set of foci of the clauses so marked. The first,
`model`, takes the perfective clauses with the same marking. The second, `altModel`, takes the
clauses of either aspect with the same displaced constituents.

A constituent is marked whenever it is focused exactly when it is the subject, and the marking
of a clause determines its focus exactly when the focus is the subject. The first model reads
displacement as subject focus, the suffix as focus on the verb or the verb phrase, the boundary
as focus on the verb, the verb phrase or the object, and no marking as no narrow focus, and it
admits the focus of a clause exactly when the clause is perfective or its focus is the subject.
The second reads displacement as subject focus and anything else as focus on the verb, the verb
phrase or the object. The particle *núm* 'only' stands before the object whether it associates
with the object, the verb phrase or the verb, and the foci of the boundary give that one string
pairwise distinct readings.

## Implementation notes

A configuration carries the language file's tense–aspect category, the paper's progressive being
its continuous, and `Config.WF` restricts configurations to the two aspects the paper documents.
The paper notes that *-i* does not occur with every intransitive verb and is to a degree
optional; `realize` gives it to every intransitive perfective predicate focus. The suffix and the
boundary are hosted by the verb whatever the extent of the focus, so that configurations the
paper reports as identical in form have equal markings.

## References

* [hartmann-zimmermann-2004]
-/

@[expose] public section

namespace HartmannZimmermann2004

open Exhaustification Reflex

/-! ### Marking -/

/-- The focused constituent in the paper's paradigm. -/
inductive Focused where
  | subject | verb | vp | object
  deriving DecidableEq, Repr, Fintype

/-- A focus configuration of the paper's paradigm. -/
structure Config where
  /-- The focused constituent. -/
  focused : Focused
  /-- The tense–aspect category of the clause. -/
  tam : Tangale.TAM
  /-- Whether the predicate is transitive. -/
  transitive : Bool
  deriving DecidableEq, Repr

/-- A configuration is in the paper's paradigm when object focus has a transitive predicate and
the aspect is perfective or continuous. -/
def Config.WF (c : Config) : Prop :=
  (c.focused = .object → c.transitive) ∧ (c.tam = .perfective ∨ c.tam = .continuous)

instance (c : Config) : Decidable c.WF :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The marking of a configuration: a focused subject is displaced (17b), an intransitive
perfective predicate bears *-i* (24b), a transitive perfective clause has the boundary after its
verb (25a–c), and nothing else is marked (32a–c). -/
def realize : Config → Finset (Reflex Focused)
  | ⟨.subject, _, _⟩ => {.displacement .subject}
  | ⟨_, .perfective, false⟩ => {.morpheme .verb [Tangale.focusSuffix]}
  | ⟨_, .perfective, true⟩ => {.boundary .verb}
  | _ => ∅

-- (31), (32a–c)
theorem realize_eq_empty_of_continuous {c : Config} (hs : c.focused ≠ .subject)
    (ha : c.tam = .continuous) : realize c = ∅ := by
  obtain ⟨f, a, t⟩ := c
  cases ha
  cases f <;> first | exact absurd rfl hs | rfl

/-- (34): a constituent is marked in every configuration that focuses it exactly when it is the
subject. -/
theorem forall_realize_nonempty_iff (f : Focused) :
    (∀ c : Config, c.WF → c.focused = f → (realize c).Nonempty) ↔ f = .subject := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hf
    have := h ⟨f, .continuous, true⟩ ⟨fun _ ↦ rfl, .inr rfl⟩ rfl
    rw [realize_eq_empty_of_continuous hf rfl] at this
    exact Finset.not_nonempty_empty this
  · rintro rfl ⟨_, _, _⟩ - rfl
    exact Finset.singleton_nonempty _

theorem not_perceptible_realize : ¬ Perceptible realize :=
  fun h ↦ Finset.not_nonempty_empty (h ⟨.object, .continuous, true⟩)

/-! ### What a marking says about the focus

A marking says that the focus is one of the constituents so marked in some clause. Both of the
paper's models are of this form: they differ in the clauses and in how much of the marking is
read. -/

/-- The configurations of the paradigm in the aspects `A`. -/
def paradigm (A : Finset Tangale.TAM) : Finset Config :=
  ((Finset.univ ×ˢ A ×ˢ Finset.univ).image fun (f, a, t) ↦ ⟨f, a, t⟩).filter (·.WF)

/-- The foci of the clauses in the aspects `A` to which `r` gives the marking `m`. -/
def foci {M : Type*} [DecidableEq M] (A : Finset Tangale.TAM) (r : Config → M) (m : M) :
    Finset Focused :=
  ((paradigm A).filter (r · = m)).image Config.focused

/-- (30): the focus model for Tangale gives a marking the foci so marked in the perfective. -/
def model : Finset (Reflex Focused) → Finset Focused :=
  foci {.perfective} realize

/-- The displaced constituents of a marking. -/
def displaced (m : Finset (Reflex Focused)) : Finset (Reflex Focused) :=
  m.filter (·.modality = .displacement)

/-- (35): the alternative focus model reads only displacement, and gives a marking the foci of
the clauses of either aspect with the same displaced constituents. -/
def altModel (m : Finset (Reflex Focused)) : Finset Focused :=
  foci {.perfective, .continuous} (displaced ∘ realize) (displaced m)

/-- The strategy a marking belongs to: postposing if it has a displaced constituent, otherwise
suffixation if it has a morpheme, otherwise the boundary if it has one. -/
def strategy (m : Finset (Reflex Focused)) : Examples.Strategy :=
  if .displacement ∈ m.image modality then .postposing
  else if .morpheme ∈ m.image modality then .suffixI
  else if .boundary ∈ m.image modality then .boundary
  else .unmarked

/-- The model (30) reads postposing as subject focus, suffixation as focus on the verb or the
verb phrase, the boundary as focus on the verb, the verb phrase or the object, and no marking
as no narrow focus. -/
theorem model_realize : ∀ c ∈ paradigm {.perfective, .continuous},
    model (realize c) = match strategy (realize c) with
      | .postposing => {.subject}
      | .suffixI => {.verb, .vp}
      | .boundary => {.verb, .vp, .object}
      | .unmarked => ∅ := by
  decide

/-- The alternative model (35) reads postposing as subject focus and any other marking as focus
on the verb, the verb phrase or the object. -/
theorem altModel_realize : ∀ c ∈ paradigm {.perfective, .continuous},
    altModel (realize c) =
      if strategy (realize c) = .postposing then {.subject} else {.verb, .vp, .object} := by
  decide

/-- The model (30) admits the focus of a clause exactly when the clause is perfective or its
focus is the subject. -/
theorem focused_mem_model_realize_iff : ∀ c ∈ paradigm {.perfective, .continuous},
    (c.focused ∈ model (realize c) ↔ c.tam = .perfective ∨ c.focused = .subject) := by
  decide

-- (34)
theorem foci_realize_eq_singleton_iff : ∀ c ∈ paradigm {.perfective, .continuous},
    (foci {.perfective, .continuous} realize (realize c) = {c.focused} ↔
      c.focused = .subject) := by
  decide

/-! ### Association with *núm*

The particle *núm* 'only' combines only with nominal expressions, so (36a–c) are one string, and
it associates with the object, the verb phrase or the verb. -/

/-- The facts the continuations of (36a–c) deny. -/
inductive Fact where
  | boughtBook | boughtShirt | readBook
  deriving DecidableEq, Repr, Fintype

/-- The proposition that a fact holds, over worlds as sets of facts. -/
def holds (x : Fact) : Set (Set Fact) := {w | x ∈ w}

theorem irredundant_holds : Irredundant holds :=
  fun x ↦ ⟨{x}, rfl, fun _ hy hyx ↦ hy hyx⟩

/-- The alternatives *núm* quantifies over when it associates with a constituent of 'I bought
the book': other things bought for the object (36a), anything else done for the verb phrase
(36b), and other things done with the book for the verb (36c). Association with a subject, which
needs the subject after the verb (37), is not modelled. -/
def contrast : Focused → Option (Finset Fact)
  | .object => some {.boughtBook, .boughtShirt}
  | .vp => some {.boughtBook, .boughtShirt, .readBook}
  | .verb => some {.boughtBook, .readBook}
  | .subject => none

/-- The reading of 'I bought only the book' on which *núm* associates with a constituent. -/
def numReading (x : Focused) : Option (Set (Set Fact)) :=
  (contrast x).map fun s ↦ excludes (holds '' ↑s) (holds .boughtBook)

/-- The foci of the boundary after the verb give 'I bought only the book' pairwise distinct
readings (36a–c). -/
theorem numReading_injOn : Set.InjOn numReading ↑(model {.boundary .verb}) := by
  have h := irredundant_holds.excludes_injOn .boughtBook
  have hm : model {.boundary .verb} = {.verb, .vp, .object} := by decide
  rw [hm]
  simp only [Finset.coe_insert, Finset.coe_singleton]
  rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab <;> first
    | rfl
    | exact absurd (h (by decide) (by decide) (Option.some.inj hab)) (by decide)

/-! ### The paper's examples -/

/-- The focused constituent of a row with a narrow focus. -/
def ofFocus : Examples.Focus → Option Focused
  | .subject => some .subject
  | .verb => some .verb
  | .vp => some .vp
  | .object => some .object
  | .allNew => none

/-- The tense–aspect category of a row's aspect. -/
def ofAspect : Examples.Aspect → Tangale.TAM
  | .perfective => .perfective
  | .progressive => .continuous

/-- The configuration of a row with a narrow focus. -/
def config? (e : Datum) : Option Config := do
  let f ← (Examples.focused e).bind ofFocus
  let a ← Examples.aspect e
  let p ← Examples.predicate e
  pure ⟨f, ofAspect a, p == .transitive⟩

-- (17b), (24b), (25a–c), (32a–c)
theorem strategy_realize_eq :
    ∀ e ∈ Examples.all, ∀ c ∈ config? e, c.WF ∧
      ∀ s ∈ Examples.strategy e, strategy (realize c) = s := by
  decide

end HartmannZimmermann2004
