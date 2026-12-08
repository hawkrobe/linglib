module

public import Linglib.Semantics.Possession.Quantifier

/-!
# Vikner and Jensen (2002): A semantic analysis of the English genitive

The genitive *'s* takes a possessor noun phrase and a relational noun: *a girl's teacher* holds
of `P` if some girl has exactly one teacher, who is `P`, so the genitive carries an implicit
definite inside the scope of the possessor. A sortal head noun is first made relational by a
meaning shift, which conjoins it with a relation: with one of its qualia, for the part-whole and
agentive interpretations; with a relation of control, whose controller is animate; or with a
relation supplied by the context, for a pragmatic interpretation. Each shift is the relationalizer
at one of these relations.

The lexical interpretations of a genitive are those its head noun provides: the inherent relation
of a relational noun, and for a sortal noun the control relation together with a shift for each
quale it has. An artifact noun such as *poem* therefore has two, agentive and control. *Favourite*
maps a relation to a relation, and takes the inherent relation of a relational noun or the telic
shift of a sortal one, so *Mary's favourite movie* has a lexical interpretation different from
both of those of *Mary's movie*, and *Anne's favourite sky* has none.

## Implementation notes

A quale `q y x` takes the related entity first: `y` is the whole, the maker or the user of `x`.
The paper writes the agentive and telic qualia with the arguments in the other order and
considers the uniform order in a footnote; with it every shift is the relationalizer. A noun with
a relational and a sortal use is two entries. Relations are indexed by a state `S` so that
*favourite* can compare the states of affairs `R y z` and `R y x`. Sort restrictions other than
the animacy of a controller are hypotheses on the relations.

## TODO

* Postnominal and predicative genitives are outside the paper's analysis.
* The shifts on a noun with a complement, *a girl's report on Clinton*, are not formalized.
* The examples are recorded in `Data/Examples/ViknerJensen2002.json` and not yet read here.

## References

* [vikner-jensen-2002]
* [barker-1995]
* [partee-1997]
-/

@[expose] public section

namespace ViknerJensen2002

open Possession Quantifier Quantifier.Det

variable {E S : Type*}

/-! ### The genitive clitic -/

/-- (16): the genitive *'s* is the possessive quantifier of the possessor `Q` over the relational
noun `R`, with the definite as the quantifier over the possessed. -/
def clitic (Q : Quantifier E) (R : E → E → S → Prop) (s : S) : Quantifier E :=
  PossNP Q the (fun u x ↦ R u x s) Set.univ

-- (16)
theorem clitic_apply (Q : Quantifier E) (R : E → E → S → Prop) (s : S) (P : Set E) :
    clitic Q R s P ↔ Q {u | ∃ x, (∀ y, R u y s ↔ y = x) ∧ x ∈ P} := by
  simp only [clitic, PossNP, the, π_apply, Set.univ_inter]
  refine iff_of_eq (congrArg Q (Set.ext fun a ↦ and_iff_right_of_imp ?_))
  rintro ⟨x, hx, -⟩
  exact ⟨x, trivial, (hx x).2 rfl⟩

theorem not_clitic_individual {a : E} {R : E → E → S → Prop} {s : S} (h : ∀ x, ¬ R a x s)
    (P : Set E) : ¬ clitic (individual a) R s P := by
  rw [clitic_apply]
  rintro ⟨x, hx, -⟩
  exact h x ((hx x).2 rfl)

/-- (13): the definite applied outside the genitive phrase, with scope over the possessor. -/
def wideDefinite (Q : Quantifier E) (R : E → E → S → Prop) (s : S) : Quantifier E :=
  the {y | Q {u | R u y s}}

/-- (11b): with a quantified possessor the definite inside the scope of the possessor and the
definite outside it differ. -/
theorem exists_clitic_ne_wideDefinite :
    ∃ (Q : Quantifier (Fin 4)) (R : Fin 4 → Fin 4 → Unit → Prop) (P : Set (Fin 4)),
      clitic Q R () P ∧ ¬ wideDefinite Q R () P :=
  ⟨every {x | x < 2}, fun u y _ ↦ u = 0 ∧ y = 2 ∨ u = 1 ∧ y = 3, Set.univ,
    by rw [clitic_apply]; decide,
    by unfold wideDefinite the; decide⟩

/-! ### Lexical entries and meaning shifts -/

/-- (8): the qualia roles. -/
inductive Quale where
  | constitutive
  | formal
  | telic
  | agentive
  deriving DecidableEq, Repr

/-- The argument structure of a lexical entry (9): a property, or a relation with the possessor
first, so that `sister' y x` reads *x is a sister of y*. -/
inductive ArgStructure (E S : Type*)
  | sortal (W : E → S → Prop)
  | relational (R : E → E → S → Prop)

/-- A lexical entry (9): an argument structure and its qualia, which are partial. -/
structure Entry (E S : Type*) where
  /-- The argument structure of the entry. -/
  arg : ArgStructure E S
  /-- The relation in each qualia role, where the entry has one. -/
  quale : Quale → Option (E → E → S → Prop)

/-- The lexical interpretations of the genitive relation. -/
inductive Interpretation where
  /-- The relation of a relational head noun, as in *the girl's teacher*. -/
  | inherent
  /-- Whole and part, as in *the girl's nose*. -/
  | partWhole
  /-- Maker and thing made, as in *the girl's poem*. -/
  | agentive
  /-- Control by an animate possessor, as in *the girl's car*. -/
  | control
  deriving DecidableEq, Repr

namespace Entry

variable (σ : Entry E S)

/-- The property of a sortal entry. -/
def sortal : Option (E → S → Prop) :=
  match σ.arg with
  | .sortal W => some W
  | .relational _ => none

/-- The relation of a relational entry. -/
def inherent : Option (E → E → S → Prop) :=
  match σ.arg with
  | .sortal _ => none
  | .relational R => some R

/-- The shift of a sortal entry by one of its qualia: *Co* (23), *Ag* (30) and *Te* (47). -/
def shift (r : Quale) : Option (E → E → S → Prop) :=
  σ.sortal.bind fun W ↦ (σ.quale r).map (π W)

/-- The shift of a sortal entry by a given relation: *Ctr* (33) at the control relation and
*Prag* (36) at a relation of the context. -/
def shiftWith (R : E → E → S → Prop) : Option (E → E → S → Prop) :=
  σ.sortal.map (π · R)

/-- The relational noun an entry provides for each lexical interpretation, by rules (55e) and
(55f). -/
def genitive (ctrl : E → E → S → Prop) : Interpretation → Option (E → E → S → Prop)
  | .inherent => σ.inherent
  | .partWhole => σ.shift .constitutive
  | .agentive => σ.shift .agentive
  | .control => σ.shiftWith ctrl

/-- The lexical interpretations an entry admits. -/
def lexical (ctrl : E → E → S → Prop) : Set Interpretation :=
  {t | (σ.genitive ctrl t).isSome}

end Entry

/-- (43): `x` is `y`'s favourite `R` if `x` is an `R` of `y` and `y` prefers this to any other `R`
of theirs being so, where `prefer T T' y` says that `y` prefers `T'` to `T`. -/
def favourite (prefer : (S → Prop) → (S → Prop) → E → S → Prop) (R : E → E → S → Prop) :
    E → E → S → Prop :=
  fun y x s ↦ R y x s ∧ ∀ z, R y z s ∧ z ≠ x → prefer (R y z) (R y x) y s

/-- The relations *favourite N* has on a lexical interpretation, by rules (55d) to (55f):
*favourite* applied to the relation of a relational entry or to the telic shift of a sortal
one. -/
def Entry.favourites (σ : Entry E S) (prefer : (S → Prop) → (S → Prop) → E → S → Prop) :
    Set (E → E → S → Prop) :=
  {F | ∃ R, (σ.inherent = some R ∨ σ.shift .telic = some R) ∧ F = favourite prefer R}

/-! ### Predictions -/

variable {ctrl : E → E → S → Prop} {prefer : (S → Prop) → (S → Prop) → E → S → Prop}

/-- A relational noun such as *sister* or *teacher* (9), with its telic quale if it has one. -/
def relationalNoun (R : E → E → S → Prop) (telic : Option (E → E → S → Prop)) : Entry E S :=
  ⟨.relational R, fun r ↦ match r with
    | .telic => telic
    | _ => none⟩

/-- An artifact noun such as *poem* or *car* (9): sortal, with a telic and an agentive quale. -/
def artifact (W : E → S → Prop) (use make : E → E → S → Prop) : Entry E S :=
  ⟨.sortal W, fun r ↦ match r with
    | .telic => some use
    | .agentive => some make
    | _ => none⟩

/-- A sortal noun with no qualia, such as *sky*. -/
def plain (W : E → S → Prop) : Entry E S := ⟨.sortal W, fun _ ↦ none⟩

variable (R : E → E → S → Prop) (telic : Option (E → E → S → Prop)) (W : E → S → Prop)
  (use make : E → E → S → Prop)

theorem lexical_relationalNoun : (relationalNoun R telic).lexical ctrl = {.inherent} := by
  ext t
  cases t <;> simp [Entry.lexical, Entry.genitive, Entry.shift, Entry.shiftWith, Entry.sortal,
    Entry.inherent, relationalNoun]

/-- A genitive whose head is an artifact noun has two lexical interpretations, agentive and
control. -/
theorem lexical_artifact : (artifact W use make).lexical ctrl = {.agentive, .control} := by
  ext t
  cases t <;> simp [Entry.lexical, Entry.genitive, Entry.shift, Entry.shiftWith, Entry.sortal,
    Entry.inherent, artifact]

theorem lexical_plain : (plain W).lexical ctrl = {.control} := by
  ext t
  cases t <;> simp [Entry.lexical, Entry.genitive, Entry.shift, Entry.shiftWith, Entry.sortal,
    Entry.inherent, plain]

/-- An inanimate possessor has no control interpretation, as in *the car's cake*. -/
theorem not_clitic_control {animate : E → S → Prop}
    (hctrl : ∀ y x s, ctrl y x s → animate y s) {a : E} {s : S} (ha : ¬ animate a s)
    (P : Set E) : ¬ clitic (individual a) (π W ctrl) s P :=
  not_clitic_individual (fun _ h ↦ ha (hctrl _ _ _ h.2)) P

-- footnote 21
theorem favourite_subsingleton {y : E} {s : S}
    (h : ∀ T T', prefer T T' y s → ¬ prefer T' T y s) :
    {x | favourite prefer R y x s}.Subsingleton :=
  fun x hx x' hx' ↦ by_contra fun hne ↦ h _ _ (hx.2 x' ⟨hx'.1, Ne.symm hne⟩) (hx'.2 x ⟨hx.1, hne⟩)

theorem favourites_relationalNoun :
    (relationalNoun R none).favourites prefer = {favourite prefer R} := by
  ext F
  simp [Entry.favourites, Entry.inherent, Entry.shift, Entry.sortal, relationalNoun]

/-- *Favourite* with an artifact noun has one lexical interpretation, by the telic quale, where
the genitive alone has the agentive and control ones. -/
theorem favourites_artifact :
    (artifact W use make).favourites prefer = {favourite prefer (π W use)} := by
  ext F
  simp [Entry.favourites, Entry.inherent, Entry.shift, Entry.sortal, artifact, eq_comm]

/-- *Favourite* with a sortal noun that has no telic quale has no lexical interpretation, as in
*Anne's favourite sky*. -/
theorem favourites_plain : (plain W).favourites prefer = ∅ := by
  ext F
  simp [Entry.favourites, Entry.inherent, Entry.shift, Entry.sortal, plain]

end ViknerJensen2002
