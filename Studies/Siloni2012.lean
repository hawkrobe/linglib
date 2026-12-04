module

public import Linglib.Syntax.Reciprocal
public import Studies.HeimLasnikMay1991
public import Linglib.Semantics.ArgumentStructure.EntailmentProfile.RoleList
public import Linglib.Syntax.Feature.Case.Basic
public import Linglib.Semantics.Plurality.Groups

/-!
# Siloni (2012): Reciprocal Verbs and Symmetry

This file formalizes Siloni's split of reciprocal verbs, the predicates expressing
reciprocity without an anaphoric object, by the locus of reciprocalization, the lexicon or the
syntax (`Reciprocal.Formation`, Reinhart and Siloni's lex-syn parameter, building on
Siloni (2008)), and its derivation of nine clustering properties from that split alone.
Reciprocalization eliminates the internal argument position and leaves the subject carrying
both profiles' entailments, as a bundled complex role in the lexicon ((35) and (36),
`reciprocalize`) or as two roles assigned separately by last-resort parasitic assignment in the
syntax ((43), `Merger`, which also derives the ban on derived subjects and the ECM derivation
(63)). Both loci share Landman's group operators: a symmetric verb is a set of atomic
events whose complex role assigns the group of two singular individuals, related to its base by
the meaning postulate of footnote 17 (`IsSymmetricVerb`), from which the underlying directional
events of (41) follow (`IsSymmetricVerb.exists_underlyingReading`); the syntactic reciprocal
has the accumulation reading (46b) and the packed singular reading (47), whose content
coincides with the symmetric verb's (`GroupEventReading.underlyingReading`). The "I" reading of
embedded reciprocals (Higginbotham) needs a sub-event reading and a sole-role subject, so both
verb types lack it (`I_reading_iff_periphrastic`); the periphrastic sub-event reading is derived
from Heim, Lasnik and May's LF (`accumulation_of_eachOtherLF`).

The nine properties of the conclusion are each a literal of one of four affordances of the
locus, plural events (generalization (29)), stored outputs, the roles of two predicates, and
obligatory accusative reduction (`Affordance.Available`, `Property.Holds`); the concluding
cluster and the complementarity of the two clusters are theorems (`lexical_properties`,
`holds_syntactic_iff`). The case against an object-clitic analysis of *se* (section 3) is three
diagnostics on which the transitive grid and the reciprocalized grid diverge and the data side
with reciprocalization: Czech depictive case (`depictive_diagnostic`), comparative-ellipsis
remnants (`ellipsis_diagnostic`) and Kayne's causative causee (`causative_diagnostic`).
The count-adverbial contrast of (15) and (16) is modelled by five atomic mutual events with
inaccessible parts against five accumulation events with ten accessible directional parts
(`mutualEvent_not_subEventReading`, `accumulated_subEventReading`); the mutual events form a
symmetric verb in the sense of footnote 17 (`isSymmetricVerb_hitnashek`). The discontinuous
construction is the dyadic entry of footnote 43 (`IsDyadicSymmetricVerb`), whose subject bears
the complex role and whose comitative bears the empty [Ø-WITH] role. Its postulate gives the
subject and the comitative symmetric underlying content
(`IsDyadicSymmetricVerb.underlyingReading_of_discontinuous`), but it does not by itself make
*Dan kissed with Dina* entail *Dina kissed with Dan* (73) (`exists_discontinuous_not_comm`).

## Implementation notes

* Profiles are the Dowty substrate's `EntailmentProfile` over a transitive `RoleList`; the
  bundled complex role is the join of the subject's and the object's profiles, and a complex
  role is one with both Proto-Agent and Proto-Patient content.
* The affordances of a locus are the four parameters the paper's mechanisms turn on; the
  properties are derived from them and not recorded per formation. The exceptions the paper
  notes, Czech reciprocal event nominals (Hron) and English *kiss* and *hug* resisting
  the discontinuous construction (footnote 32), are recorded in the docstrings.
* The counting model takes events and individuals to be Landman's model on directional events
  and on the two participants (`GroupStructure.finsetModel`), with a group for each round of
  kissing and one for Dan and Rina; the participants' roles are read off the parity of the
  directional event.
* Footnote 17 takes the members of the pair to be singular individuals, and Landman's group
  formation is defined on sums of individuals, so its postulate is stated for individuals;
  without that, a "pair" with one member below the other would have the larger member as its
  sum.

## References

* [siloni-2012]
* [siloni-2008]
* [reinhart-siloni-2005]
* [landman-2000]
* [higginbotham-1980]
* [heim-lasnik-may-1991]
* [kayne-1975]
* [hron-2005]
-/

@[expose] public section

namespace Siloni2012

open Reciprocal ArgumentStructure Plurality

/-! ### Three-way reciprocal classification (section 2.4) -/

/-- The three classes of reciprocal constructions, namely the reciprocal anaphor in object position
(*each other*, *l'un l'autre*) with a subject bearing one θ-role, the reciprocal verb formed in the
lexicon by θ-role bundling (section 4.1), whose subject bears a complex [Agent-Theme] role, and the
reciprocal verb formed in the syntax by a clitic (section 4.2), whose subject bears two θ-roles via
parasitic assignment. -/
inductive Construction
  | periphrastic | lexicalVerb | syntacticVerb
  deriving DecidableEq

/-- The reciprocal-verb class determined by formation locus. -/
def Construction.ofFormation : Formation → Construction
  | .lexical => .lexicalVerb
  | .syntactic => .syntacticVerb

/-! ### The lex-syn architecture (sections 3.5 and 5 to 6) -/

/-- The four affordances of a locus of application, each carrying one of the paper's
mechanisms: plural events, which arise only upon syntactic merging (generalization (29)); stored
outputs, which may take frozen entries as input, drift, head idioms and feed lexical
nominalization while listing caps productivity (sections 5.3 and 6); the θ-roles of two distinct
predicates, as in ECM configurations (section 5.2); and the obligatory reduction of accusative
case whichever argument is suppressed ([reinhart-siloni-2005], section 5.1). -/
inductive Affordance
  | pluralEvents | storesOutputs | spansPredicates | reducesAccusative
  deriving DecidableEq, Fintype

/-- The affordances of a locus. The syntax has plural events and sees the roles of two predicates;
the lexicon stores its outputs and reduces accusative case. -/
def Affordance.Available : Affordance → Formation → Prop
  | .pluralEvents, f | .spansPredicates, f => f = .syntactic
  | .storesOutputs, f | .reducesAccusative, f => f = .lexical

instance (a : Affordance) (f : Formation) : Decidable (a.Available f) := by
  cases a <;> unfold Affordance.Available <;> infer_instance

/-- The locus where a construction's reciprocity is composed. Only lexical reciprocal verbs compose
it in the lexicon; periphrastic reciprocity is composed by the anaphor's plural operator in the
syntax (section 2.4). -/
def Construction.compositionLocus : Construction → Formation
  | .lexicalVerb => .lexical
  | .periphrastic | .syntacticVerb => .syntactic

/-- A construction allows the sub-event reading when plural events are available where its
reciprocity is composed (section 2.2, generalization (29)). -/
def Construction.AllowsSubEventReading (c : Construction) : Prop :=
  Affordance.pluralEvents.Available c.compositionLocus

instance (c : Construction) : Decidable c.AllowsSubEventReading :=
  inferInstanceAs (Decidable (Affordance.Available _ _))

theorem compositionLocus_ofFormation (f : Formation) :
    (Construction.ofFormation f).compositionLocus = f := by
  cases f <;> rfl

/-! ### Symmetric verbs and reciprocal readings (sections 2.2 and 4.1 to 4.2)

Neo-Davidsonian format after [landman-2000]: verbs are sets of events, θ-roles are functions
from events to individuals, and both domains are semilattices carrying the group operators.
Footnote 17 defines the symmetric verb by a meaning postulate relating it to its transitive
alternate: a constraint between two entries rather than a decomposition, which is why the
underlying events stay invisible. -/

section Events

variable {D E : Type*} {V : Set E} {ag th : E → D} {d₁ d₂ : D} {e : E}

/-- Two base-verb events realizing the two directions between `d₁` and `d₂`, the kernel shared
by (41b), (46b) and (47). -/
def CrossedPair (V : Set E) (ag th : E → D) (d₁ d₂ : D) (e₁ e₂ : E) : Prop :=
  e₁ ∈ V ∧ e₂ ∈ V ∧ ag e₁ = d₁ ∧ th e₁ = d₂ ∧ ag e₂ = d₂ ∧ th e₂ = d₁

theorem CrossedPair.symm {e₁ e₂ : E} (h : CrossedPair V ag th d₁ d₂ e₁ e₂) :
    CrossedPair V ag th d₂ d₁ e₂ e₁ := by
  obtain ⟨h₁, h₂, ha₁, ht₁, ha₂, ht₂⟩ := h
  exact ⟨h₂, h₁, ha₂, ht₂, ha₁, ht₁⟩

variable [SemilatticeSup E] [OrderBot E] {GE : GroupStructure E}

/-- The accumulation reading of a syntactic reciprocal (46b), on which the event is the plain sum of
the two directional sub-events. -/
def AccumulationReading (V : Set E) (ag th : E → D) (d₁ d₂ : D) (e : E) : Prop :=
  ∃ e₁ e₂, e = e₁ ⊔ e₂ ∧ CrossedPair V ag th d₁ d₂ e₁ e₂

/-- The singular-event reading of a syntactic reciprocal (47): `up` packs the sum of the
directional sub-events into an atomic group event. -/
def GroupEventReading (GE : GroupStructure E) (V : Set E) (ag th : E → D)
    (d₁ d₂ : D) (e : E) : Prop :=
  ∃ e₁ e₂, e = GE.up (e₁ ⊔ e₂) ∧ CrossedPair V ag th d₁ d₂ e₁ e₂

/-- The content of (41b), on which the event's members are the sum of two directional base
events. -/
def UnderlyingReading (GE : GroupStructure E) (V : Set E) (ag th : E → D)
    (d₁ d₂ : D) (e : E) : Prop :=
  ∃ e₁ e₂, GE.down e = e₁ ⊔ e₂ ∧ CrossedPair V ag th d₁ d₂ e₁ e₂

-- (41b)
theorem UnderlyingReading.symm (h : UnderlyingReading GE V ag th d₁ d₂ e) :
    UnderlyingReading GE V ag th d₂ d₁ e := by
  obtain ⟨e₁, e₂, hd, hc⟩ := h
  exact ⟨e₂, e₁, hd.trans (sup_comm e₁ e₂), hc.symm⟩

theorem underlyingReading_comm :
    UnderlyingReading GE V ag th d₁ d₂ e ↔ UnderlyingReading GE V ag th d₂ d₁ e :=
  ⟨.symm, .symm⟩

/-- The sub-event reading (section 2.2): the event decomposes into two proper parts realizing
the two directions. -/
def SubEventReading (V : Set E) (ag th : E → D) (d₁ d₂ : D) (e : E) : Prop :=
  ∃ e₁ e₂, e₁ < e ∧ e₂ < e ∧ e = e₁ ⊔ e₂ ∧ CrossedPair V ag th d₁ d₂ e₁ e₂

theorem SubEventReading.not_atom :
    SubEventReading V ag th d₁ d₂ e → ¬ IsAtom e := by
  rintro ⟨e₁, e₂, h₁, h₂, h₃, -⟩ ha
  by_cases hn : e₁ = ⊥
  · exact h₂.ne (by rw [h₃, hn, bot_sup_eq])
  · exact h₁.ne ((ha.le_iff_eq hn).1 h₁.le)

-- (46b)
theorem subEventReading_of_crossedPair {e₁ e₂ : E} (h₁ : ¬ e₂ ≤ e₁)
    (h₂ : ¬ e₁ ≤ e₂) (hc : CrossedPair V ag th d₁ d₂ e₁ e₂) :
    SubEventReading V ag th d₁ d₂ (e₁ ⊔ e₂) :=
  ⟨e₁, e₂, left_lt_sup.2 h₁, right_lt_sup.2 h₂, rfl, hc⟩

theorem GroupEventReading.atom (hV : V ⊆ GE.sums) (h : GroupEventReading GE V ag th d₁ d₂ e) :
    IsAtom e := by
  obtain ⟨_, _, rfl, hc⟩ := h
  exact GE.atom_up (GE.supClosed_sums (hV hc.1) (hV hc.2.1))

/-- The group-event reading of (47) has the underlying reading of the symmetric verb in (41b). -/
theorem GroupEventReading.underlyingReading (hV : V ⊆ GE.sums)
    (h : GroupEventReading GE V ag th d₁ d₂ e) : UnderlyingReading GE V ag th d₁ d₂ e := by
  obtain ⟨e₁, e₂, rfl, hc⟩ := h
  exact ⟨e₁, e₂, GE.down_up (GE.supClosed_sums (hV hc.1) (hV hc.2.1)), hc⟩

variable [SemilatticeSup D] [OrderBot D] {GD : GroupStructure D} {Vsym : Set E} {agTh : E → D}

/-- A symmetric verb over the transitive `V`, the SYM marking of reciprocal bundling (36) as
footnote 17 spells it out, is a set `Vsym` of singular events whose complex role `agTh` assigns
the group of two distinct individuals, under the meaning postulate that the members of such an
event are two `V` events with crossed Agent and Theme. -/
structure IsSymmetricVerb (GD : GroupStructure D) (GE : GroupStructure E) (V : Set E)
    (ag th : E → D) (Vsym : Set E) (agTh : E → D) : Prop where
  /-- Symmetric verbs denote singular events. -/
  atom : ∀ e ∈ Vsym, IsAtom e
  /-- The complex role assigns the group of two distinct individuals. -/
  exists_pair : ∀ e ∈ Vsym, ∃ d₁ d₂, d₁ ∈ GD.individuals ∧ d₂ ∈ GD.individuals ∧ d₁ ≠ d₂ ∧
    agTh e = GD.up (d₁ ⊔ d₂)
  /-- The meaning postulate: an event whose role is the group of two individuals has the
  underlying reading (41b) for them. -/
  underlyingReading : ∀ e ∈ Vsym, ∀ ⦃d₁ d₂⦄, d₁ ∈ GD.individuals → d₂ ∈ GD.individuals →
    agTh e = GD.up (d₁ ⊔ d₂) → UnderlyingReading GE V ag th d₁ d₂ e

namespace IsSymmetricVerb

/-- Each event of a symmetric verb has the underlying reading of two distinct participants, so (41a)
entails (41b). -/
theorem exists_underlyingReading (h : IsSymmetricVerb GD GE V ag th Vsym agTh) (he : e ∈ Vsym) :
    ∃ d₁ d₂, d₁ ≠ d₂ ∧ UnderlyingReading GE V ag th d₁ d₂ e := by
  obtain ⟨d₁, d₂, h₁, h₂, hne, hrole⟩ := h.exists_pair e he
  exact ⟨d₁, d₂, hne, h.underlyingReading e he h₁ h₂ hrole⟩

theorem not_subEventReading (h : IsSymmetricVerb GD GE V ag th Vsym agTh) (he : e ∈ Vsym)
    {V' : Set E} {ag' th' : E → D} {d₁' d₂' : D} : ¬ SubEventReading V' ag' th' d₁' d₂' e :=
  fun hs ↦ hs.not_atom (h.atom e he)

end IsSymmetricVerb

end Events

/-! ### Reciprocalization on argument structure (sections 4.1 to 4.2)

Reciprocalization eliminates the internal argument position and leaves the subject carrying
both profiles' entailments, a bundled complex role in the lexicon ((35) and (36)) and two
separately assigned roles in the syntax (43). On the Dowty substrate the profile content is the
join of `EntailmentProfile`s over a transitive `RoleList`, as the valency substrate's
`Voice.reciprocal` cumulates both core roles in the S of an intransitive construction. -/

section Reciprocalize

variable {r : RoleList} {o : EntailmentProfile}

/-- Reciprocalization (35) eliminates the internal position and bundles its profile onto the
subject; the bundle retains the thematic properties of both roles (`reciprocalize_dominates`). -/
def reciprocalize (r : RoleList) : RoleList where
  subjectProfile :=
    match r.objectProfile with
    | some o => r.subjectProfile ∪ o
    | none => r.subjectProfile

theorem reciprocalize_objectProfile (r : RoleList) :
    (reciprocalize r).objectProfile = none := rfl

theorem reciprocalize_subjectProfile (ho : r.objectProfile = some o) :
    (reciprocalize r).subjectProfile = r.subjectProfile ∪ o := by
  simp [reciprocalize, ho]

theorem reciprocalize_dominates (ho : r.objectProfile = some o) :
    r.subjectProfile.protoAgent ⊆ (reciprocalize r).subjectProfile.protoAgent ∧
      o.protoPatient ⊆ (reciprocalize r).subjectProfile.protoPatient := by
  rw [reciprocalize_subjectProfile ho]
  exact ⟨EntailmentProfile.protoAgent_mono Finset.subset_union_left,
    EntailmentProfile.protoPatient_mono Finset.subset_union_right⟩

theorem reciprocalize_isComplexRole (ho : r.objectProfile = some o)
    (ha : r.subjectProfile.protoAgent.Nonempty) (hp : o.protoPatient.Nonempty) :
    ((reciprocalize r).subjectProfile).IsComplexRole := by
  rw [reciprocalize_subjectProfile ho]
  exact EntailmentProfile.isComplexRole_union ha hp

end Reciprocalize

/-! ### Against an object-clitic analysis of *se* (section 3)

The rival analysis keeps the base transitive grid, with *se* realizing the internal argument;
reciprocalization instead removes the internal position and leaves the subject with both roles.
Three diagnostics decide, each a function from the verb's grid to an observable. Czech
depictives agree in case with the argument they are predicated of (17): with *se*, a depictive
construing with the Theme is nominative (18), so the Theme sits on the subject. The
comparative-ellipsis remnant construes with a case-marked argument position: transitives allow
subject and object readings (19a), *se*-verbs only the subject reading (19b), and an accusative
remnant is ungrammatical (20) because no accusative argument exists. And [kayne-1975]'s
causative generalization introduces the causee of a transitive with dative *à* and leaves an
intransitive's causee bare (25a) and (25b): *se*-verbs take the bare causee (25d), patterning
with intransitives, though a genuine object clitic patterns transitively (25c). The fourth
diagnostic, that derived subjects never reciprocalize (section 3.4, (26)), is
`Merger.eq_of_assigned_nil`. -/

section SeDiagnostics

variable {base : RoleList} {o : EntailmentProfile}

/-- [kayne-1975]'s causative generalization (section 3.3): under *faire*, the causee of an
object-taking predicate is introduced by dative *à*; an intransitive's causee stays bare. -/
def causeeCase (r : RoleList) : Case :=
  if r.objectProfile.isSome then .dat else .acc

/-- Keeping the transitive grid predicts a dative causee and reciprocalization a bare one, and
French decides for reciprocalization ((25a) against (25d)). -/
theorem causative_diagnostic (ho : base.objectProfile = some o) :
    causeeCase (reciprocalize base) = .acc ∧ causeeCase base = .dat :=
  ⟨rfl, by simp [causeeCase, ho]⟩

/-- The case of a depictive construing with the Theme (section 3.1), accusative if the internal role
sits on an object (17) and nominative if it sits on the subject. -/
def themeDepictiveCase (r : RoleList) : Case :=
  if r.objectProfile.isSome then .acc else .nom

/-- With *se* the theme-oriented depictive is nominative (18), and licitly so since the
reciprocalized subject bears the object's Proto-Patient entailments; the object-clitic grid predicts
accusative. -/
theorem depictive_diagnostic (ho : base.objectProfile = some o) (hp : o.protoPatient.Nonempty) :
    themeDepictiveCase (reciprocalize base) = .nom ∧
      (reciprocalize base).subjectProfile.protoPatient.Nonempty ∧
      themeDepictiveCase base = .acc := by
  refine ⟨rfl, ?_, by simp [themeDepictiveCase, ho]⟩
  rw [reciprocalize_subjectProfile ho]
  exact hp.mono (EntailmentProfile.protoPatient_mono Finset.subset_union_right)

/-- The transitive grid offers a comparative remnant two positions (19a) and the reciprocalized grid
one (19b), leaving no accusative remnant ((20) and (21); section 3.2). -/
theorem ellipsis_diagnostic (ho : base.objectProfile = some o) :
    (reciprocalize base).args.length = 1 ∧ base.args.length = 2 :=
  ⟨rfl, by simp [RoleList.args, ho]⟩

end SeDiagnostics

/-! ### Parasitic assignment (section 4.2, (43); the ECM derivation (63))

The syntactic operation forms no complex role: *se* reduces case (43a), the internal role is
retained on the verbal projection, and a retained role is assigned upon merger of another
θ-argument, a last-resort step (43b). Raising and passive subjects arrive by internal merge,
which assigns no role, so a retained role can never discharge on them: derived subjects never
reciprocalize ((45), section 3.4). In the ECM derivation (63), the embedded verb's unassigned
Agent survives the EPP-deficient TP and rides the matrix external merger, so that *Jean* ends
with both roles. -/

/-- Merger against the verbal projection's retained-role ledger ((43) and (63)): canonical
θ-merger discharges one role; *se*-marked parasitic merger discharges the merging role together
with every retained role (last resort); internal merge (movement) discharges nothing. -/
inductive Merger : (seMarked : Bool) → (before : List ThetaRole) →
    (assigned : List ThetaRole) → (after : List ThetaRole) → Prop
  | canonical (m : Bool) (θ : ThetaRole) (rest : List ThetaRole) : Merger m (θ :: rest) [θ] rest
  | parasitic (θ : ThetaRole) (retained : List ThetaRole) :
      retained ≠ [] → Merger true (θ :: retained) (θ :: retained) []
  | internalMerge (m : Bool) (pending : List ThetaRole) : Merger m pending [] pending

section Merger

variable {m : Bool} {before assigned after : List ThetaRole}

theorem Merger.length_le_one (h : Merger false before assigned after) :
    assigned.length ≤ 1 := by
  cases h <;> simp

-- (63)
theorem Merger.marked_of_two_roles (h : Merger m before assigned after)
    (h2 : 2 ≤ assigned.length) : m = true := by
  cases h <;> simp_all

-- (45)
theorem Merger.eq_of_assigned_nil (h : Merger m before [] after) : after = before := by
  cases h; rfl

-- (63c)
theorem ecm_parasitic : Merger true [.experiencer, .agent] [.experiencer, .agent] [] :=
  .parasitic _ _ (by simp)

end Merger

/-! ### The nine-property cluster (sections 2 to 7) -/

/-- The nine properties distinguishing lexical from syntactic reciprocal verbs, in the order of
the paper's concluding enumeration: (i) reciprocity involves a singular atomic event, so that
count adverbials yield mutual events rather than directional sub-events (sections 2.2 to 2.3);
(ii) the operation applies productively to transitive verbs (sections 3.5 and 5); (iii) ECM
reciprocal verbs exist, reciprocalization spanning a clause boundary (section 5.2); (iv) the
verb can be formed from a frozen entry without a transitive alternate (section 5.3); (v) it can
undergo semantic drift (section 5.3); (vi) it can head phrasal idioms unavailable to the
transitive alternate (section 5.3); (vii) it can retain an accusative argument when
reciprocalization suppresses the dative (section 5.1); (viii) it derives reciprocal event
nominals (section 6), with the exception of Czech, whose lexical nominalization ([hron-2005])
feeds syntactic reciprocalization because its clitic attaches to nouns; and (ix) it allows the
discontinuous construction of subject and comitative (section 7), a property of symmetric verbs
(section 7.5) with verb-level exceptions in both directions, English *kiss* and *hug* resisting
it (footnote 32) and listed entries in syntax-setting languages such as French *se battre*
allowing it (section 7.2). -/
inductive Property
  | singularEvent | productive | ecmReciprocals | frozenInput | semanticDrift | phrasalIdioms
  | retainsAccOnDativeSuppression | eventNominals | discontinuous
  deriving DecidableEq, Fintype

/-- A property holds of a formation as a literal of one affordance of its locus: the paper's
reduction of the nine properties to the locus of formation. -/
def Property.Holds : Property → Formation → Prop
  | .singularEvent, f | .discontinuous, f => ¬ Affordance.pluralEvents.Available f
  | .productive, f => ¬ Affordance.storesOutputs.Available f
  | .ecmReciprocals, f => Affordance.spansPredicates.Available f
  | .frozenInput, f | .semanticDrift, f | .phrasalIdioms, f | .eventNominals, f =>
      Affordance.storesOutputs.Available f
  | .retainsAccOnDativeSuppression, f => ¬ Affordance.reducesAccusative.Available f

instance (p : Property) (f : Formation) : Decidable (p.Holds f) := by
  cases p <;> unfold Property.Holds <;> infer_instance

theorem lexical_properties : Finset.univ.filter (Property.Holds · .lexical) =
    {.singularEvent, .frozenInput, .semanticDrift, .phrasalIdioms, .eventNominals,
      .discontinuous} := by
  decide

theorem holds_syntactic_iff (p : Property) : p.Holds .syntactic ↔ ¬ p.Holds .lexical := by
  cases p <;> decide

theorem holds_discontinuous_iff_singularEvent (f : Formation) :
    Property.discontinuous.Holds f ↔ Property.singularEvent.Holds f :=
  Iff.rfl

/-! ### The "I" reading (sections 2.1 and 4.3)

In *John and Paul said they defeated each other in the final* ([higginbotham-1980]), the "I"
reading, on which John said he defeated Paul and Paul said he defeated John, requires both that
the embedded verb allow the sub-event reading and that its subject bear exactly one θ-role
(section 4.3). The LF decomposition of the periphrastic side is `Studies/HeimLasnikMay1991`. -/

section IReading

variable {r : RoleList} {o : EntailmentProfile} {c : Construction}

/-- The subject's entailment profile over a transitive base. The periphrastic subject bears the base
subject role, while both verb types accumulate both profiles' entailments, as one bundled complex
role in the lexicon (36) or as two separately assigned roles in the syntax ((43), `Merger`). -/
def Construction.subjectProfile (r : RoleList) : Construction → EntailmentProfile
  | .periphrastic => r.subjectProfile
  | .lexicalVerb | .syntacticVerb => (reciprocalize r).subjectProfile

/-- The "I" reading over a transitive base (section 4.3), which requires the sub-event reading to be
available and the subject to bear a sole role, a profile that is not complex. -/
def Construction.AllowsIReading (r : RoleList) (c : Construction) : Prop :=
  c.AllowsSubEventReading ∧ ¬ (c.subjectProfile r).IsComplexRole

theorem subevents_necessary_for_I (h : ¬ c.AllowsSubEventReading) : ¬ c.AllowsIReading r :=
  fun hc ↦ h hc.1

theorem complex_role_blocks_I (h : (c.subjectProfile r).IsComplexRole) :
    ¬ c.AllowsIReading r :=
  fun hc ↦ hc.2 h

theorem periphrastic_allows_I (hs : ¬ r.subjectProfile.IsComplexRole) :
    Construction.periphrastic.AllowsIReading r :=
  ⟨rfl, hs⟩

theorem lexical_no_I_reading (r : RoleList) :
    ¬ (Construction.ofFormation .lexical).AllowsIReading r :=
  subevents_necessary_for_I (by decide)

theorem syntactic_no_I_reading (ho : r.objectProfile = some o)
    (ha : r.subjectProfile.protoAgent.Nonempty) (hp : o.protoPatient.Nonempty) :
    ¬ (Construction.ofFormation .syntactic).AllowsIReading r :=
  complex_role_blocks_I (reciprocalize_isComplexRole ho ha hp)

theorem no_I_reading_either_formation (f : Formation) (ho : r.objectProfile = some o)
    (ha : r.subjectProfile.protoAgent.Nonempty) (hp : o.protoPatient.Nonempty) :
    ¬ (Construction.ofFormation f).AllowsIReading r := by
  cases f
  exacts [lexical_no_I_reading r, syntactic_no_I_reading ho ha hp]

theorem I_reading_iff_periphrastic (hs : ¬ r.subjectProfile.IsComplexRole)
    (ho : r.objectProfile = some o) (ha : r.subjectProfile.protoAgent.Nonempty)
    (hp : o.protoPatient.Nonempty) : c.AllowsIReading r ↔ c = .periphrastic := by
  cases c
  · exact iff_of_true (periphrastic_allows_I hs) rfl
  · exact iff_of_false (subevents_necessary_for_I (by decide)) (by decide)
  · exact iff_of_false (complex_role_blocks_I (reciprocalize_isComplexRole ho ha hp)) (by decide)

theorem singular_event_no_subevents (f : Formation) (h : Property.singularEvent.Holds f) :
    ¬ (Construction.ofFormation f).AllowsSubEventReading := by
  rw [Construction.AllowsSubEventReading, compositionLocus_ofFormation]
  exact h

end IReading

/-! ### The periphrastic source of sub-events (section 2.1)

The sub-event reading of periphrastic reciprocals comes from the anaphor's plural operator: on
a two-membered antecedent, [heim-lasnik-may-1991]'s each-other LF delivers exactly the two
directional relations, which sum to the accumulation reading. -/

section Periphrastic

variable {D E : Type*} [SemilatticeSup E] [DecidableEq D] {V : Set E} {ag th : E → D}
  {d₁ d₂ : D}

theorem eachOtherLF_pair (R : D → D → Prop) (hne : d₁ ≠ d₂) :
    HeimLasnikMay1991.eachOtherLF {d₁, d₂} R ↔ R d₁ d₂ ∧ R d₂ d₁ := by
  rw [HeimLasnikMay1991.eachOtherLF_iff_strongReciprocity (by simp [Finset.card_pair hne]),
    strongReciprocity_pair, and_iff_right hne]

theorem accumulation_of_eachOtherLF (hne : d₁ ≠ d₂)
    (h : HeimLasnikMay1991.eachOtherLF {d₁, d₂} (fun a b ↦ ∃ e ∈ V, ag e = a ∧ th e = b)) :
    ∃ e, AccumulationReading V ag th d₁ d₂ e := by
  obtain ⟨⟨e₁, he₁, ha₁, ht₁⟩, e₂, he₂, ha₂, ht₂⟩ := (eachOtherLF_pair _ hne).mp h
  exact ⟨e₁ ⊔ e₂, e₁, e₂, rfl, he₁, he₂, ha₁, ht₁, ha₂, ht₂⟩

end Periphrastic

/-! ### Count adverbials: five mutual against ten directional events (section 2.2)

Five rounds of kissing between Dan and Rina yield ten directional events. The French
accumulation reading sums each round's two directional events: the five rounds
(`card_accumulated`) keep both directional events accessible as proper parts
(`directional_lt_accumulated`), so *s'embrassèrent cinq fois* can also count ten (16b). The
Hebrew symmetric verb forms a group atom from each sum instead: *hitnašku xameš pe'amim* counts
five mutual events (`card_mutualEvent`), each recovering its round's directional events as its
members (`mutualEvent_down`) though they are not parts of the counted event
(`mutualEvent_not_subEventReading`), which is also why *\*hitnašku al ha-mecax* 'kissed on the
forehead' fails (15d). -/

section Counting

/-- The two participants. -/
inductive Kisser
  | dan | rina
  deriving DecidableEq, Fintype

/-- The domain of individuals, finite sets of the participants and of their group. -/
abbrev Individual : Type := Finset (Kisser ⊕ {s : Finset Kisser // s.Nontrivial})

def individualGroups : GroupStructure Individual := GroupStructure.finsetModel Kisser

/-- Dan, a singular individual. -/
def dan : Individual := {.inl .dan}

/-- Rina, a singular individual. -/
def rina : Individual := {.inl .rina}

theorem atom_dan : IsAtom dan := (Finset.isAtom_singleton _)

theorem atom_rina : IsAtom rina :=
  (Finset.isAtom_singleton _)

theorem dan_ne_rina : dan ≠ rina := by decide

/-- The event domain, finite sets of directional kissings and of their groups. -/
abbrev KissEvent : Type := Finset (ℕ ⊕ {s : Finset ℕ // s.Nontrivial})

def kissGroups : GroupStructure KissEvent := GroupStructure.finsetModel ℕ

/-- The `i`-th directional kissing event. -/
def directional (i : ℕ) : KissEvent := {.inl i}

theorem directional_injective : Function.Injective directional :=
  fun _ _ h ↦ Sum.inl.inj (Finset.singleton_injective h)

/-- Round `j` kisses in both directions: Dan's is event `2j`, Rina's is event `2j + 1`. -/
def kiss : Set KissEvent := {e | ∃ i < 10, e = directional i}

/-- The even directional events, Dan's kissings of Rina. -/
def IsDansKissing (e : KissEvent) : Prop := ∃ j < 5, e = directional (2 * j)

instance : DecidablePred IsDansKissing := fun e ↦
  decidable_of_iff (∃ j ∈ Finset.range 5, e = directional (2 * j)) (by simp [IsDansKissing])

/-- The agent of a directional kissing, Dan for the even events. -/
def kissAg (e : KissEvent) : Individual := if IsDansKissing e then dan else rina

/-- The theme of a directional kissing, Rina for the even events. -/
def kissTh (e : KissEvent) : Individual := if IsDansKissing e then rina else dan

theorem crossedPair_round {j : ℕ} (hj : j < 5) :
    CrossedPair kiss kissAg kissTh dan rina (directional (2 * j)) (directional (2 * j + 1)) := by
  have hodd : ¬ IsDansKissing (directional (2 * j + 1)) := by
    rintro ⟨k, -, hk⟩
    have := directional_injective hk
    omega
  exact ⟨⟨2 * j, by omega, rfl⟩, ⟨2 * j + 1, by omega, rfl⟩,
    by rw [kissAg, ite_eq_left ⟨j, hj, rfl⟩], by rw [kissTh, ite_eq_left ⟨j, hj, rfl⟩],
    by rw [kissAg, ite_eq_right hodd], by rw [kissTh, ite_eq_right hodd]⟩

theorem directional_not_le {i k : ℕ} (h : i ≠ k) : ¬ directional i ≤ directional k :=
  fun hle ↦ h (Sum.inl.inj (Finset.singleton_subset_singleton.1 hle))

/-- The French accumulation event of round `j` is the plain sum (16). -/
def accumulated (j : Fin 5) : KissEvent := directional (2 * j) ⊔ directional (2 * j + 1)

theorem accumulated_injective : Function.Injective accumulated := by
  intro j j' h
  have hmem : directional (2 * j) ≤ accumulated j' := h ▸ (le_sup_left : _ ≤ accumulated j)
  simp only [accumulated, directional, Finset.singleton_subset_iff,
    Finset.mem_union, Finset.mem_singleton, Sum.inl.injEq] at hmem
  exact Fin.ext (by omega)

theorem accumulated_mem_sums (j : Fin 5) : accumulated j ∈ kissGroups.sums :=
  kissGroups.sup_mem_sums ⟨_, rfl⟩ ⟨_, rfl⟩

-- (16b)
theorem card_accumulated : (Finset.univ.image accumulated).card = 5 := by
  rw [Finset.card_image_of_injective _ accumulated_injective]
  simp

theorem card_directional : ((Finset.range 10).image directional).card = 10 := by
  rw [Finset.card_image_of_injective _ directional_injective]
  simp

/-- The accumulation event keeps the sub-event reading: both directional events are accessible
((16b)'s ten-count, (16c)'s modification). -/
theorem accumulated_subEventReading (j : Fin 5) :
    SubEventReading kiss kissAg kissTh dan rina (accumulated j) :=
  subEventReading_of_crossedPair (directional_not_le (by omega)) (directional_not_le (by omega))
    (crossedPair_round j.isLt)

theorem directional_lt_accumulated (j : Fin 5) :
    directional (2 * j) < accumulated j ∧ directional (2 * j + 1) < accumulated j :=
  ⟨left_lt_sup.mpr (directional_not_le (by omega)),
    right_lt_sup.mpr (directional_not_le (by omega))⟩

/-- The `j`-th mutual kissing event: the group of the round's two directional events, the Hebrew
*hitnašku* denotation. -/
def mutualEvent (j : Fin 5) : KissEvent := kissGroups.up (accumulated j)

theorem mutualEvent_injective : Function.Injective mutualEvent := fun _ _ h ↦
  accumulated_injective (kissGroups.injOn_up (accumulated_mem_sums _) (accumulated_mem_sums _) h)

-- (15)
theorem card_mutualEvent : (Finset.univ.image mutualEvent).card = 5 := by
  rw [Finset.card_image_of_injective _ mutualEvent_injective]
  simp

theorem mutualEvent_down (j : Fin 5) :
    kissGroups.down (mutualEvent j) = directional (2 * j) ⊔ directional (2 * j + 1) :=
  kissGroups.down_up (accumulated_mem_sums j)

-- (41b)
theorem underlyingReading_mutualEvent (j : Fin 5) :
    UnderlyingReading kissGroups kiss kissAg kissTh dan rina (mutualEvent j) :=
  ⟨_, _, mutualEvent_down j, crossedPair_round j.isLt⟩

/-- *Hitnašek* 'kissREC' in the model, the five mutual events. -/
def hitnashek : Set KissEvent := Set.range mutualEvent

/-- The complex role of the mutual events, the group of Dan and Rina. -/
def kissAgTh (_ : KissEvent) : Individual := individualGroups.up (dan ⊔ rina)

/-- The model makes *hitnašek* a symmetric verb over *nišek* 'kiss' in the sense of footnote 17 and
(41b). -/
theorem isSymmetricVerb_hitnashek :
    IsSymmetricVerb individualGroups kissGroups kiss kissAg kissTh hitnashek kissAgTh where
  atom := by
    rintro _ ⟨j, rfl⟩
    exact kissGroups.atom_up (accumulated_mem_sums j)
  exists_pair _ _ := ⟨dan, rina, ⟨_, rfl⟩, ⟨_, rfl⟩, dan_ne_rina, rfl⟩
  underlyingReading := by
    rintro _ ⟨j, rfl⟩ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hrole
    have h := individualGroups.injOn_up (individualGroups.sup_mem_sums ⟨_, rfl⟩ ⟨_, rfl⟩)
      (individualGroups.sup_mem_sums ⟨_, rfl⟩ ⟨_, rfl⟩) hrole
    rcases a <;> rcases b
    · exact absurd h (by decide)
    · exact underlyingReading_mutualEvent j
    · exact (underlyingReading_mutualEvent j).symm
    · exact absurd h (by decide)

/-- Yet the mutual event has no accessible parts: the count adverbial and locative modification
see one atomic event per round ((15a) and (15d)). -/
theorem mutualEvent_not_subEventReading (j : Fin 5) :
    ¬ SubEventReading kiss kissAg kissTh dan rina (mutualEvent j) :=
  isSymmetricVerb_hitnashek.not_subEventReading ⟨j, rfl⟩

end Counting

/-! ### The discontinuous construction: dyadic symmetric verbs (sections 7.4 to 7.5)

The discontinuous phrase is an argument (section 7.4), so a lexical reciprocal verb has two
realizations (100): monadic, with the pair-group subject, and dyadic, whose subject bears the
complex [Agent-Theme] role and whose comitative bears the thematically empty [Ø-WITH] role,
under a meaning postulate of the same shape as footnote 17's (footnote 43). The comitative is an
Agent only of an underlying event, which is why it fails Agenthood diagnostics while the subject
passes them. Syntactic reciprocal verbs have no listed symmetric entry to realize dyadically,
which is why drifted *se battre* 'fight' allows discontinuity in syntax-set French (section 7.2)
while English *kiss* and *hug* resist it lexically (footnote 32). -/

section Dyadic

variable {D E : Type*} [SemilatticeSup E] [OrderBot E] {GE : GroupStructure E} {V Vsym : Set E}
  {ag th agTh obl : E → D} {d₁ d₂ : D} {e : E}

/-- A dyadic symmetric verb over the transitive `V` (footnote 43) is a set `Vsym` of singular
events with the [Agent-Theme] role `agTh` for the subject and the [Ø-WITH] role `obl` for the
comitative, under the meaning postulate that the members of each event are two `V` events whose
Agent and Theme are the subject and the comitative, crossed. -/
structure IsDyadicSymmetricVerb (GE : GroupStructure E) (V : Set E) (ag th : E → D)
    (Vsym : Set E) (agTh obl : E → D) : Prop where
  /-- Dyadic symmetric verbs denote singular events. -/
  atom : ∀ e ∈ Vsym, IsAtom e
  /-- The meaning postulate, (101) entailing (102). -/
  underlyingReading : ∀ e ∈ Vsym, UnderlyingReading GE V ag th (agTh e) (obl e) e

/-- The discontinuous sentence (101), *Dan kissed with Dina*, says that some event of the
dyadic entry has the subject as its [Agent-Theme] and the comitative as its [Ø-WITH]. -/
def Discontinuous (Vsym : Set E) (agTh obl : E → D) (d₁ d₂ : D) : Prop :=
  ∃ e ∈ Vsym, agTh e = d₁ ∧ obl e = d₂

namespace IsDyadicSymmetricVerb

/-- The discontinuous construction entails reciprocity between subject and comitative, since (101)
entails the symmetric (102) (section 7.1). -/
theorem underlyingReading_of_discontinuous (h : IsDyadicSymmetricVerb GE V ag th Vsym agTh obl)
    (hd : Discontinuous Vsym agTh obl d₁ d₂) :
    ∃ e, UnderlyingReading GE V ag th d₁ d₂ e ∧ UnderlyingReading GE V ag th d₂ d₁ e := by
  obtain ⟨e, he, rfl, rfl⟩ := hd
  exact ⟨e, h.underlyingReading e he, (h.underlyingReading e he).symm⟩

theorem not_subEventReading (h : IsDyadicSymmetricVerb GE V ag th Vsym agTh obl) (he : e ∈ Vsym)
    {V' : Set E} {ag' th' : E → D} {d₁' d₂' : D} : ¬ SubEventReading V' ag' th' d₁' d₂' e :=
  fun hs ↦ hs.not_atom (h.atom e he)

end IsDyadicSymmetricVerb

/-- The postulate alone does not make (73a) entail (73b), so the infelicity of (73c) needs more than
the postulate, which entails (102) (footnote 43; section 7.5). -/
theorem exists_discontinuous_not_comm :
    ∃ (Vsym : Set KissEvent) (agTh obl : KissEvent → Individual),
      IsDyadicSymmetricVerb kissGroups kiss kissAg kissTh Vsym agTh obl ∧
        Discontinuous Vsym agTh obl dan rina ∧ ¬ Discontinuous Vsym agTh obl rina dan := by
  refine ⟨{mutualEvent 0}, fun _ ↦ dan, fun _ ↦ rina, ⟨?_, ?_⟩, ⟨_, rfl, rfl, rfl⟩, ?_⟩
  · rintro _ rfl
    exact kissGroups.atom_up (accumulated_mem_sums 0)
  · rintro _ rfl
    exact underlyingReading_mutualEvent 0
  · rintro ⟨_, -, h, -⟩
    exact dan_ne_rina h

end Dyadic

/-! ### The language sample (sections 2.4, 5 and 7) -/

/-- The paper's language sample; the abstract announces ten languages and eleven are named with
data. -/
inductive Language
  | hebrew | russian | hungarian | english
  | french | italian | spanish | czech | romanian | serboCroatian | bulgarian
  deriving DecidableEq, Fintype

/-- The locus at which a language forms its reciprocal verbs (section 2.4), the lexicon in Hebrew,
Russian, Hungarian and English and the syntax in the Romance languages, Czech, Serbo-Croatian and
Bulgarian. English's reciprocal verbs (intransitive *kiss*, *meet*, *collide*) are lexicon-formed
though the language's primary strategy is periphrastic, and footnote 32 notes that *kiss* and
*hug* nonetheless resist the discontinuous construction. -/
def Language.formation : Language → Formation
  | .hebrew | .russian | .hungarian | .english => .lexical
  | .french | .italian | .spanish | .czech | .romanian | .serboCroatian | .bulgarian => .syntactic

end Siloni2012
