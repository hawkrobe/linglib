module

public import Linglib.Semantics.Presupposition.Strengthening
public import Linglib.Semantics.Reference.Context.Participants
public import Linglib.Semantics.Reference.Gender
public import Linglib.Semantics.Plurality.NumberFeatures
public import Linglib.Syntax.Feature.Person.Decomposition
public import Linglib.Syntax.Feature.Person.Deixis
public import Linglib.Syntax.Feature.Gender.Bivalent

/-!
# The domains of φ-features

A φ-feature denotes a partial identity function on entities, so it is given by its domain, a set
of entities, and a bundle of features is defined on the intersection of its features' domains.
We define the domains of the person, number and gender features and of their bundles, and
compute what a value presupposes once it competes with the others under Maximize Presupposition.

At a context of utterance, [speaker] is defined of the referents including the agent, [addressee]
of those including the addressee, and [participant] of those including either. A bundle is defined
of the referents whose participants bear each of its features, the referents whose own bundle
includes it. The first person is the bundle of [participant] and [speaker], the second is
[participant] alone and the third is empty, so the three domains are nested, and strengthening a
person against the other two leaves the referents whose participants the person covers. A sum
of referents of two persons is then in the strengthened domain of the larger one, so that a
coordination of a first person with anything is first person. With all
three features, the bundle of the exclusive first person and that of the second person are not
nested, and neither are their domains.

The singular is defined of the atoms and every other number of everything, so the strengthened
plural is defined of the non-atoms. Given the gender of individuals, [feminine] is defined of the
referents with no male part and [neuter] of those with no gendered part. The masculine restricts
nothing, and strengthening leaves it the referents with a male part, the feminine those whose
gendered parts are all female, and the neuter the rest. A coordination with a masculine conjunct
is then masculine, and one of a feminine with a neuter conjunct feminine.

## Main definitions

* `Person.Features.dom`: the domain of a bundle of person features at a context.
* `Person.dom`, `Number.dom`, `Gender.dom`: the domain of an optional value.
* `Person.alts`, `Number.alts`, `Gender.alts`: the values a value competes with.

## Main results

* `Person.Features.dom_eq_preimage_lowerPolar`: a bundle's domain is the pullback, along the
  participants of a referent, of the participant sets that bear each of its features.
* `Person.Features.strengthen_dom`: among all bundles, a bundle is strengthened to the referents
  whose bundle it is.
* `Person.strengthen_dom`: a person is strengthened to the referents whose participants it covers.
* `Person.sup_mem_strengthen_dom`: the sum of referents of two persons lies in the strengthened
  domain of the larger person.
* `Person.dom_subset_or_subset`: the domains of two persons are nested.
* `Person.Features.not_dom_subset_dom`: the domains of the exclusive first person and of the
  second person, as bundles of all three features, are not nested.
* `Number.strengthen_plural`: the plural is strengthened to the non-atoms.
* `Gender.strengthen_masculine`, `Gender.strengthen_feminine`: the masculine is strengthened to
  the referents with a male part, and the feminine to those whose gendered parts are all female.
* `Gender.sup_mem_strengthen_masculine`, `Gender.sup_mem_strengthen_feminine`: the gender of a
  coordination.

## Implementation notes

An absent feature, and a value without a bundle, the impersonal person, the numbers beyond the
dual and the non-sex-based genders, denote the whole domain; the semantically unmarked values,
third person, plural and masculine, are the empty bundles, whose unrestricted domain Wang finds
recruited by honorification. A referent with no gendered part lies in all three gender domains.
The gender of individuals is an argument and not a class on the entity type, so that it may
differ from one context to another. Person features presuppose that a referent has a part, and
gender features that it lacks one, so a gender domain bounds the genders of a referent from above
and the strengthened masculine holds two sets of genders, the male alone and both.

The person entries take the agent and the addressee as parts of the referent where Sauerland has
them overlap it; the two coincide for an atomic agent and addressee. A person of the standard
tripartition is the bundle of [participant] and [speaker], which does not see clusivity; the
inclusive is the bundle of all three features. A person is strengthened to its referents only
where it has one: the first person always has, and the second has exactly when the agent is not
part of the addressee, since otherwise its domain is that of the first.

Sauerland's singular is defined of the individuals with no atom as a proper part, which admits
masses; the singular here is defined of the atoms. Number is read at the positive values of a
bundle alone, so the plural, `[−atomic, −minimal]`, restricts nothing, where Harbour's region
operators read the same bundle as excluding atoms. Strengthening recovers those regions for the
singular and the plural but not for the dual, whose region is `[+minimal]` of `[−atomic]`, a
value this reading lacks, so the dual restricts nothing. This is Martí's undergeneration argument
against inclusive-only plurals.

## References

* [sauerland-2003]
* [sauerland-2008b]
* [wang-r-2023]
* [harbour-2014]
* [marti-2020a]
* [schlenker-2012]
-/

@[expose] public section

/-! ### Person features -/

namespace Person

open Presupposition

variable {W E P T : Type*} [PartialOrder E] (c : SpeechAct.Context W E P T) {x : E}

/-- At a context of utterance, a person feature is defined of the referents including the holder
of a role it is about: [speaker] of those including the agent, [addressee] of those including the
addressee, and [participant] of those including either. -/
def Feature.dom (f : Feature) : Set E := ⋃ r ∈ f.roles, Set.Ici (c.holder r)

@[simp] theorem Feature.mem_dom_speaker : x ∈ Feature.dom c .speaker ↔ c.agent ≤ x := by
  simp [Feature.dom]

@[simp] theorem Feature.mem_dom_addressee : x ∈ Feature.dom c .addressee ↔ c.addressee ≤ x := by
  simp [Feature.dom]

@[simp] theorem Feature.mem_dom_participant :
    x ∈ Feature.dom c .participant ↔ c.agent ≤ x ∨ c.addressee ≤ x := by
  simp [Feature.dom, SpeechAct.Role.exists_role]

/-- A person feature's domain holds the referents whose participants bear the feature. -/
theorem Feature.mem_dom_iff (f : Feature) : x ∈ Feature.dom c f ↔ Bears (c.participants x) f := by
  simp only [Feature.dom, Set.mem_iUnion₂, Set.mem_Ici, Bears, Finset.not_disjoint_iff,
    SpeechAct.Context.mem_participants, exists_prop, and_comm]

/-- A feature is defined of fewer referents than the features it depends on. -/
theorem Feature.dom_anti : Antitone (Feature.dom c : Feature → Set E) := fun _ _ h _ hx ↦
  (Feature.mem_dom_iff c _).2 (Feature.le_iff_forall_bears.1 h _ ((Feature.mem_dom_iff c _).1 hx))

/-- The referents whose participants have the plus value of a person feature are those the
feature is defined of, so a demonstrative with the value is anchored on the domain a pronoun with
the feature presupposes. -/
theorem ValuedFeature.preimage_participants_plus (f : Feature) :
    c.participants ⁻¹' ↑(⟨f, .plus⟩ : ValuedFeature).participantSets = Feature.dom c f := by
  ext x; simp [ValuedFeature.Holds, Feature.mem_dom_iff]

/-- The referents whose participants have the minus value of a person feature are those the
feature is not defined of. -/
theorem ValuedFeature.preimage_participants_minus (f : Feature) :
    c.participants ⁻¹' ↑(⟨f, .minus⟩ : ValuedFeature).participantSets = (Feature.dom c f)ᶜ := by
  ext x; simp [ValuedFeature.Holds, Feature.mem_dom_iff]

/-! ### Bundles of person features -/

/-- A bundle of person features is defined of the referents each of its features is defined
of. -/
def Features.dom (F : Features) : Set E := F.inf (Feature.dom c)

variable {F G : Features}

theorem Features.mem_dom : x ∈ Features.dom c F ↔ ∀ f ∈ F, Bears (c.participants x) f := by
  simp [Features.dom, Finset.inf_set_eq_iInter, Feature.mem_dom_iff]

@[simp] theorem Features.dom_empty : Features.dom c ∅ = (Set.univ : Set E) := rfl

/-- A bundle is defined of the referents whose own bundle includes it. -/
theorem Features.dom_eq_preimage_Ici (F : Features) :
    Features.dom c F = (fun x ↦ bundle Finset.univ (c.participants x)) ⁻¹' Set.Ici F := by
  ext x; simp [Features.mem_dom, Finset.subset_iff]

/-- A bundle's domain holds the referents whose participants bear each of its features. -/
theorem Features.dom_eq_preimage_lowerPolar (F : Features) :
    Features.dom c F = c.participants ⁻¹' lowerPolar Bears ↑F := by
  ext x; simp [Features.mem_dom, mem_lowerPolar_iff]

/-- A more specified bundle is defined of fewer referents. -/
theorem Features.dom_anti : Antitone (Features.dom c : Features → Set E) :=
  fun _ _ h ↦ Finset.inf_mono h

/-- Among all bundles, a bundle some referent has is strengthened to the referents that have
exactly it. -/
theorem Features.strengthen_dom (h : ∃ y, bundle Finset.univ (c.participants y) = F) :
    strengthen (fun _ ↦ Set.univ) (Features.dom c) F =
      {x | bundle Finset.univ (c.participants x) = F} := by
  rw [funext (Features.dom_eq_preimage_Ici c)]
  exact strengthen_preimage_Ici (β := id) h fun w _ ↦ ⟨_, trivial, rfl⟩

/-- Where the agent and the addressee are not part of one another, the domains of the exclusive
first person and of the second person are not nested. -/
theorem Features.not_dom_subset_dom (h₁ : ¬ c.agent ≤ c.addressee) (h₂ : ¬ c.addressee ≤ c.agent) :
    ¬ Features.dom c {.participant, .speaker} ⊆ Features.dom c {.participant, .addressee} ∧
      ¬ Features.dom c {.participant, .addressee} ⊆ Features.dom c {.participant, .speaker} := by
  refine ⟨fun h ↦ h₂ ?_, fun h ↦ h₁ ?_⟩
  · simpa [Features.dom] using h (a := c.agent) (by simp [Features.dom])
  · simpa [Features.dom] using h (a := c.addressee) (by simp [Features.dom])

/-! ### The three persons -/

/-- At a context of utterance, the first person is defined of the referents including the agent
and the second of those including the agent or the addressee; the third person, an absent value
and the impersonal restrict nothing. -/
def dom (p : Option Person) : Set E :=
  p.elim Set.univ fun p ↦ Features.dom c (p.toFeatures {.participant, .speaker})

@[simp] theorem dom_none : dom c none = Set.univ := rfl

@[simp] theorem mem_dom_first : x ∈ dom c (some .first) ↔ c.agent ≤ x := by
  simp [dom, Features.dom, or_and_right]

@[simp] theorem mem_dom_second : x ∈ dom c (some .second) ↔ c.agent ≤ x ∨ c.addressee ≤ x := by
  simp [dom, Features.dom]

@[simp] theorem dom_third : dom c (some .third) = Set.univ := by
  simp [dom]

/-- A person higher in the order of resolution is defined of fewer referents. -/
theorem dom_anti {p q : Person} (h : p ≤ q) : dom c (some q) ⊆ dom c (some p) :=
  Features.dom_anti c (toFeatures_subset_toFeatures_iff.2 h)

/-- The domains of two persons are nested. -/
theorem dom_subset_or_subset (p q : Person) :
    dom c (some p) ⊆ dom c (some q) ∨ dom c (some q) ⊆ dom c (some p) :=
  (le_total q p).imp (dom_anti c) (dom_anti c)

/-- A referent is of a person exactly when the features of [participant] and [speaker] defined of
it are that person's. -/
theorem participants_mem_participantSets_iff {p : Person} :
    c.participants x ∈ p.participantSets ↔ ∀ f ∈ ({.participant, .speaker} : Features),
      (x ∈ Feature.dom c f ↔ f ∈ p.toFeatures {.participant, .speaker}) := by
  rw [mem_participantSets_iff, Finset.ext_iff]
  refine forall_congr' fun f ↦ ?_
  simp only [mem_bundle, Feature.mem_dom_iff]
  by_cases hf : f ∈ ({.participant, .speaker} : Features)
  · simp [hf, mem_toFeatures]
  · simp [hf, mem_toFeatures]

/-- The first person's participant sets are those of the referents including the agent. -/
theorem participants_mem_participantSets_first :
    c.participants x ∈ Person.first.participantSets ↔ c.agent ≤ x := by
  by_cases h : c.agent ≤ x <;> by_cases h' : c.addressee ≤ x <;>
    simp [mem_participantSets_iff_eq_ofParticipants, ofParticipants, h, h']

/-- The second person's participant sets are those of the referents including the addressee and
not the agent. -/
theorem participants_mem_participantSets_second :
    c.participants x ∈ Person.second.participantSets ↔ c.addressee ≤ x ∧ ¬ c.agent ≤ x := by
  by_cases h : c.agent ≤ x <;> by_cases h' : c.addressee ≤ x <;>
    simp [mem_participantSets_iff_eq_ofParticipants, ofParticipants, h, h']

/-- The third person's participant sets are those of the referents including neither the agent
nor the addressee. -/
theorem participants_mem_participantSets_third :
    c.participants x ∈ Person.third.participantSets ↔ ¬ c.agent ≤ x ∧ ¬ c.addressee ≤ x := by
  by_cases h : c.agent ≤ x <;> by_cases h' : c.addressee ≤ x <;>
    simp [mem_participantSets_iff_eq_ofParticipants, ofParticipants, h, h']

/-- Some referent is of the second person exactly when the agent is not part of the addressee. -/
theorem exists_participants_mem_participantSets_second :
    (∃ y, c.participants y ∈ Person.second.participantSets) ↔ ¬ c.agent ≤ c.addressee := by
  simp only [participants_mem_participantSets_second]
  exact ⟨fun ⟨_, hy, hn⟩ h ↦ hn (h.trans hy), fun h ↦ ⟨_, le_rfl, h⟩⟩

/-- The alternatives of a person under Maximize Presupposition: a value competes with every
person, and an absent value with nothing. -/
def alts : Option Person → Set (Option Person)
  | none => ∅
  | some _ => Set.range some

/-- Strengthened against the other persons, a person some referent is of is defined of exactly
the referents whose participants it covers. -/
theorem strengthen_dom {p : Person} (h : ∃ y, c.participants y ∈ p.participantSets) :
    strengthen alts (dom c) (some p) = c.participants ⁻¹' ↑p.participantSets := by
  have hdom : dom c = fun q : Option Person ↦
      (fun x ↦ bundle {.participant, .speaker} (c.participants x)) ⁻¹'
        Set.Ici (q.elim ∅ (toFeatures {.participant, .speaker})) := by
    funext q
    rcases q with _ | q
    · ext; simp
    · ext x
      simp only [dom, Option.elim_some, Features.mem_dom, Set.mem_preimage, Set.mem_Ici,
        Finset.subset_iff, mem_bundle]
      exact forall₂_congr fun f hf ↦ (and_iff_right (mem_toFeatures.1 hf).1).symm
  obtain ⟨y, hy⟩ := h
  have hF : Feature.addressee ∉ ({.participant, .speaker} : Features) := by decide
  have halt (w : E) : ∃ ψ ∈ alts (some p),
      ψ.elim ∅ (toFeatures {.participant, .speaker}) =
        bundle {.participant, .speaker} (c.participants w) :=
    ⟨some (ofParticipants (c.participants w)), Set.mem_range_self _,
      toFeatures_ofParticipants hF _⟩
  rw [hdom, strengthen_preimage_Ici (φ := some p) ⟨y, (mem_participantSets_iff _).1 hy⟩
    fun w _ ↦ halt w]
  ext x
  simp [mem_participantSets_iff]

/-! ### The person of a sum -/

section Sup

variable {W E P T : Type*} [SemilatticeSup E] (c : SpeechAct.Context W E P T) {x y : E}
  {p q : Person} (h : ∀ r ⦃x y⦄, c.holder r ≤ x ⊔ y → c.holder r ≤ x ∨ c.holder r ≤ y)

include h

/-- Where each role's holder is part of a sum only by being part of a summand, the sum of a
referent of one person and a referent of another is of the larger of the two persons. -/
theorem participants_sup_mem_participantSets (hx : c.participants x ∈ p.participantSets)
    (hy : c.participants y ∈ q.participantSets) :
    c.participants (x ⊔ y) ∈ (p ⊔ q).participantSets :=
  participantSets_sups_subset p q <|
    c.participants_sup_iff.2 h x y ▸ Finset.mem_sups.2 ⟨_, hx, _, hy, rfl⟩

/-- A coordination takes the person of resolution: the sum of a referent of one person and a
referent of another lies in the strengthened domain of the larger of the two persons. -/
theorem sup_mem_strengthen_dom (hx : c.participants x ∈ p.participantSets)
    (hy : c.participants y ∈ q.participantSets) :
    x ⊔ y ∈ strengthen alts (dom c) (some (p ⊔ q)) := by
  have hxy := participants_sup_mem_participantSets c h hx hy
  rw [strengthen_dom c ⟨_, hxy⟩]
  exact hxy

end Sup

end Person

/-! ### Number -/

namespace Number

open Presupposition

variable {E : Type*} [PartialOrder E] [OrderBot E] (x : E)

/-- `[+atomic]` is defined of the atoms, the `[+atomic]` region of the whole domain, and
`[+minimal]`, whose dual region needs `[−atomic]`, and `[+additive]`, of everything. -/
def Feature.dom : Feature → Set E
  | .atomic => Feature.restrict .atomic true Set.univ
  | .minimal | .additive => Set.univ

/-- A bundle is defined where its positive values are. -/
def Bundle.dom (b : Bundle) : Set E := (b.filter (·.2)).inf (Feature.dom ·.1)

@[simp] theorem Bundle.dom_empty : Bundle.dom (E := E) ∅ = Set.univ := rfl

/-- A bundle's region lies in its domain: `dom` is the inclusive reading of what `Bundle.exact`
reads exclusively. -/
theorem Bundle.exact_subset_dom (b : Bundle) {x : E} (h : x ∈ b.exact Set.univ) :
    x ∈ Bundle.dom b := by
  refine Set.singleton_subset_iff.1 (Finset.le_inf fun v hv ↦ Set.singleton_subset_iff.2 ?_)
  obtain ⟨hvb, hv2⟩ := Finset.mem_filter.1 hv
  obtain ⟨f, _ | _⟩ := v
  · cases hv2
  · cases f
    · exact ⟨trivial, Bundle.atom_of_exact hvb h⟩
    · trivial
    · trivial

/-- The singular is defined of the atoms; any other value, and an absent one, restricts
nothing. -/
def dom : Option Number → Set E
  | some .singular => {x | IsAtom x}
  | _ => Set.univ

@[simp] theorem dom_none : dom (E := E) none = Set.univ := rfl

@[simp] theorem mem_dom_singular : x ∈ dom (E := E) (some .singular) ↔ IsAtom x := Iff.rfl

@[simp] theorem dom_dual : dom (E := E) (some .dual) = Set.univ := rfl

@[simp] theorem dom_plural : dom (E := E) (some .plural) = Set.univ := rfl

/-- Of the features only `[+atomic]` restricts, so a bundle is defined where the singular is if
it carries `[+atomic]` and everywhere otherwise. -/
theorem Bundle.dom_eq (b : Bundle) :
    Bundle.dom (E := E) b =
      if (.atomic, true) ∈ b then Number.dom (some .singular) else Set.univ := by
  ext x
  simp only [Bundle.dom, Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter,
    Finset.mem_filter, and_imp, Prod.forall]
  split_ifs with h
  · refine ⟨fun H ↦ ?_, fun hx f v _ hv ↦ ?_⟩
    · simpa [Feature.dom] using H .atomic true h rfl
    · subst hv
      cases f <;> simp_all [Feature.dom]
  · refine iff_of_true (fun f v hf hv ↦ ?_) trivial
    subst hv
    cases f <;> simp_all [Feature.dom]

/-- Only the singular restricts. -/
theorem dom_eq_univ_of_ne_singular {n : Option Number} (h : n ≠ some .singular) :
    dom (E := E) n = Set.univ := by
  rcases n with _ | n
  · rfl
  · cases n <;> first | exact absurd rfl h | rfl

/-- The alternatives of a number value under Maximize Presupposition: a value competes with the
singular and the plural, and an absent value, which carries no number, with nothing. -/
def alts : Option Number → Set (Option Number)
  | none => ∅
  | some _ => {some .singular, some .plural}

variable {y : E}

theorem dom_singular_ssubset_dom_plural (hy : ¬ IsAtom y) :
    dom (E := E) (some .singular) ⊂ dom (some .plural) := by
  rw [dom_plural]
  exact ⟨Set.subset_univ _, fun h ↦ hy ((mem_dom_singular y).1 (h (Set.mem_univ y)))⟩

/-- The singular's strengthening is the `[+atomic]` region. -/
theorem strengthen_singular :
    strengthen alts dom (some .singular) = Feature.restrict .atomic true (Set.univ : Set E) := by
  rw [strengthen_eq_self]
  · ext x
    simp
  · rintro ψ hψ hss
    rcases hψ with rfl | rfl
    · exact hss.ne rfl
    · exact hss.not_subset fun x _ ↦ by rw [dom_plural]; trivial

/-- Strengthened against the singular, the plural's unrestricted domain is the `[−atomic]` region:
the inclusive reading of the bundle recovers the exclusive one. -/
theorem strengthen_plural (hy : ¬ IsAtom y) :
    strengthen alts dom (some .plural) = Feature.restrict .atomic false (Set.univ : Set E) := by
  rw [strengthen_eq_sdiff (ψ := some .singular) (Set.mem_insert _ _)
    (dom_singular_ssubset_dom_plural hy)]
  · ext x
    simp [mem_dom_singular]
  · rintro χ (rfl | rfl) hss
    · exact le_rfl
    · exact absurd rfl hss.ne

end Number

/-! ### Gender -/

namespace Gender

open Presupposition ReferentGender

section PartialOrder

variable {E : Type*} [PartialOrder E] (gender : E → Option ReferentGender) {x y : E}

/-- Over individuals with a gender and their sums, [feminine] is defined of the referents with no
male part and [neuter] of those with no gendered part. -/
def Feature.dom : Feature → Set E
  | .feminine => {x | .male ∉ ofParts gender x}
  | .neuter => {x | ofParts gender x = ∅}

/-- [neuter], which depends on [feminine], is defined of fewer referents. -/
theorem Feature.dom_anti : Antitone (Feature.dom gender)
  | .feminine, .feminine, _ | .neuter, .neuter, _ => subset_rfl
  | .feminine, .neuter, _ => fun _ (hx : ofParts gender _ = ∅) ↦ by simp [Feature.dom, hx]
  | .neuter, .feminine, h => absurd h (by decide)

/-- The feminine is defined of the referents with no male part and the neuter of those with no
gendered part; the masculine, an absent value and the common gender restrict nothing. -/
def dom (g : Option UD.Gender) : Set E :=
  (g.bind Features.ofUD).elim Set.univ (·.inf (Feature.dom gender))

@[simp] theorem dom_none : dom gender none = Set.univ := rfl

@[simp] theorem dom_masculine : dom gender (some .Masc) = Set.univ := by
  simp [dom, Features.ofUD, Features.masculine]

variable {gender}

@[simp] theorem mem_dom_feminine : x ∈ dom gender (some .Fem) ↔ .male ∉ ofParts gender x := by
  simp [dom, Features.ofUD, Features.feminine_eq, Feature.dom]

@[simp] theorem mem_dom_neuter : x ∈ dom gender (some .Neut) ↔ ofParts gender x = ∅ := by
  simp only [dom, Features.ofUD, Option.bind_some, Option.elim_some, Features.neuter_eq,
    Finset.inf_insert, Finset.inf_singleton, Feature.dom]
  exact ⟨And.right, fun h ↦ ⟨by simp [h], h⟩⟩

variable (gender)

/-- The neuter domain lies inside the feminine one, the containment `[+neuter] → [+feminine]` of
the decomposition as a fact about referents. -/
theorem dom_neuter_subset_dom_feminine : dom gender (some .Neut) ⊆ dom gender (some .Fem) :=
  Finset.inf_mono (by decide : Features.feminine ⊆ Features.neuter)

/-- The alternatives of a gender under Maximize Presupposition: a value competes with the
masculine, the feminine and the neuter, and an absent value with nothing. -/
def alts : Option UD.Gender → Set (Option UD.Gender)
  | none => ∅
  | some _ => {some .Masc, some .Fem, some .Neut}

variable {gender}

/-- Where some referent has a male part, the strengthened masculine is defined of the referents
with a male part. -/
theorem strengthen_masculine (h : ∃ y, .male ∈ ofParts gender y) :
    strengthen alts (dom gender) (some .Masc) = {x | .male ∈ ofParts gender x} := by
  obtain ⟨y, hy⟩ := h
  rw [strengthen_eq_sdiff (ψ := some .Fem) (by simp [alts])
    ⟨by simp, fun hsub ↦ mem_dom_feminine.1 (hsub (by simp)) hy⟩]
  · ext x; simp
  · rintro χ (rfl | rfl | rfl) hss
    exacts [absurd rfl hss.ne, subset_rfl, dom_neuter_subset_dom_feminine gender]

/-- Where the gendered parts of some referent are all female, the strengthened feminine is
defined of such referents. -/
theorem strengthen_feminine (h : ∃ y, ofParts gender y = {.female}) :
    strengthen alts (dom gender) (some .Fem) = {x | ofParts gender x = {.female}} := by
  obtain ⟨y, hy⟩ := h
  have hm : .male ∉ ofParts gender y := by rw [hy]; simp
  rw [strengthen_eq_sdiff (ψ := some .Neut) (by simp [alts])
    ⟨dom_neuter_subset_dom_feminine gender, fun hsub ↦
      Set.singleton_ne_empty _ (hy ▸ mem_dom_neuter.1 (hsub (mem_dom_feminine.2 hm)))⟩]
  · ext x
    simp only [Set.mem_sdiff, mem_dom_feminine, mem_dom_neuter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hm, hne⟩ ↦ Set.ext fun g ↦ ?_, fun hx ↦ by simp [hx]⟩
    obtain ⟨g', hg'⟩ := Set.nonempty_iff_ne_empty.2 hne
    cases g <;> cases g' <;> simp_all
  · rintro χ (rfl | rfl | rfl) hss
    exacts [absurd (by simp) hss.not_subset, absurd rfl hss.ne, subset_rfl]

variable (gender) in
/-- The neuter has no stronger competitor and stays defined of the referents with no gendered
part. -/
theorem strengthen_neuter :
    strengthen alts (dom gender) (some .Neut) = {x | ofParts gender x = ∅} := by
  rw [strengthen_eq_self]
  · ext x; simp
  · rintro ψ (rfl | rfl | rfl) hss
    exacts [hss.not_subset (by simp), hss.not_subset (dom_neuter_subset_dom_feminine gender),
      hss.ne rfl]

/-- A referent whose gendered parts all have one gender lies in the strengthened domain of that
gender's pronoun: *he* and *she* are defined of what *father* and *mother* require. -/
theorem mem_strengthen_toUD {g : ReferentGender} (hx : ofParts gender x = {g}) :
    x ∈ strengthen alts (dom gender) (some g.toUD) := by
  cases g
  · rw [toUD, strengthen_masculine ⟨x, by simp [hx]⟩]
    simp [hx]
  · rw [toUD, strengthen_feminine ⟨x, hx⟩]
    exact hx

end PartialOrder

/-! ### The gender of a sum -/

section Sup

variable {E : Type*} [SemilatticeSup E] {gender : E → Option ReferentGender} {x y : E}

/-- A coordination with a conjunct that has a male part is masculine. -/
theorem sup_mem_strengthen_masculine (hx : .male ∈ ofParts gender x) :
    x ⊔ y ∈ strengthen alts (dom gender) (some .Masc) := by
  have hxy := monotone_ofParts gender (le_sup_left : x ≤ x ⊔ y) hx
  rw [strengthen_masculine ⟨_, hxy⟩]
  exact hxy

/-- Where a gendered individual is part of a sum only by being part of a summand, a coordination
of a conjunct whose gendered parts are all female with a conjunct with no male part is
feminine. -/
theorem sup_mem_strengthen_feminine
    (h : ∀ a, (gender a).isSome → ∀ ⦃x y⦄, a ≤ x ⊔ y → a ≤ x ∨ a ≤ y)
    (hx : ofParts gender x = {.female}) (hy : .male ∉ ofParts gender y) :
    x ⊔ y ∈ strengthen alts (dom gender) (some .Fem) := by
  have hxy : ofParts gender (x ⊔ y) = {.female} := by
    rw [ofParts_sup gender h, hx]
    exact Set.union_eq_left.2 fun g hg ↦ by cases g <;> [exact absurd hg hy; rfl]
  rw [strengthen_feminine ⟨_, hxy⟩]
  exact hxy

end Sup

end Gender
