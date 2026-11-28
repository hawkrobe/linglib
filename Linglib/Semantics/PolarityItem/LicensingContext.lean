/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Exhaustification.Basic
public import Linglib.Semantics.PolarityItem.Basic
public import Linglib.Semantics.PolarityItem.Operator
public import Linglib.Semantics.Negation.Strength.Hom
public import Linglib.Semantics.Embedding.NegRaising.Basic
public import Linglib.Semantics.Embedding.Preference.BestWorlds
public import Linglib.Semantics.Conditionals.Horizon
public import Linglib.Semantics.Degree.Superlative
public import Linglib.Semantics.Focus.Particles
public import Linglib.Semantics.Tense.Since
public import Linglib.Semantics.Quantifier.Counting
public import Linglib.Semantics.Quantifier.Defs
public import Linglib.Semantics.Quantifier.Projectivity
public import Linglib.Semantics.Reference.Indefinite
public import Linglib.Semantics.Tense.Before
public import Mathlib.Basic.Rel

/-!
# Licensing contexts

A *licensing context* is a construction that can host a polarity item. It places an operator over
the position of the item, and it realizes a function of Haspelmath's implicational map when it
realizes one. The strength of negation that its operator holds is a theorem about the operators
that the construction denotes. Clausal negation is anti-morphic. *Nobody*, the restrictors of a
universal and of *no*, *without*, *deny*, negation over a neg-raising attitude, *before*,
*too … to*, and the clausal comparative are anti-additive and no stronger, and *doubt* is downward
entailing and no stronger. Each of these except *before* has its strength because it composes
negation with a positive operator that is not additive. *Few* and *at most* are scalar. They are
downward entailing, but they are no longer downward entailing once they are exhaustified against
the stronger *no* and *at most n − 1*, which is the determiner exhaustification
`Quantifier.Det.exhaustified`. Every downward entailing context is downward entailing
non-trivially, and not merely by being constant. Focus *only*, adversatives, superlatives,
conditional antecedents, and temporal *since* are downward entailing only modulo their
presuppositions. The modals, imperatives, generics, and free relatives are modal operators, and
a question licenses no item. A positive assertion places the identity over the item. A study may
state the theory of an operator of its own. The named constructions are the shared inventory that
lexical entries cite.

## Main declarations

* `PolarityItem.LicensingContext.operator`, `PolarityItem.LicensingContext.haspelmath`: the
  operator that a construction other than a question places over the item, and the function of
  Haspelmath's map that the construction realizes.
* `Quantifier.Det.exhaustified`: a determiner exhaustified against its scale-mates.
* `PolarityItem.LicensingContext.negativity`: the degrees of negativity of a construction, as a
  table, with `PolarityItem.LicensingContext.negativity_eq` that it is the negativity
  of the operator.
* `PolarityItem.Distribution.region`, `PolarityItem.Compatible`: the named contexts that lie in a
  distribution, and an entry whose contexts agree with it.
* `PolarityItem.LicensingContext.holds_negation`, `holds_nobody_iff`, `not_isStrawsonUE_nobody`,
  `not_holds_exhaustified_few`, …: the certificates of the operator of each context, from which
  its negativity is proved.

## Implementation notes

* A context is a name. A study that links an example to the context in which it stands therefore
  links computable data with decidable equality, while the operator, which is often defined
  classically, is a function of the name. Distinct constructions can share an operator. The
  necessity modal, the imperative, the generic, and the free relative are all necessities. The
  clausal comparative and *too … to* both place the compared individual above the degrees of the
  clause, and *deny* asserts, as negation over a neg-raising attitude presupposes and asserts,
  that the attitude holds
  of the negated complement.
* The inventory consists of the contexts to which the library gives a semantics, and it is not an
  exhaustive list. It realizes seven of Haspelmath's nine functions, with the necessity modal and
  the imperative realizing the irrealis non-specific function. Many operators of the literature on
  downward entailment are still missing, such as negative adverbs, *neither … nor*, and
  *not every*.
* *Before* receives Anscombe's universal reading, *before ever*. *Too … to* states that the degree
  of the subject exceeds every degree at which the infinitive holds, after Meier. *Doubt* is
  analysed as not believing the complement, and *deny* as asserting its negation, each over a
  doxastic or assertoric accessibility relation.
* The free relative is read as a necessity over its alternatives, with the modal presupposition of
  *-ever*. The generic is read as a necessity over normal worlds.
* The placements on Haspelmath's map are those of his book. *Nobody*, *before*-clauses, and
  adversatives sit between direct and indirect negation there, so they realize no function here.
  The constructions outside the inventory of the map realize no function either.

## References

* [ladusaw-1979]
* [zwarts-1998]
* [vanderwouden-1997]
* [von-fintel-1999]
* [gajewski-2011]
* [bylinina-nouwen-2018]
* [anscombe-1964]
* [hoeksema-1983]
* [meier-2003]
* [chierchia-2006]
* [kadmon-landman-1993]
* [van-rooy-2003a]
* [haspelmath-1997]
* [gajewski-2007]
-/

@[expose] public section

/-! ### Determiners exhaustified against their scale-mates -/

namespace Quantifier.Det

variable {α : Type*} {Q Q' : Det α} {C : Set (Det α)} {A P : Set α}

/-- The determiner `Q` exhaustified against its scale-mates `C`. At each restrictor, it holds of
the scopes at which `Q` holds and every scale-mate that holds there is entailed by `Q`. Entailment
is evaluated with the restrictor fixed and quantifies over scopes ([gajewski-2011]'s `O` with
`ALT-1`). -/
def exhaustified (Q : Det α) (C : Set (Det α)) : Det α :=
  fun A P ↦ P ∈ Exhaustification.exh ((fun Q' : Det α ↦ {P | Q' A P}) '' C) {P | Q A P}

theorem exhaustified_iff : exhaustified Q C A P ↔ Q A P ∧ ∀ Q' ∈ C, Q' A P → Q A ≤ Q' A :=
  ⟨fun ⟨h, h'⟩ ↦ ⟨h, fun Q' hQ' hP ↦ h' _ ⟨Q', hQ', rfl⟩ hP⟩,
    fun ⟨h, h'⟩ ↦ ⟨h, by rintro _ ⟨Q', hQ', rfl⟩ hP; exact h' Q' hQ' hP⟩⟩

theorem not_exhaustified_of_not_le (hQ' : Q' ∈ C) (hP : Q' A P) (h : ¬ Q A ≤ Q' A) :
    ¬ exhaustified Q C A P :=
  fun he ↦ h ((exhaustified_iff.1 he).2 Q' hQ' hP)

theorem exhaustified_eq_of_forall_le (h : ∀ Q' ∈ C, ∀ P, Q' A P → Q A ≤ Q' A) :
    exhaustified Q C A = Q A :=
  funext fun P ↦ congrArg (P ∈ ·) (Exhaustification.exh_eq_self_iff.2
    (by rintro _ ⟨Q', hQ', rfl⟩ ⟨P, _, hP⟩; exact h Q' hQ' P hP))

theorem exhaustified_no : exhaustified (no : Det α) {everyᶜ} = no := by
  funext A
  refine exhaustified_eq_of_forall_le fun Q' hQ' P hP ↦ ?_
  rw [Set.mem_singleton_iff] at hQ'
  subst hQ'
  obtain ⟨x, hx, -⟩ := Set.not_subset.1 hP
  exact fun _ hno hev ↦ hno hx (hev hx)

end Quantifier.Det

namespace PolarityItem

open NaturalLogic Presupposition Quantifier Quantifier.Det Tense Indefinite

/-- The function of [haspelmath-1997]'s implicational map that a construction realizes, if any.
The necessity modal and the imperative are irrealis non-specific environments. The book finds
free-choice items unacceptable under necessity, in contrast to possibility, and acceptable in
imperatives only when the imperative is read as a permission. -/
def LicensingContext.haspelmath : LicensingContext → Option HaspelmathFunction
  | negation => some .directNeg
  | withoutClause | doubtVerb | denyVerb | superordinateNegation => some .indirectNeg
  | clausalComparative => some .comparative
  | conditionalAntecedent => some .conditional
  | polarQuestion | constituentQuestion => some .question
  | modalNecessity | imperative => some .irrealis
  | modalPossibility | generic | freeRelative => some .freeChoice
  | positiveAssertion | nobody | few | atMost | universalRestrictor | noRestrictor | beforeClause
  | tooTo | onlyFocus | adversative | superlative | sinceTemporal => none

namespace LicensingContext

/-! ### The parameters of the operator families -/

/-- A domain of individuals and a predicate over it. -/
structure Predicate where
  /-- The individuals. -/
  ι : Type
  /-- The predicate. -/
  A : Set ι

/-- A finite domain and a predicate over it. -/
structure FinitePredicate extends Predicate where
  /-- The domain is finite. -/
  [fin : Fintype ι]

attribute [instance] FinitePredicate.fin

/-- A finite predicate together with a bound, as the restrictor of *at most n* is. -/
structure BoundedPredicate extends FinitePredicate where
  /-- The bound. -/
  n : ℕ

/-- A time line and the run times of a main clause. -/
structure MainClause where
  /-- The times. -/
  T : Type
  /-- The times are linearly ordered. -/
  [ord : LinearOrder T]
  /-- The run times of the main clause. -/
  A : NonemptyInterval T → Prop

attribute [instance] MainClause.ord

/-- A measure of individuals on a linearly ordered scale, and the individual compared. -/
structure Measured where
  /-- The individuals. -/
  E : Type
  /-- The degrees. -/
  D : Type
  /-- The degrees are linearly ordered. -/
  [ord : LinearOrder D]
  /-- The measure. -/
  μ : E → D
  /-- The individual compared. -/
  x : E

attribute [instance] Measured.ord

/-- An accessibility relation over worlds, and the evaluation world. -/
structure Accessibility where
  /-- The worlds. -/
  W : Type
  /-- The accessibility relation. -/
  R : SetRel W W
  /-- The evaluation world. -/
  w : W

/-- The modal base of a neg-raising attitude and the alternatives into which the presupposition
of its complement projects. -/
structure Bases where
  /-- The worlds. -/
  W : Type
  /-- The modal base. -/
  R : SetRel W W
  /-- The alternatives into which the presupposition of the complement projects. -/
  H : SetRel W W

/-- An accessibility relation over worlds. -/
structure Frame where
  /-- The worlds. -/
  W : Type
  /-- The accessibility relation. -/
  R : SetRel W W

/-- A focused individual among others, over worlds. -/
structure Focus where
  /-- The individuals. -/
  ι : Type
  /-- The worlds. -/
  W : Type
  /-- The focused individual. -/
  x : ι

/-- The doxastic state, the domain, and the ordering source of an adversative attitude. -/
structure Attitude where
  /-- The worlds. -/
  W : Type
  /-- The doxastic state. -/
  dox : W → Set W
  /-- The domain. -/
  base : W → Set W
  /-- The ordering source. -/
  g : W → Set (Set W)

/-- A measure of the members of a comparison class, and the individual described. -/
structure Superlative where
  /-- The individuals. -/
  α : Type
  /-- The worlds. -/
  W : Type
  /-- The degrees. -/
  D : Type
  /-- The degrees are preordered. -/
  [pre : Preorder D]
  /-- The measure. -/
  μ : α → D
  /-- The individual described. -/
  x : α

attribute [instance] Superlative.pre

/-- The modal horizon and the consequent of a counterfactual. -/
structure Horizon where
  /-- The evaluation indices. -/
  I : Type
  /-- The worlds. -/
  W : Type
  /-- The modal horizon. -/
  horizon : I → Set W
  /-- The consequent. -/
  q : Set W

/-- A time line and the shift back to the reference time of *since*. -/
structure Ago where
  /-- The times. -/
  T : Type
  /-- The times are linearly ordered. -/
  [ord : LinearOrder T]
  /-- The shift back. -/
  ago : T → T

attribute [instance] Ago.ord

/-! ### The operators of the contexts -/

/-- The family of operators stating that the compared individual exceeds every degree of a
clause. -/
abbrev exceedsFamily : Operator.ClassicalFamily :=
  ⟨Measured, fun p ↦ Set p.D, fun _ ↦ Prop, fun p Δ ↦ p.μ p.x ∈ strictUpperBounds Δ⟩

/-- Necessity over a frame. -/
abbrev necessityFamily : Operator.ModalFamily := ⟨Frame, fun p ↦ p.W, fun p ↦ p.R.core⟩

/-- A construction places an operator over the position of a polarity item, unless it is a
question. -/
def HasOperator : LicensingContext → Prop
  | polarQuestion | constituentQuestion => False
  | _ => True

instance : DecidablePred HasOperator := fun c ↦ by
  cases c <;> first | exact isTrue trivial | exact isFalse id

/-- The operator that a construction places over the position of a polarity item. -/
noncomputable def operator : (c : LicensingContext) → (_ : c.HasOperator := by decide) → Operator
  | negation, _ => .classical ⟨Type, fun α ↦ α → Prop, fun α ↦ α → Prop, fun _ ↦ compl⟩
  | nobody, _ => .classical ⟨Predicate, fun p ↦ Set p.ι, fun _ ↦ Prop, fun p ↦ Det.no p.A⟩
  | few, _ => .scalar ⟨⟨FinitePredicate, fun p ↦ Set p.ι, fun _ ↦ Prop, fun p ↦ Det.few p.A⟩,
      fun p ↦ Det.exhaustified Det.few {Det.no} p.A⟩
  | atMost, _ => .scalar
      ⟨⟨BoundedPredicate, fun p ↦ Set p.ι, fun _ ↦ Prop, fun p ↦ Det.atMost p.n p.A⟩,
        fun p ↦ Det.exhaustified (Det.atMost p.n) {Det.atMost (p.n - 1)} p.A⟩
  | universalRestrictor, _ => .classical
      ⟨Predicate, fun p ↦ Set p.ι, fun _ ↦ Prop, fun p R ↦ Det.every R p.A⟩
  | noRestrictor, _ => .classical
      ⟨Predicate, fun p ↦ Set p.ι, fun _ ↦ Prop, fun p R ↦ Det.no R p.A⟩
  | withoutClause, _ => .classical
      ⟨Predicate, fun p ↦ Set p.ι, fun p ↦ Set p.ι, fun p V ↦ p.A \ V⟩
  | beforeClause, _ => .classical
      ⟨MainClause, fun p ↦ NonemptyInterval p.T → Prop, fun _ ↦ Prop, fun p ↦ beforeEver p.A⟩
  | clausalComparative, _ | tooTo, _ => .classical exceedsFamily
  | doubtVerb, _ => .classical
      ⟨Accessibility, fun p ↦ Set p.W, fun _ ↦ Prop, fun p P ↦ p.w ∉ p.R.core P⟩
  | denyVerb, _ => .classical
      ⟨Accessibility, fun p ↦ Set p.W, fun _ ↦ Prop, fun p P ↦ p.w ∈ p.R.core Pᶜ⟩
  | superordinateNegation, _ => .strawson
      ⟨Bases, fun p ↦ Set p.W, fun p ↦ p.W, fun p ↦ NegRaising.negation p.R p.H⟩
  | onlyFocus, _ => .strawson ⟨Focus, fun p ↦ p.ι → Set p.W, fun p ↦ p.W,
      fun p P ↦ Focus.only (· = ·) Set.univ P p.x⟩
  | adversative, _ => .strawson ⟨Attitude, fun p ↦ Set p.W, fun p ↦ p.W,
      fun p ↦ Desire.BestWorlds.regret p.dox p.base p.g⟩
  | superlative, _ => .strawson ⟨Superlative, fun p ↦ p.W → Set p.α, fun p ↦ p.W,
      fun p C ↦ trivalentSuperlative p.μ C p.x⟩
  | conditionalAntecedent, _ => .strawson ⟨Horizon, fun p ↦ Set p.W, fun p ↦ p.I,
      fun p P ↦ Conditional.horizonCounterfactual p.horizon P p.q⟩
  | sinceTemporal, _ => .strawson ⟨Ago, fun p ↦ Set p.T, fun p ↦ p.T, fun p ↦ since p.ago⟩
  | positiveAssertion, _ => .classical ⟨Type, fun α ↦ α → Prop, fun α ↦ α → Prop, fun _ ↦ id⟩
  | polarQuestion, h | constituentQuestion, h => h.elim
  | modalPossibility, _ => .modal ⟨Frame, fun p ↦ p.W, fun p ↦ p.R.preimage⟩
  | modalNecessity, _ | imperative, _ | generic, _ | freeRelative, _ => .modal necessityFamily

/-! ### Classical operators

Six of the classical operators are a positive operator composed with negation. *Nobody*, the
restrictor of a universal, the clausal comparative, and *too … to* are the scope of a universal
applied after negation, over individuals or degrees. *Deny* is necessity applied after negation,
*without* is a meet applied after negation, and *doubt* is negation applied after necessity. Each
holds the strengths dual to the classes of its positive operator
(`Negation.Strength.forall_hasStrength_iff_le_antiAdditive`). Since the scope of a universal,
necessity, and a meet are multiplicative and not additive, each of these operators is
anti-additive and no stronger, except *doubt*, which is downward entailing and no stronger. -/

private theorem monotone_mem_core {W : Type} {R : SetRel W W} {w : W} :
    Monotone fun P ↦ w ∈ R.core P :=
  fun _ _ hPQ hP ↦ SetRel.core_mono hPQ hP

private theorem map_inf_mem_core {W : Type} {R : SetRel W W} {w : W} (P Q : Set W) :
    (w ∈ R.core (P ⊓ Q)) = ((w ∈ R.core P) ⊓ (w ∈ R.core Q)) := by
  simp [SetRel.core_inter]

/-- Necessity does not preserve joins at a world that accesses two worlds. -/
private theorem not_map_sup_mem_core :
    ¬∀ P Q : Set Bool, (true ∈ SetRel.core (.univ : SetRel Bool Bool) (P ⊔ Q)) =
      ((true ∈ SetRel.core (.univ : SetRel Bool Bool) P) ⊔
        (true ∈ SetRel.core (.univ : SetRel Bool Bool) Q)) := fun h ↦ by
  have := eq_iff_iff.1 (h {true} {false})
  simp only [SetRel.mem_core, Set.mem_union, Set.mem_singleton_iff, sup_Prop_eq] at this
  exact (this.1 fun b _ ↦ by cases b <;> simp).elim
    (fun h ↦ absurd (h (b := false) trivial) (by decide))
    fun h ↦ absurd (h (b := true) trivial) (by decide)

private theorem map_inf_every {ι : Type} (A P Q : Set ι) :
    Det.every A (P ⊓ Q) = (Det.every A P ⊓ Det.every A Q) :=
  propext Set.subset_inter_iff

/-- The scope of a universal over a restrictor with two members does not preserve joins. -/
private theorem not_map_sup_every {ι : Type} {A : Set ι} {a b : ι} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) : ¬∀ P Q : Set ι, Det.every A (P ⊔ Q) = (Det.every A P ⊔ Det.every A Q) :=
  fun h ↦ not_holdsFor_additive_every ha hb hab
    (ProjectivitySignature.holdsFor_additive_iff.2 ⟨h, eq_true (Set.subset_univ A)⟩)

open Operator Negation

theorem holds_negation (s : Negation.Strength) : negation.operator.Holds s :=
  (show negation.operator.Holds .antimorphic from fun _ ↦
    ⟨fun _ _ ↦ compl_sup, fun _ ↦ rfl⟩).of_le le_top

theorem holds_nobody_iff {s : Negation.Strength} :
    nobody.operator.Holds s ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Predicate ↦ Det.every p.A) (fun _ ↦ rfl) (fun p ↦ map_inf_every p.A)
    ⟨⟨Bool, .univ⟩,
      not_map_sup_every (a := true) (b := false) trivial trivial (by decide)⟩

theorem holds_few_iff {s : Negation.Strength} : few.operator.Holds s ↔ s ≤ .monotoneDecreasing := by
  refine holds_iff_le (fun p ↦ scopeAntitone_few p.A) fun s hs h ↦ ?_
  have := (h.of_le (s := .antiAdditive) (by revert hs; cases s <;> decide))
    ⟨⟨Fin 3, Set.univ⟩⟩ {0} {1}
  revert this
  show Det.few (Set.univ : Set (Fin 3)) ({0} ∪ {1}) = (_ ∧ _) → False
  rw [eq_iff_iff]
  decide

theorem holds_atMost_iff {s : Negation.Strength} :
    atMost.operator.Holds s ↔ s ≤ .monotoneDecreasing := by
  refine holds_iff_le (fun p ↦ scopeAntitone_atMost p.n p.A) fun s hs h ↦ ?_
  have := (h.of_le (s := .antiAdditive) (by revert hs; cases s <;> decide))
    ⟨⟨⟨Bool, Set.univ⟩⟩, 1⟩ {true} {false}
  revert this
  show Det.atMost 1 (Set.univ : Set Bool) ({true} ∪ {false}) = (_ ∧ _) → False
  rw [eq_iff_iff]
  decide

/-- The restrictor of a universal is the scope of a universal over the complement of its scope,
applied after negation. -/
theorem holds_universalRestrictor_iff {s : Negation.Strength} :
    universalRestrictor.operator.Holds s ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Predicate ↦ Det.every p.Aᶜ)
    (fun _ ↦ funext fun _ ↦ propext Set.compl_subset_compl.symm) (fun p ↦ map_inf_every p.Aᶜ)
    ⟨⟨Bool, ∅⟩, not_map_sup_every (a := true) (b := false)
      (Set.notMem_empty _) (Set.notMem_empty _) (by decide)⟩

/-- Since *no* is symmetric, the restrictor of *no* is the scope of a universal over the scope,
applied after negation. -/
theorem holds_noRestrictor_iff {s : Negation.Strength} :
    noRestrictor.operator.Holds s ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Predicate ↦ Det.every p.A)
    (fun _ ↦ funext fun _ ↦ propext Set.subset_compl_comm) (fun p ↦ map_inf_every p.A)
    ⟨⟨Bool, .univ⟩,
      not_map_sup_every (a := true) (b := false) trivial trivial (by decide)⟩

theorem holds_withoutClause_iff {s : Negation.Strength} :
    withoutClause.operator.Holds s ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive (g := fun p : Predicate ↦ (p.A ⊓ ·))
    (fun _ ↦ funext fun _ ↦ sdiff_eq) (fun _ _ _ ↦ inf_inf_distrib_left _ _ _)
    ⟨⟨Unit, ∅⟩, fun h ↦ Set.empty_ne_univ (by simpa using h ∅)⟩

theorem holds_beforeClause_iff {s : Negation.Strength} :
    beforeClause.operator.Holds s ↔ s ≤ .antiAdditive := by
  refine holds_iff_le (fun p ↦ isAntiAdditive_beforeEver p.A) fun s hs h ↦ ?_
  obtain rfl : s = .antimorphic := by revert hs; cases s <;> decide
  have := (h ⟨ℕ, ⊥⟩).map_bot
  simp [beforeEver] at this

/-- The operator placing the compared individual above the degrees of a clause is the scope of a
universal over the degrees from the degree of the individual upward, applied after negation. -/
theorem holds_exceedsFamily_iff {s : Negation.Strength} :
    (classical exceedsFamily).Holds s ↔ s ≤ .antiAdditive :=
  have hfg (p : Measured) : (fun Δ : Set p.D ↦ p.μ p.x ∈ strictUpperBounds Δ) =
      Det.every (Set.Ici (p.μ p.x)) ∘ compl :=
    funext fun _ ↦ propext ⟨fun h _ hd hd' ↦ (h hd').not_ge hd,
      fun h _ hd ↦ not_le.1 fun hd' ↦ h hd' hd⟩
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Measured ↦ Det.every (Set.Ici (p.μ p.x))) hfg
    (fun p ↦ map_inf_every (Set.Ici (p.μ p.x)))
    ⟨⟨ℕ, ℕ, id, 0⟩, not_map_sup_every (a := 0) (b := 1) (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 zero_le_one) zero_ne_one⟩

theorem holds_clausalComparative_iff {s : Negation.Strength} :
    clausalComparative.operator.Holds s ↔ s ≤ .antiAdditive :=
  holds_exceedsFamily_iff

theorem holds_tooTo_iff {s : Negation.Strength} : tooTo.operator.Holds s ↔ s ≤ .antiAdditive :=
  holds_exceedsFamily_iff

theorem holds_doubtVerb_iff {s : Negation.Strength} :
    doubtVerb.operator.Holds s ↔ s ≤ .monotoneDecreasing :=
  forall_hasStrength_iff_le_monotoneDecreasing
    (g := fun p : Accessibility ↦ fun P ↦ p.w ∈ p.R.core P) (fun _ ↦ rfl)
    (fun _ ↦ monotone_mem_core) ⟨⟨Bool, .univ, true⟩, not_map_sup_mem_core⟩

theorem holds_denyVerb_iff {s : Negation.Strength} :
    denyVerb.operator.Holds s ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Accessibility ↦ fun P ↦ p.w ∈ p.R.core P) (fun _ ↦ rfl)
    (fun _ ↦ map_inf_mem_core) ⟨⟨Bool, .univ, true⟩, not_map_sup_mem_core⟩

/-- Negation over a neg-raising attitude is anti-additive. It is not antimorphic, since it is
false of every complement where the modal base is empty. -/
theorem holds_superordinateNegation_iff {s : Negation.Strength} :
    superordinateNegation.operator.Holds s ↔ s ≤ .antiAdditive :=
  holds_iff_le (fun p ↦ NegRaising.isAntiAdditive_posExt_negation p.R p.H) fun s hs h ↦ by
    obtain rfl : s = .antimorphic := by revert hs; cases s <;> decide
    have := (h ⟨Unit, ∅, ∅⟩).map_bot
    simpa [NegRaising.posExt_negation] using congrArg (() ∈ ·) this

/-! ### Non-triviality

Each downward entailing operator has an operator that is not upward entailing. It is therefore not
downward entailing merely by being constant. -/

theorem not_isStrawsonUE_negation : ¬ negation.operator.IsStrawsonUE :=
  not_forall.2 ⟨Unit, fun h ↦ h (bot_le (a := ⊤)) () id trivial⟩

theorem not_isStrawsonUE_nobody : ¬ nobody.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, Set.univ⟩,
    fun h ↦ h (bot_le (a := ⊤)) (fun _ _ hx ↦ hx) (Set.mem_univ ()) trivial⟩

theorem not_isStrawsonUE_few : ¬ few.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨⟨Unit, Set.univ⟩⟩, fun h ↦ absurd
    (h (a := ∅) (b := Set.univ) (Set.empty_subset _) (by decide)) (by decide)⟩

theorem not_isStrawsonUE_atMost : ¬ atMost.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨⟨⟨Unit, Set.univ⟩⟩, 0⟩, fun h ↦ absurd
    (h (a := ∅) (b := Set.univ) (Set.empty_subset _) (by decide)) (by decide)⟩

theorem not_isStrawsonUE_universalRestrictor : ¬ universalRestrictor.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, ∅⟩,
    fun h ↦ h (bot_le (a := ⊤)) (fun _ hx ↦ hx) (Set.mem_univ ())⟩

theorem not_isStrawsonUE_noRestrictor : ¬ noRestrictor.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, Set.univ⟩,
    fun h ↦ h (bot_le (a := ⊤)) (Set.empty_subset _) (Set.mem_univ ()) (Set.mem_univ ())⟩

theorem not_isStrawsonUE_withoutClause : ¬ withoutClause.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, Set.univ⟩, fun h ↦
    (h (bot_le (a := ⊤)) (Set.mem_sdiff_of_mem (Set.mem_univ ()) (Set.notMem_empty ()))).2 trivial⟩

theorem not_isStrawsonUE_beforeClause : ¬ beforeClause.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨ℕ, (· = NonemptyInterval.pure 0)⟩, fun h ↦
    let ⟨t, _, ht⟩ := h (bot_le (a := ⊤))
      ⟨0, ⟨_, rfl, by simp⟩, fun _ ⟨_, hi, _⟩ ↦ hi.elim⟩
    lt_irrefl t (ht t ⟨NonemptyInterval.pure t, trivial, by simp⟩)⟩

theorem not_isStrawsonUE_exceedsFamily : ¬ (Operator.classical exceedsFamily).IsStrawsonUE :=
  not_forall.2 ⟨⟨ℕ, ℕ, id, 1⟩, fun h ↦
    lt_irrefl _ (h (bot_le (a := ⊤)) (fun _ hd ↦ hd.elim) (Set.mem_univ 1))⟩

theorem not_isStrawsonUE_doubtVerb : ¬ doubtVerb.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨Bool, .univ, true⟩, fun h ↦ h (bot_le (a := ⊤))
    (fun hc ↦ Set.notMem_empty _ (hc (Set.mem_univ (true, true)))) fun _ _ ↦ trivial⟩

theorem not_isStrawsonUE_denyVerb : ¬ denyVerb.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨Bool, .univ, true⟩, fun h ↦
    h (bot_le (a := ⊤)) (fun _ _ ↦ Set.notMem_empty _) (Set.mem_univ (true, true))
      (Set.mem_univ true)⟩

theorem not_isStrawsonUE_superordinateNegation :
    ¬ superordinateNegation.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, .univ, .univ⟩, Presupposition.not_isStrawsonUE (w := ())
    (Set.empty_subset Set.univ)
    (by simp [NegRaising.negation, NegRaising.box_eq_false_iff, ModalLogic.Box])
    (by simp [NegRaising.negation, NegRaising.box, ModalLogic.Box])⟩

theorem not_isStrawsonUE_onlyFocus : ¬ onlyFocus.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨Bool, Unit, true⟩, Focus.not_isStrawsonUE_only_eq⟩

theorem not_isStrawsonUE_adversative : ¬ adversative.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨Fin 3, fun _ ↦ {0}, fun _ ↦ .univ, fun _ ↦ {{1}}⟩,
    Desire.BestWorlds.not_isStrawsonUE_regret⟩

theorem not_isStrawsonUE_superlative : ¬ superlative.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨Bool, Unit, ℕ, fun _ ↦ 0, true⟩, not_isStrawsonUE_trivalentSuperlative⟩

theorem not_isStrawsonUE_conditionalAntecedent : ¬ conditionalAntecedent.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, Bool, fun _ ↦ .univ, {true}⟩,
    Conditional.not_isStrawsonUE_horizonCounterfactual⟩

theorem not_isStrawsonUE_sinceTemporal : ¬ sinceTemporal.operator.IsStrawsonUE :=
  not_forall.2 ⟨⟨ℤ, (· - 5)⟩, not_isStrawsonUE_since⟩

/-! ### Scalar operators

Once *few* and *at most n* are exhaustified against their stronger scale-mates, they assert
*some*, and so they are not downward entailing ([gajewski-2011]'s (45), (48)). -/

theorem not_holds_exhaustified_few :
    ¬ few.operator.exhaustified.Holds .monotoneDecreasing := fun h ↦ by
  have hA : ¬ Det.few (Set.univ : Set (Fin 3)) ≤ Det.no Set.univ := fun hle ↦
    absurd (hle {0} (by decide)) (by decide)
  have hanti : Antitone (Det.exhaustified Det.few {Det.no} (Set.univ : Set (Fin 3))) :=
    (h ⟨⟨Fin 3, Set.univ⟩⟩)
  refine Det.not_exhaustified_of_not_le (Set.mem_singleton _) (fun _ _ hx ↦ hx) hA
    (hanti (a := ∅) (b := {0}) (Set.empty_subset _) (Det.exhaustified_iff.2 ⟨by decide, ?_⟩))
  rintro _ rfl hno
  exact absurd hno (by decide)

theorem not_holds_exhaustified_atMost :
    ¬ atMost.operator.exhaustified.Holds .monotoneDecreasing := fun h ↦ by
  have hA : ¬ Det.atMost 1 (Set.univ : Set Bool) ≤ Det.atMost 0 Set.univ := fun hle ↦
    absurd (hle {true} (by decide)) (by decide)
  have hanti : Antitone (Det.exhaustified (Det.atMost 1) {Det.atMost 0} (Set.univ : Set Bool)) :=
    (h ⟨⟨⟨Bool, Set.univ⟩⟩, 1⟩)
  refine Det.not_exhaustified_of_not_le (Set.mem_singleton _)
    (show Det.atMost 0 (Set.univ : Set Bool) ∅ by decide) hA
    (hanti (a := ∅) (b := {true}) (Set.empty_subset _) (Det.exhaustified_iff.2 ⟨by decide, ?_⟩))
  rintro _ rfl hle
  exact absurd hle (by decide)

/-! ### Strawson operators -/

theorem isStrawsonAntiAdditive_onlyFocus : onlyFocus.operator.IsStrawsonAntiAdditive := fun p ↦
  Focus.isStrawsonAntiAdditive_only_eq p.x

theorem isStrawsonDE_onlyFocus : onlyFocus.operator.IsStrawsonDE :=
  isStrawsonAntiAdditive_onlyFocus.isStrawsonDE

theorem not_holds_onlyFocus : ¬ onlyFocus.operator.Holds .monotoneDecreasing := fun h ↦
  Focus.not_antitone_posExt_only_eq
    ((h ⟨Bool, Unit, true⟩))

theorem isStrawsonAntiAdditive_adversative : adversative.operator.IsStrawsonAntiAdditive :=
  fun p ↦ Desire.BestWorlds.isStrawsonAntiAdditive_regret p.dox p.base p.g

theorem isStrawsonDE_adversative : adversative.operator.IsStrawsonDE :=
  isStrawsonAntiAdditive_adversative.isStrawsonDE

theorem not_holds_adversative : ¬ adversative.operator.Holds .monotoneDecreasing := fun h ↦
  Desire.BestWorlds.not_antitone_posExt_regret fun _ _ hab ↦
    h ⟨Bool, fun _ ↦ {true}, fun _ ↦ .univ, fun _ ↦ {{false}}⟩ hab

theorem isStrawsonAntiAdditive_superlative : superlative.operator.IsStrawsonAntiAdditive :=
  fun p ↦ isStrawsonAntiAdditive_trivalentSuperlative p.μ p.x

theorem isStrawsonDE_superlative : superlative.operator.IsStrawsonDE :=
  isStrawsonAntiAdditive_superlative.isStrawsonDE

theorem not_holds_superlative : ¬ superlative.operator.Holds .monotoneDecreasing := fun h ↦
  not_antitone_posExt_trivalentSuperlative ((h ⟨Unit, Unit, ℕ, fun _ ↦ 0, ()⟩))

theorem isStrawsonAntiAdditive_conditionalAntecedent :
    conditionalAntecedent.operator.IsStrawsonAntiAdditive :=
  fun p ↦ Conditional.isStrawsonAntiAdditive_horizonCounterfactual p.horizon p.q

theorem isStrawsonDE_conditionalAntecedent : conditionalAntecedent.operator.IsStrawsonDE :=
  isStrawsonAntiAdditive_conditionalAntecedent.isStrawsonDE

theorem not_holds_conditionalAntecedent :
    ¬ conditionalAntecedent.operator.Holds .monotoneDecreasing := fun h ↦
  Conditional.not_antitone_posExt_horizonCounterfactual
    ((h ⟨Unit, Unit, fun _ ↦ .univ, .univ⟩))

theorem isStrawsonAntiAdditive_sinceTemporal : sinceTemporal.operator.IsStrawsonAntiAdditive :=
  fun p ↦ isStrawsonAntiAdditive_since p.ago

theorem isStrawsonDE_sinceTemporal : sinceTemporal.operator.IsStrawsonDE :=
  isStrawsonAntiAdditive_sinceTemporal.isStrawsonDE

theorem not_holds_sinceTemporal : ¬ sinceTemporal.operator.Holds .monotoneDecreasing := fun h ↦
  not_antitone_posExt_since ((h ⟨ℤ, (· - 5)⟩))

/-! ### Modal operators and questions -/

/-- A frame over three worlds in which the first world accesses the other two, and each of the
other two is the one world at which one of two individuals is a witness. -/
private def branching : SetRel (Fin 3) (Fin 3) := {p | p.1 = 0 ∧ p.2 ≠ 0}

private def witnessAt (d : Fin 2) : Set (Fin 3) := {d.succ}

theorem licensesFreeChoice_necessityFamily : (Operator.modal necessityFamily).LicensesFreeChoice :=
  ⟨⟨Fin 3, branching⟩, Fin 2, witnessAt, .univ, by decide, 0,
    Exhaustification.mem_antiExh_iff.2 ⟨fun v hv ↦
      let ⟨d, hd⟩ := Fin.exists_succ_eq.2 hv.2; Set.mem_iUnion₂.2 ⟨d, Finset.mem_univ _, hd.symm⟩,
      .inr fun S hS _ h ↦
        let ⟨c, _, hc⟩ := Finset.exists_of_ssubset hS
        let ⟨_, he, hec⟩ := Set.mem_iUnion₂.1 (@h c.succ ⟨rfl, c.succ_ne_zero⟩)
        hc (Fin.succ_injective _ hec ▸ he)⟩⟩

theorem licensesFreeChoice_modalPossibility : modalPossibility.operator.LicensesFreeChoice :=
  ⟨⟨Fin 3, branching⟩, Fin 2, witnessAt, .univ, by decide, 0, by
    show 0 ∈ Exhaustification.antiExh
      (fun S ↦ branching.preimage (⋃ d ∈ S, witnessAt d)) .univ
    rw [Exhaustification.antiExh_preimage_biUnion witnessAt branching Finset.univ_nonempty]
    exact Set.mem_iInter₂.2 fun d _ ↦ ⟨d.succ, rfl, rfl, d.succ_ne_zero⟩⟩

/-- Necessity is upward entailing. -/
theorem isStrawsonUE_necessityFamily : (Operator.modal necessityFamily).IsStrawsonUE :=
  fun _ ↦ SetRel.core_mono

/-- Possibility is upward entailing. -/
theorem isStrawsonUE_modalPossibility : modalPossibility.operator.IsStrawsonUE :=
  fun _ ↦ SetRel.preimage_mono

/-- Necessity is not downward entailing, since it is the identity at a world that accesses
itself. -/
theorem not_holds_anti_necessityFamily :
    ¬ (Operator.modal necessityFamily).Holds .monotoneDecreasing :=
  fun h ↦ by
    have := (h ⟨Unit, .univ⟩) (Set.empty_subset .univ)
    simp [Set.subset_def, SetRel.core] at this

/-- Possibility is not downward entailing, since it is the identity at a world that accesses
itself. -/
theorem not_holds_anti_modalPossibility : ¬ modalPossibility.operator.Holds .monotoneDecreasing :=
  fun h ↦ by
    have := (h ⟨Unit, .univ⟩) (Set.empty_subset .univ)
    simp [Set.subset_def, SetRel.preimage] at this

/-- The identity is not downward entailing. -/
theorem not_holds_anti_positiveAssertion :
    ¬ positiveAssertion.operator.Holds .monotoneDecreasing := fun h ↦
  (h Unit) (bot_le (a := ⊤)) () trivial

/-! ### The negativity of the contexts

The negativity of a context is a table. It is the negativity of the operator of the context, so a
claim about which distributions contain a context is decided on the table and rests on the
theorems above. A question has no negativity. -/

/-- The degrees of negativity of a construction: whether it is downward entailing and not upward
entailing modulo presupposition, the greatest strength its meaning holds outright, and the
greatest strength its enriched meaning holds. A question has none. -/
def negativity : LicensingContext → Option Negativity
  | negation => some (.ofStrength .antimorphic)
  | nobody | universalRestrictor | noRestrictor | withoutClause | beforeClause
  | clausalComparative | tooTo | denyVerb | superordinateNegation =>
    some (.ofStrength .antiAdditive)
  | doubtVerb => some (.ofStrength .monotoneDecreasing)
  | few | atMost => some ⟨true, (Negation.Strength.monotoneDecreasing : Negation.Strength), ⊥⟩
  | onlyFocus | adversative | superlative | conditionalAntecedent | sinceTemporal =>
    some ⟨true, ⊥, ⊥⟩
  | modalPossibility | modalNecessity | imperative | generic | freeRelative
  | positiveAssertion => some ⊥
  | polarQuestion | constituentQuestion => none

/-- The constructions that license free choice: the modal ones. -/
def LicensesFreeChoice : LicensingContext → Prop
  | modalPossibility | modalNecessity | imperative | generic | freeRelative => True
  | _ => False

instance : DecidablePred LicensesFreeChoice := fun c ↦ by
  cases c <;> first | exact isTrue trivial | exact isFalse id

private theorem negativity_eq_of {L : Operator} {w : Bool} {a b : WithBot Negation.Strength}
    (hw : L.LicensesWeak ↔ w = true) (hp : L.plain = a) (he : L.enriched = b) :
    some (⟨w, a, b⟩ : Negativity) = some L.negativity := by
  classical
  subst hp he
  cases w <;> simp_all [Operator.negativity]

/-- An operator with no scale-mates that is not upward entailing and holds exactly the strengths
up to `s₀`. -/
private theorem negativity_of_holds_iff {L : Operator} {s₀ : Negation.Strength}
    (he : L.exhaustified = L) (hn : ¬ L.IsStrawsonUE)
    (h : ∀ {s : Negation.Strength}, L.Holds s ↔ s ≤ s₀) :
    some (Negativity.ofStrength s₀) = some L.negativity :=
  negativity_eq_of (iff_of_true (.of_holds (h.2 bot_le) hn) rfl) (plain_eq_coe fun _ ↦ h)
    ((enriched_eq_plain he).trans (plain_eq_coe fun _ ↦ h))

/-- A scalar operator that holds exactly the monotone decreasing strength and loses it once
enriched. -/
private theorem negativity_of_not_holds_exhaustified {L : Operator} (hn : ¬ L.IsStrawsonUE)
    (h : ∀ {s : Negation.Strength}, L.Holds s ↔ s ≤ .monotoneDecreasing)
    (he : ¬ L.exhaustified.Holds .monotoneDecreasing) :
    some (⟨true, (Negation.Strength.monotoneDecreasing : Negation.Strength), ⊥⟩ : Negativity) =
      some L.negativity :=
  negativity_eq_of (iff_of_true (.of_holds (h.2 le_rfl) hn) rfl) (plain_eq_coe fun _ ↦ h)
    (plain_eq_bot fun _ ↦ not_holds_of_not_holds_monotoneDecreasing he)

/-- A presupposing operator that is downward entailing only modulo presupposition. -/
private theorem negativity_of_not_holds {L : Operator} (he : L.exhaustified = L)
    (hde : L.IsStrawsonDE) (hn : ¬ L.IsStrawsonUE) (h : ¬ L.Holds .monotoneDecreasing) :
    some (⟨true, ⊥, ⊥⟩ : Negativity) = some L.negativity :=
  negativity_eq_of (iff_of_true ⟨hde, hn⟩ rfl)
    (plain_eq_bot fun _ ↦ not_holds_of_not_holds_monotoneDecreasing h)
    ((enriched_eq_plain he).trans
      (plain_eq_bot fun _ ↦ not_holds_of_not_holds_monotoneDecreasing h))

/-- An upward entailing operator. -/
private theorem negativity_of_isStrawsonUE {L : Operator} (he : L.exhaustified = L)
    (hu : L.IsStrawsonUE) (h : ¬ L.Holds .monotoneDecreasing) :
    some (⊥ : Negativity) = some L.negativity :=
  negativity_eq_of (iff_of_false (fun hw ↦ hw.2 hu) Bool.false_ne_true)
    (plain_eq_bot fun _ ↦ not_holds_of_not_holds_monotoneDecreasing h)
    ((enriched_eq_plain he).trans
      (plain_eq_bot fun _ ↦ not_holds_of_not_holds_monotoneDecreasing h))

/-- The negativity of a context is the negativity of its operator. -/
theorem negativity_eq :
    ∀ (c : LicensingContext) (h : c.HasOperator), c.negativity = some (c.operator h).negativity
  | negation, _ => negativity_of_holds_iff rfl not_isStrawsonUE_negation
      ⟨fun _ ↦ Negation.Strength.le_antimorphic _, fun _ ↦ holds_negation _⟩
  | nobody, _ => negativity_of_holds_iff rfl not_isStrawsonUE_nobody holds_nobody_iff
  | universalRestrictor, _ => negativity_of_holds_iff rfl not_isStrawsonUE_universalRestrictor
      holds_universalRestrictor_iff
  | noRestrictor, _ => negativity_of_holds_iff rfl not_isStrawsonUE_noRestrictor
      holds_noRestrictor_iff
  | withoutClause, _ => negativity_of_holds_iff rfl not_isStrawsonUE_withoutClause
      holds_withoutClause_iff
  | beforeClause, _ => negativity_of_holds_iff rfl not_isStrawsonUE_beforeClause
      holds_beforeClause_iff
  | clausalComparative, _ | tooTo, _ => negativity_of_holds_iff rfl not_isStrawsonUE_exceedsFamily
      holds_exceedsFamily_iff
  | denyVerb, _ => negativity_of_holds_iff rfl not_isStrawsonUE_denyVerb holds_denyVerb_iff
  | superordinateNegation, _ => negativity_of_holds_iff rfl
      not_isStrawsonUE_superordinateNegation holds_superordinateNegation_iff
  | doubtVerb, _ => negativity_of_holds_iff rfl not_isStrawsonUE_doubtVerb holds_doubtVerb_iff
  | few, _ => negativity_of_not_holds_exhaustified not_isStrawsonUE_few holds_few_iff
      not_holds_exhaustified_few
  | atMost, _ => negativity_of_not_holds_exhaustified not_isStrawsonUE_atMost holds_atMost_iff
      not_holds_exhaustified_atMost
  | onlyFocus, _ => negativity_of_not_holds rfl isStrawsonDE_onlyFocus not_isStrawsonUE_onlyFocus
      not_holds_onlyFocus
  | adversative, _ => negativity_of_not_holds rfl isStrawsonDE_adversative
      not_isStrawsonUE_adversative not_holds_adversative
  | superlative, _ => negativity_of_not_holds rfl isStrawsonDE_superlative
      not_isStrawsonUE_superlative not_holds_superlative
  | conditionalAntecedent, _ => negativity_of_not_holds rfl isStrawsonDE_conditionalAntecedent
      not_isStrawsonUE_conditionalAntecedent not_holds_conditionalAntecedent
  | sinceTemporal, _ => negativity_of_not_holds rfl isStrawsonDE_sinceTemporal
      not_isStrawsonUE_sinceTemporal not_holds_sinceTemporal
  | modalPossibility, _ => negativity_of_isStrawsonUE rfl isStrawsonUE_modalPossibility
      not_holds_anti_modalPossibility
  | modalNecessity, _ | imperative, _ | generic, _ | freeRelative, _ =>
    negativity_of_isStrawsonUE rfl isStrawsonUE_necessityFamily not_holds_anti_necessityFamily
  | positiveAssertion, _ => negativity_of_isStrawsonUE rfl (fun _ ↦ monotone_id)
      not_holds_anti_positiveAssertion

/-- A context licenses free choice exactly when its operator does. -/
theorem licensesFreeChoice_iff : ∀ (c : LicensingContext) (h : c.HasOperator),
    c.LicensesFreeChoice ↔ (c.operator h).LicensesFreeChoice
  | modalPossibility, _ => iff_of_true trivial licensesFreeChoice_modalPossibility
  | modalNecessity, _ | imperative, _ | generic, _ | freeRelative, _ =>
    iff_of_true trivial licensesFreeChoice_necessityFamily
  | negation, _ | nobody, _ | universalRestrictor, _ | noRestrictor, _ | withoutClause, _
  | beforeClause, _ | clausalComparative, _ | tooTo, _ | denyVerb, _ | superordinateNegation, _
  | few, _ | atMost, _ | doubtVerb, _ | onlyFocus, _ | adversative, _ | superlative, _
  | conditionalAntecedent, _ | sinceTemporal, _ | positiveAssertion, _ => Iff.rfl

/-! ### The distributions that contain the named contexts -/

variable (c : LicensingContext) (d : Distribution)

/-- A context **admits** a distribution when it has a negativity and lies in the distribution. -/
def Admits : Prop := ∃ n ∈ c.negativity, (n, decide c.LicensesFreeChoice) ∈ d

instance : Decidable (c.Admits d) := inferInstanceAs (Decidable (∃ n ∈ _, _))

variable {c d}

theorem admits_iff (h : c.HasOperator) : c.Admits d ↔ (c.operator h).Admits d := by
  classical
  have hf : decide c.LicensesFreeChoice = decide (c.operator h).LicensesFreeChoice :=
    decide_eq_decide.2 (licensesFreeChoice_iff c h)
  simp [Admits, negativity_eq c h, Operator.Admits, hf]

/-- A context admits the weak negative polarity items exactly when its operator is downward
entailing and not upward entailing modulo presupposition. -/
theorem admits_weak_iff (h : c.HasOperator) : c.Admits .weak ↔ (c.operator h).LicensesWeak :=
  (admits_iff h).trans Operator.admits_weak_iff

/-- A context admits the negative polarity items of a strength exactly when its operator licenses
the weak items and holds the strength outright. -/
theorem admits_npi_iff (h : c.HasOperator) {s : Negation.Strength} :
    c.Admits (.npi s) ↔ (c.operator h).LicensesWeak ∧ (c.operator h).Holds s :=
  (admits_iff h).trans Operator.admits_npi_iff

/-- A question admits no distribution. -/
theorem not_admits_of_not_hasOperator (h : ¬ c.HasOperator) : ¬ c.Admits d := by
  cases c <;> first | exact absurd trivial h | simp [Admits, negativity]

/-- The contexts that the strengths of negation rank: all but the questions. -/
def ranked : Finset LicensingContext := Finset.univ.filter HasOperator

end LicensingContext

/-! ### The distributions with which an entry is compatible -/

/-- The named contexts that lie in a distribution. A question has no negativity and lies in
none. -/
def Distribution.region (d : Distribution) : Finset LicensingContext :=
  Finset.univ.filter (·.Admits d)

/-- An entry and a distribution are **compatible** when the distribution contains every ranked
context in which the sources attest the item and no context from which they exclude it. The two
agree wherever both say something: an entry on which the sources are silent is compatible with
every distribution, and an entry may be compatible with several distributions or with none. -/
def Compatible (e : PolarityItem) (d : Distribution) : Prop :=
  e.attested ∩ LicensingContext.ranked ⊆ Distribution.region d ∧
    Disjoint e.excluded (Distribution.region d)

instance (e : PolarityItem) (d : Distribution) : Decidable (e.Compatible d) :=
  inferInstanceAs (Decidable (_ ∧ _))

end PolarityItem
