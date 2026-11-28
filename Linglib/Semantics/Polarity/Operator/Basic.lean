/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Presupposition.Strawson
public import Linglib.Semantics.Exhaustification.Antiexhaustive
public import Linglib.Semantics.Polarity.Distribution
public import Linglib.Semantics.Polarity.Basic

/-!
# Operators over a polarity item

A construction places an *operator* over the position of a polarity item: the meaning of the
construction as a function of what stands in that position. It is given as a family of maps
indexed by whatever the construction leaves open, such as the model, a restrictor, a bound, or an
accessibility relation. An operator carries what a lexical item can add to a map. A *classical*
operator is a map between Boolean algebras and nothing more. A *scalar* operator is such a map
together with its meaning enriched by its *direct implicature*, its exhaustification against its
stronger scale-mates. A *Strawsonian* operator is von Fintel's map into trivalent propositions,
which carries a presupposition. The remaining kind is a *modal* operator. Whether an operator
licenses an item is a property that it has or lacks, and an operator that licenses nothing, such
as the one over a positive assertion, is an operator all the same.

An operator is judged on three meanings. Modulo presupposition, it *licenses the weak items* when
it is downward entailing and not upward entailing as well. With its presupposition counted, its
meaning *holds* a strength of negation outright. With its direct implicature counted as well, its
enriched meaning holds a strength. Its *negativity* records the first fact and the greatest
strength of each of the other two. Entailment modulo presupposition is the weaker comparison, so
a strength held outright is held modulo presupposition. An operator *admits* a distribution when
the context it makes, its negativity together with whether it licenses free choice, lies in the
distribution.

## Main definitions

* `PolarityItem.Operator`: the four kinds of operator.
* `PolarityItem.Operator.exhaustified`: the meaning of an operator above the exhaustivity operator,
  with its direct implicature added.
* `PolarityItem.Operator.Holds`, `PolarityItem.Operator.IsStrawsonDE`,
  `PolarityItem.Operator.IsStrawsonUE`, `PolarityItem.Operator.IsStrawsonAntiAdditive`: a strength
  that an operator holds outright, and downward entailment, upward entailment and
  anti-additivity modulo presupposition.
* `PolarityItem.Operator.LicensesWeak`: downward entailing and not upward entailing modulo
  presupposition, von Fintel's condition with the exclusion that Bylinina and Nouwen add.
* `PolarityItem.Operator.plain`, `PolarityItem.Operator.enriched`: the greatest strength the
  meaning holds outright, and the greatest its enriched meaning holds.
* `PolarityItem.Operator.LicensesByStrengthening`, `PolarityItem.Operator.LicensesFreeChoice`:
  the two routes of licensing. A downward-entailing operator licenses by strengthening, after
  Kadmon and Landman, and a modal operator licenses by free choice, after Chierchia.
* `PolarityItem.Operator.negativity`, `PolarityItem.Operator.Admits`: the negativity of a
  operator, and the distributions that contain the context it makes.

## Main statements

* `PolarityItem.Operator.licensesByStrengthening_iff`: widening the domain strengthens under a
  operator exactly when the operator is downward entailing modulo presupposition.

## Implementation notes

* Each account of licensing reads one of the three meanings. The weak items read the first, as
  von Fintel has it. The items of a strength, and what excludes a positive polarity item, read the
  second, as Gajewski's appendix on standard entailment and van der Wouden and Szabolcsi state
  it. On this reading presuppositional operators such as *only* and *regret* do not license the
  items of any strength and rescue a positive polarity item instead of blocking it. The strong
  items of Gajewski's later account read the third and ask only for downward entailment there.
* A constant map is downward entailing, and a constantly true map is anti-additive. The
  requirement that an operator of the weak items not be upward entailing as well excludes them,
  since a map that is monotone in both directions modulo presupposition takes a single value at
  comparable arguments where it is defined (`Presupposition.isStrawsonUE_and_isStrawsonDE_iff`).
* A question is not an operator. It is downward entailing only in the domain of a wh-phrase, and
  whether it hosts an item does not follow the strength that the item requires. Van Rooy ties the
  use of an item in a question to the expectations of the questioner, through the entropy of the
  question under the questioner's prior, which is a condition on a use of the question.

## References

* [ladusaw-1979]
* [vanderwouden-1997]
* [szabolcsi-2004]
* [von-fintel-1999]
* [gajewski-2011]
* [zwarts-1998]
* [bylinina-nouwen-2018]
* [icard-2012]
* [kadmon-landman-1993]
* [chierchia-2006]
* [van-rooy-2003a]
-/

@[expose] public section

namespace PolarityItem

open Presupposition Exhaustification

namespace Operator

/-- A family of operators between bounded lattices, indexed by what a construction leaves open. -/
structure ClassicalFamily where
  /-- What the construction leaves open. -/
  Param : Type 1
  /-- The lattice the item's position ranges over. -/
  Dom : Param → Type
  /-- The lattice of the result. -/
  Cod : Param → Type
  /-- The domain is a Boolean algebra. -/
  [boolDom : ∀ p, BooleanAlgebra (Dom p)]
  /-- The codomain is a Boolean algebra. -/
  [boolCod : ∀ p, BooleanAlgebra (Cod p)]
  /-- The operator at each parameter. -/
  op : ∀ p, Dom p → Cod p

attribute [instance] ClassicalFamily.boolDom ClassicalFamily.boolCod

/-- A family of operators into trivalent propositions, indexed by what a construction leaves
open. -/
structure PresupposingFamily where
  /-- What the construction leaves open. -/
  Param : Type 1
  /-- The lattice the item's position ranges over. -/
  Dom : Param → Type
  /-- The worlds of the trivalent propositions. -/
  W : Param → Type
  /-- The domain is a Boolean algebra. -/
  [boolDom : ∀ p, BooleanAlgebra (Dom p)]
  /-- The operator at each parameter. -/
  op : ∀ p, Dom p → W p → Trivalent

attribute [instance] PresupposingFamily.boolDom

/-- A family of modal operators over worlds, indexed by what a construction leaves open. -/
structure ModalFamily where
  /-- What the construction leaves open. -/
  Param : Type 1
  /-- The worlds. -/
  W : Param → Type
  /-- The operator at each parameter. -/
  op : ∀ p, Set (W p) → Set (W p)

/-- A family of operators on a scale with stronger scale-mates. Each operator is paired with its
meaning enriched by its direct implicature, which is its exhaustification against those
scale-mates ([gajewski-2011]'s `O` with `ALT-1`). -/
structure ScalarFamily extends ClassicalFamily where
  /-- The operator exhaustified against its stronger scale-mates, at each parameter. -/
  exhaustified : ∀ p, Dom p → Cod p

end Operator

/-- The operator that a construction places over the position of a polarity item. It is
classical, scalar with its enrichment, a map into trivalent propositions, or modal. -/
inductive Operator : Type 2 where
  | classical (F : Operator.ClassicalFamily)
  | scalar (F : Operator.ScalarFamily)
  | strawson (F : Operator.PresupposingFamily)
  | modal (F : Operator.ModalFamily)

namespace Operator

/-- The meaning of an operator above the exhaustivity operator. A scalar operator takes the meaning
of its enriched operators, and any other operator keeps its own meaning. -/
def exhaustified : Operator → Operator
  | .scalar F => .classical { F.toClassicalFamily with op := F.exhaustified }
  | L => L

/-- An operator *holds* a strength of negation outright when every operator in its family has it.
An operator into trivalent propositions holds the strength on its truth set, and a scalar operator
holds it on its plain meaning. -/
def Holds : Operator → Negation.Strength → Prop
  | .classical F, s | .scalar ⟨F, _⟩, s => ∀ p, Negation.HasStrength (F.op p) s
  | .strawson F, s => ∀ p, Negation.HasStrength (fun x ↦ Trivalent.posExt (F.op p x)) s
  | .modal F, s => ∀ p, Negation.HasStrength (F.op p) s

/-- An operator is Strawson downward entailing when every operator in its family is downward
entailing modulo its presupposition. -/
def IsStrawsonDE : Operator → Prop
  | .classical F | .scalar ⟨F, _⟩ => ∀ p, Antitone (F.op p)
  | .strawson F => ∀ p, Presupposition.IsStrawsonDE (F.op p)
  | .modal F => ∀ p, Antitone (F.op p)

/-- An operator is Strawson anti-additive when every operator in its family is anti-additive
modulo its presupposition ([gajewski-2007]). An operator without a presupposition is Strawson
anti-additive exactly when it is anti-additive. -/
def IsStrawsonAntiAdditive : Operator → Prop
  | .classical F | .scalar ⟨F, _⟩ => ∀ p, Negation.HasStrength (F.op p) .antiAdditive
  | .strawson F => ∀ p, Presupposition.IsStrawsonAntiAdditive (F.op p)
  | .modal F => ∀ p, Negation.HasStrength (F.op p) .antiAdditive

/-- An operator is Strawson upward entailing when every operator in its family is upward entailing
modulo its presupposition. A constant operator is both upward and downward entailing. -/
def IsStrawsonUE : Operator → Prop
  | .classical F | .scalar ⟨F, _⟩ => ∀ p, Monotone (F.op p)
  | .strawson F => ∀ p, Presupposition.IsStrawsonUE (F.op p)
  | .modal F => ∀ p, Monotone (F.op p)

/-- An operator *licenses the weak items* when it is downward entailing and not upward entailing
modulo presupposition. Downward entailment modulo presupposition is [von-fintel-1999]'s condition,
and the exclusion of operators that are upward entailing as well is [bylinina-nouwen-2018]'s
(53). -/
def LicensesWeak (L : Operator) : Prop := L.IsStrawsonDE ∧ ¬ L.IsStrawsonUE

section OfOperator

variable {σ P : Type} [BooleanAlgebra σ] [BooleanAlgebra P] {f : σ → P} {s : Negation.Strength}

/-- The classical operator of a single operator over the position of a polarity item. -/
def ofFun (f : σ → P) : Operator :=
  .classical { Param := PUnit, Dom := fun _ ↦ σ, Cod := fun _ ↦ P, op := fun _ ↦ f }

/-- A single operator licenses the weak items exactly when it is monotone decreasing and not
monotone. -/
theorem licensesWeak_ofFun_iff : (ofFun f).LicensesWeak ↔ Antitone f ∧ ¬Monotone f :=
  ⟨fun h ↦ ⟨h.1 ⟨⟩, fun hm ↦ h.2 fun _ ↦ hm⟩, fun h ↦ ⟨fun _ ↦ h.1, fun hm ↦ h.2 (hm ⟨⟩)⟩⟩

theorem holds_ofFun_iff : (ofFun f).Holds s ↔ Negation.HasStrength f s :=
  ⟨fun h ↦ h ⟨⟩, fun h _ ↦ h⟩

@[simp] theorem exhaustified_ofFun : (ofFun f).exhaustified = ofFun f := rfl

end OfOperator

/-- An operator *licenses by strengthening* when widening the domain of an existential strengthens
the result under each of its operators. That is, the existential over the wider domain entails,
modulo presupposition, the existential over the narrower domain ([kadmon-landman-1993]). -/
def LicensesByStrengthening : Operator → Prop
  | .classical F | .scalar ⟨F, _⟩ => ∀ p (E : Type) (P : E → F.Dom p) ⦃D D' : Finset E⦄,
      D ⊆ D' → F.op p (D'.sup P) ≤ F.op p (D.sup P)
  | .strawson F => ∀ p (E : Type) (P : E → F.Dom p) ⦃D D' : Finset E⦄,
      D ⊆ D' → strawsonEntails (F.op p (D'.sup P)) (F.op p (D.sup P))
  | .modal F => ∀ p (E : Type) (P : E → Set (F.W p)) ⦃D D' : Finset E⦄,
      D ⊆ D' → F.op p (D'.sup P) ≤ F.op p (D.sup P)

/-- A modal operator *licenses free choice* when the antiexhaustified existential is consistent
under one of its operators, over a domain of at least two possible witnesses
([chierchia-2006]). -/
def LicensesFreeChoice : Operator → Prop
  | .modal F => ∃ p, ∃ (E : Type) (P : E → Set (F.W p)) (D : Finset E), 1 < D.card ∧
      (antiExh (fun S ↦ F.op p (⋃ a ∈ S, P a)) D).Nonempty
  | .classical _ | .scalar _ | .strawson _ => False

variable {L : Operator} {s t : Negation.Strength}

theorem Holds.of_le (h : L.Holds t) (hst : s ≤ t) : L.Holds s := by
  cases L with
  | classical F | strawson F | modal F => exact fun p ↦ (h p).of_le hst
  | scalar F => exact fun p ↦ (h p).of_le hst

/-- A Strawson anti-additive operator is Strawson downward entailing. -/
theorem IsStrawsonAntiAdditive.isStrawsonDE (h : L.IsStrawsonAntiAdditive) : L.IsStrawsonDE := by
  cases L with
  | classical F | modal F =>
    exact fun p ↦ Negation.HasStrength.of_le (s := .monotoneDecreasing) (h p) (by decide)
  | scalar F =>
    exact fun p ↦ Negation.HasStrength.of_le (s := .monotoneDecreasing) (h p) (by decide)
  | strawson F => exact fun p ↦ (h p).isStrawsonDE

theorem isStrawsonDE_of_holds_monotoneDecreasing (h : L.Holds .monotoneDecreasing) :
    L.IsStrawsonDE := by
  cases L with
  | classical F => exact fun p ↦ h p
  | scalar F => exact fun p ↦ h p
  | strawson F => exact fun p ↦ Presupposition.IsStrawsonDE.of_antitone_posExt (h p)
  | modal F => exact fun p ↦ h p

/-- Widening the domain strengthens under every operator of an operator exactly when the operator
is downward entailing modulo presupposition. -/
theorem licensesByStrengthening_iff : L.LicensesByStrengthening ↔ L.IsStrawsonDE := by
  classical
  rcases L with F | ⟨F, _⟩ | F | _
  all_goals exact ⟨fun h p a b hab ↦ by
          simpa [sup_eq_left.2 hab] using h p _ id (Finset.subset_insert b {a}),
        fun h p _ _ _ _ hD ↦ h p (Finset.sup_mono hD)⟩

/-- An operator that holds the anti-additive strength outright is anti-additive modulo
presupposition: entailment modulo presupposition is the weaker comparison. -/
theorem IsStrawsonAntiAdditive.of_holds (h : L.Holds .antiAdditive) :
    L.IsStrawsonAntiAdditive := by
  cases L with
  | classical F => exact fun p ↦ h p
  | scalar F => exact fun p ↦ h p
  | strawson F => exact fun p ↦ Presupposition.IsStrawsonAntiAdditive.of_posExt (h p)
  | modal F => exact fun p ↦ h p

/-- An operator that is downward entailing outright and not upward entailing modulo presupposition
licenses the weak items. -/
theorem LicensesWeak.of_holds (h : L.Holds .monotoneDecreasing) (hn : ¬ L.IsStrawsonUE) :
    L.LicensesWeak :=
  ⟨isStrawsonDE_of_holds_monotoneDecreasing h, hn⟩

/-- An operator that holds a strength and none above it holds exactly the strengths up to it. -/
theorem holds_iff_le {s₀ : Negation.Strength} (h : L.Holds s₀)
    (hn : ∀ s, s₀ < s → ¬ L.Holds s) : L.Holds s ↔ s ≤ s₀ :=
  ⟨fun hs ↦ not_lt.mp fun hlt ↦ hn s hlt hs, fun hs ↦ h.of_le hs⟩

theorem not_holds_of_not_holds_monotoneDecreasing (h : ¬ L.Holds .monotoneDecreasing) :
    ¬ L.Holds s :=
  fun hs ↦ h (hs.of_le bot_le)

/-! ### The strengths of an operator

The strengths that an operator holds form a lower set of the chain of strengths, so the set is
determined by its greatest element, taken in the chain extended by a least element that stands
for no strength. The same holds of its enriched meaning. -/

open scoped Classical in
/-- The greatest strength of negation that an operator holds outright, its presupposition counted,
or `⊥` if it holds none. -/
noncomputable def plain (L : Operator) : WithBot Negation.Strength :=
  (Finset.univ.filter fun s : Negation.Strength ↦ L.Holds s).sup (↑)

/-- The greatest strength of negation that the enriched meaning of an operator holds, or `⊥` if it
holds none. -/
noncomputable def enriched (L : Operator) : WithBot Negation.Strength := L.exhaustified.plain

theorem coe_le_plain_iff : (s : WithBot Negation.Strength) ≤ L.plain ↔ L.Holds s := by
  classical
  unfold plain
  rw [Finset.le_sup_iff (WithBot.bot_lt_coe _)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, WithBot.coe_le_coe]
  exact ⟨fun ⟨_, ht, hst⟩ ↦ ht.of_le hst, fun h ↦ ⟨s, h, le_rfl⟩⟩

theorem coe_le_enriched_iff :
    (s : WithBot Negation.Strength) ≤ L.enriched ↔ L.exhaustified.Holds s :=
  coe_le_plain_iff

end Operator

/-! ### Licensing -/

namespace Operator

variable {L : Operator} {s s₀ : Negation.Strength}

/-- An operator that holds exactly the strengths up to `s₀` holds `s₀` as its greatest. -/
theorem plain_eq_coe (h : ∀ s, L.Holds s ↔ s ≤ s₀) : L.plain = s₀ := by
  refine le_antisymm ?_ (coe_le_plain_iff.2 ((h s₀).2 le_rfl))
  cases ht : L.plain with
  | bot => exact bot_le
  | coe t => exact WithBot.coe_le_coe.2 ((h t).1 (coe_le_plain_iff.1 ht.ge))

theorem plain_eq_bot (h : ∀ s : Negation.Strength, ¬ L.Holds s) : L.plain = ⊥ := by
  cases ht : L.plain with
  | bot => rfl
  | coe t => exact absurd (coe_le_plain_iff.1 ht.ge) (h t)

/-- The enriched meaning of an operator with no scale-mates is its meaning. -/
theorem enriched_eq_plain (h : L.exhaustified = L) : L.enriched = L.plain := by
  rw [enriched, h]

variable (L) (d : Distribution)

open scoped Classical in
/-- The negativity of an operator: whether it licenses the weak items, the greatest strength its
meaning holds and the greatest strength its enriched meaning holds. -/
noncomputable def negativity : Negativity := ⟨decide L.LicensesWeak, L.plain, L.enriched⟩

@[simp] theorem negativity_strawsonDE : L.negativity.strawsonDE = true ↔ L.LicensesWeak := by
  simp [negativity]

@[simp] theorem negativity_plain : L.negativity.plain = L.plain := rfl

@[simp] theorem negativity_enriched : L.negativity.enriched = L.enriched := rfl

open scoped Classical in
/-- An operator **admits** a distribution when the context it makes lies in the distribution. -/
def Admits : Prop := (L.negativity, decide L.LicensesFreeChoice) ∈ d

variable {L d} {d' : Distribution} {F : ClassicalFamily}

theorem Admits.mono (h : L.Admits d) (hd : d ≤ d') : L.Admits d' := IsConcreteLE.le_iff.1 hd h

@[simp] theorem admits_sup : L.Admits (d ⊔ d') ↔ L.Admits d ∨ L.Admits d' := by
  simp [Admits]

@[simp] theorem admits_inf : L.Admits (d ⊓ d') ↔ L.Admits d ∧ L.Admits d' := by
  simp [Admits]

/-- The weak negative polarity items are admitted exactly by the operators that are downward
entailing and not upward entailing modulo presupposition. -/
@[simp] theorem admits_weak_iff : L.Admits .weak ↔ L.LicensesWeak := by
  simp [Admits]

/-- The negative polarity items of a strength are admitted exactly by the operators that license
the weak items and hold the strength outright. -/
@[simp] theorem admits_npi_iff : L.Admits (.npi s) ↔ L.LicensesWeak ∧ L.Holds s := by
  simp [Admits, coe_le_plain_iff]

/-- A presupposing operator admits the items of a strength when its truth sets have the strength
and one of its operators is not upward entailing. -/
theorem admits_npi_strawson {F : PresupposingFamily}
    (h : ∀ p, Negation.HasStrength (fun x ↦ Trivalent.posExt (F.op p x)) s)
    (hn : ∃ p, ¬ Presupposition.IsStrawsonUE (F.op p)) : (strawson F).Admits (.npi s) :=
  have hh : (strawson F).Holds s := h
  admits_npi_iff.2 ⟨.of_holds (hh.of_le bot_le) fun hu ↦ hn.elim fun p hp ↦ hp (hu p), hh⟩

theorem not_admits_npi_strawson {F : PresupposingFamily}
    (h : ∃ p, ¬ Negation.HasStrength (fun x ↦ Trivalent.posExt (F.op p x)) s) :
    ¬ (strawson F).Admits (.npi s) :=
  fun hc ↦ h.elim fun p hp ↦ hp ((admits_npi_iff.1 hc).2 p)

/-- The strong negative polarity items are admitted exactly by the operators that license the
weak items and whose enriched meaning is downward entailing outright ([gajewski-2011]). -/
@[simp] theorem admits_strong_iff :
    L.Admits .strong ↔ L.LicensesWeak ∧ L.exhaustified.Holds .monotoneDecreasing := by
  simp [Admits, coe_le_enriched_iff]

/-- The positive polarity items of a strength are admitted exactly by the operators that do not
hold it. -/
@[simp] theorem admits_ppi_iff : L.Admits (.ppi s) ↔ ¬ L.Holds s := by
  simp [Admits, coe_le_plain_iff]

/-- The free choice items are admitted exactly by the operators that license free choice. -/
@[simp] theorem admits_fci_iff : L.Admits .fci ↔ L.LicensesFreeChoice := by
  simp [Admits]

/-- An operator of the weak items admits the positive polarity items of a strength exactly where
it does not admit the negative polarity items of that strength. This is the mirror image of
[vanderwouden-1997]'s table of distributions. -/
theorem admits_ppi_iff_not_admits_npi (hw : L.LicensesWeak) :
    L.Admits (.ppi s) ↔ ¬ L.Admits (.npi s) := by
  simp [hw]

/-- An operator with no scale-mates admits the strong items exactly where it admits the items of
the weakest strength: without a direct implicature, the condition of [gajewski-2011] is downward
entailment with the presupposition counted. -/
theorem admits_strong_iff_admits_npi (h : L.exhaustified = L) :
    L.Admits .strong ↔ L.Admits (.npi .monotoneDecreasing) := by
  rw [admits_strong_iff, admits_npi_iff, h]

end Operator

end PolarityItem

/-! ### The polarity of a clause as an operator -/

open PolarityItem

/-- The negativity of a clause of polarity `s`: a positive clause has no negativity, and a negative
clause is the context of clausal negation, which holds every strength. -/
def Polarity.negativity : Polarity → PolarityItem.Negativity
  | .positive => ⊥
  | .negative => .ofStrength .antimorphic

/-- The polarity `s` admits a distribution when the distribution contains a clause of that
polarity. A positive clause is in the distribution of no negative polarity item, and a negative
clause is in the distribution of no positive polarity item. -/
def Polarity.Admits (s : Polarity) (d : PolarityItem.Distribution) : Prop :=
  (s.negativity, false) ∈ d

instance (s : Polarity) (d : PolarityItem.Distribution) : Decidable (s.Admits d) :=
  inferInstanceAs (Decidable (_ ∈ d))

theorem Polarity.not_admits_positive_iff {d : PolarityItem.Distribution} :
    ¬ Polarity.positive.Admits d ↔ d.IsNPI := .rfl

theorem Polarity.not_admits_negative_iff {d : PolarityItem.Distribution} :
    ¬ Polarity.negative.Admits d ↔ d.IsPPI := .rfl

namespace PolarityItem.Operator

variable (W : Type) (s : Polarity)

/-- The operator that a clause of polarity `s` over the worlds `W` is: the identity on
propositions when `s` is positive and the complement when it is negative. -/
def ofPolarity : Operator := .ofFun fun q : Set W ↦ s • q

variable {W s}

private theorem negativity_eq_mk {L : Operator} {w : Bool} {a b : WithBot Negation.Strength}
    (hw : L.LicensesWeak ↔ w = true) (hp : L.plain = a) (he : L.enriched = b) :
    L.negativity = ⟨w, a, b⟩ := by
  classical
  subst hp he
  cases w <;> simp_all [Operator.negativity]

/-- The negativity of the operator of a polarity is the negativity of the polarity. -/
theorem negativity_ofPolarity [Nonempty W] : (ofPolarity W s).negativity = s.negativity := by
  have hne : (Set.univ : Set W) ≠ ∅ := Set.univ_nonempty.ne_empty
  cases s
  · have hH : ¬(ofPolarity W .positive).Holds .monotoneDecreasing := fun h ↦
      hne (Set.subset_empty_iff.1 (h ⟨⟩ (Set.empty_subset Set.univ)))
    have hp := plain_eq_bot (L := ofPolarity W .positive) fun _ ↦
      not_holds_of_not_holds_monotoneDecreasing hH
    exact negativity_eq_mk
      (iff_of_false (fun hw ↦ (licensesWeak_ofFun_iff.1 hw).2 fun _ _ h ↦ h)
        Bool.false_ne_true) hp hp
  · have hH (r : Negation.Strength) : (ofPolarity W .negative).Holds r := fun _ ↦
      Negation.HasStrength.of_le (t := .antimorphic)
        ⟨fun _ _ ↦ Set.compl_union _ _, fun _ ↦ rfl⟩ le_top
    have hp := plain_eq_coe (L := ofPolarity W .negative) (s₀ := .antimorphic) fun r ↦
      ⟨fun _ ↦ r.le_antimorphic, fun _ ↦ hH r⟩
    exact negativity_eq_mk
      (iff_of_true (licensesWeak_ofFun_iff.2 ⟨hH .monotoneDecreasing ⟨⟩, fun hm ↦
        hne (Set.subset_empty_iff.1 (by simpa using hm (Set.empty_subset Set.univ)))⟩) rfl)
      hp hp

/-- The operator of a polarity admits a distribution exactly when the polarity admits it. -/
theorem admits_ofPolarity_iff [Nonempty W] {d : Distribution} :
    (ofPolarity W s).Admits d ↔ s.Admits d := by
  have hf : ¬(ofPolarity W s).LicensesFreeChoice := id
  simp [Admits, negativity_ofPolarity, Polarity.Admits, hf]

end PolarityItem.Operator
