module

public import Linglib.Languages.Dutch.PolarityItems
public import Linglib.Languages.English.PolarityItems
public import Linglib.Languages.German.PolarityItems
public import Linglib.Semantics.Polarity.Context.Quantifier
public import Linglib.Data.Examples.Zwarts1998
public import Linglib.Data.Examples.Readers
public import Linglib.Data.Examples.Gloss
public import Linglib.Semantics.Negation.Strength.Basic
public import Linglib.Semantics.Negation.Strength.Ideal

/-!
# Zwarts (1998): Three types of polarity

Zwarts sorts negative polarity items by where they occur. Dutch *hoeven* 'need' and *kunnen
velen* 'can abide' and German *brauchen* 'need' and *ausstehen können* 'can stand' occur under *at
most n*, *few*, *no one*, and *none of*, and are *weak*. Dutch *ook maar iets* 'anything at all'
and *bijster* 'very' and German *auch nur irgendetwas* and *sonderlich* occur only under the last
two, and are *strong*. English *one bit* and Dutch *mals* 'tender' occur only with the negative
adverb, and are *superstrong*. His laws identify the three types by the functions that the
contexts denote, as necessary conditions: a weak item needs a monotone decreasing context, a strong
item an anti-additive one, and a superstrong item an antimorphic one. Each example names its item
and its negative expression, and the laws are tested on the expression as a function. *At most n*
and *few* are monotone decreasing but not anti-additive, and *no* is anti-additive but not
antimorphic, so each acceptable example has an expression of the strength its item requires, and
each starred example lacks it.

The functions are classified through the quantifiers they are built from. A quantifier is a set of
elements of a Boolean algebra. It is a *quasi-ideal* if it contains a join exactly when it contains
both elements, *consistent* if it never contains an element together with its complement, and
*complete* if it always contains one of the two. A *prime ideal* is a quasi-ideal that contains an
element exactly when it does not contain the complement, which is to be consistent and complete.
Membership in a quasi-ideal is an anti-additive function and membership in a prime ideal an
antimorphic one, and the prime ideals in this sense are the prime ideals of the order.

## References

* [zwarts-1998]
-/

@[expose] public section

namespace Zwarts1998

open PolarityItem Examples

/-- The strength that Zwarts's laws require of the context of an item, (23): monotone decreasing
for a weak item, anti-additive for a strong one, antimorphic for a superstrong one. The items of
(1) and (3) are weak, those of (2) and (4) strong, and those of (21) and (22) superstrong. -/
def required : Item → Negation.Strength
  | .hoeven | .kunnenVelen | .brauchen | .ausstehenKoennen => .monotoneDecreasing
  | .ookMaarIets | .bijster | .auchNurIrgendetwas | .sonderlich => .antiAdditive
  | .oneBit | .mals => .antimorphic

open Context Quantifier in
/-- The negative expression of an example has a strength of negation: a quantified subject as a
function of its scope, and the negative adverb as complement. -/
def Holds : Expression → Negation.Strength → Prop
  | .atMost, s => ∀ p : BoundedPredicate, Negation.HasStrength (Det.atMost p.n p.A) s
  | .few, s => ∀ p : FinitePredicate, Negation.HasStrength (Det.few p.A) s
  | .noOne, s | .noneOf, s | .no, s | .notOne, s =>
    ∀ p : Predicate, Negation.HasStrength (Det.no p.A) s
  | .not, s => ∀ α : Type, Negation.HasStrength (compl : Set α → Set α) s

open Context in
instance : ∀ q s, Decidable (Holds q s)
  | .atMost, _ => decidable_of_iff _ hasStrength_atMost_iff.symm
  | .few, _ => decidable_of_iff _ hasStrength_few_iff.symm
  | .noOne, _ | .noneOf, _ | .no, _ | .notOne, _ => decidable_of_iff _ hasStrength_nobody_iff.symm
  | .not, s => isTrue fun _ ↦ Negation.hasStrength_compl s

/-- The laws are necessary conditions, (23): an item is acceptable only where the negative
expression has the strength the item requires, (1)–(4), (21) and (22). -/
theorem judgments_predicted :
    ∀ x : Example, ∀ q ∈ x.expression, ∀ i ∈ x.item,
      x.datum.judgment.band = .accepted → Holds q (required i) := by
  decide +kernel

-- The laws exclude each example the paper stars: its negative expression lacks the strength its
-- item requires, (2a), (2c), (4a), (4c), (21a), (21b), (22a), (22b).
theorem starred_excluded :
    ∀ x : Example, ∀ q ∈ x.expression, ∀ i ∈ x.item,
      x.datum.judgment.band = .rejected → ¬ Holds q (required i) := by
  decide +kernel

-- Every example names its negative expression and its item, so none is left untested.
theorem covered : ∀ x : Example, x.expression.isSome ∧ x.item.isSome := by
  decide +kernel

open Dutch.PolarityItems German.PolarityItems English.PolarityItems in
/-- The lexical entry of an item, with its words as printed. -/
def entry : Item → PolarityItem × List String
  | .hoeven => (hoeven, ["hoeven"])
  | .kunnenVelen => (kunnenVelen, ["kunnen", "velen"])
  | .ookMaarIets => (ookMaarIets, ["ook", "maar", "iets"])
  | .bijster => (bijster, ["bijster"])
  | .brauchen => (brauchen, ["brauchen"])
  | .ausstehenKoennen => (ausstehenKoennen, ["ausstehen", "können"])
  | .auchNurIrgendetwas => (auchNurIrgendetwas, ["auch", "nur", "irgendetwas"])
  | .sonderlich => (sonderlich, ["sonderlich"])
  | .oneBit => (oneBit, ["one", "bit"])
  | .mals => (mals, ["mals"])

-- The words of the item of each example occur in the example and in the form of its entry.
theorem items_attested :
    ∀ x : Example, ∀ i ∈ x.item, ∀ w ∈ (entry i).2,
      w.toList ∈ Gloss.tokens x.datum.primaryText ∧
        w.toList <:+: (entry i).1.form.toList := by
  decide +kernel

/-! ### Quantifiers on a Boolean algebra

Zwarts's quantifiers are sets of elements of a Boolean algebra, and his classes of them are the
strengths of negation read on membership. -/

section Quantifier

open Negation Negation.Strength

variable {B : Type*} [BooleanAlgebra B] {Q : Set B}

/-- (44): a quasi-ideal contains a join exactly when it contains both elements. -/
def IsQuasiIdeal (Q : Set B) : Prop := ∀ X Y, X ⊔ Y ∈ Q ↔ X ∈ Q ∧ Y ∈ Q

/-- (62): a consistent quantifier does not contain an element together with its complement. -/
def Consistent (Q : Set B) : Prop := ∀ X, Xᶜ ∈ Q → X ∉ Q

/-- (76): a complete quantifier contains an element or its complement. -/
def Complete (Q : Set B) : Prop := ∀ X, X ∉ Q → Xᶜ ∈ Q

/-- (81): a prime ideal is a quasi-ideal that contains an element exactly when it does not contain
the complement. -/
def IsPrimeIdeal (Q : Set B) : Prop := IsQuasiIdeal Q ∧ ∀ X, X ∈ Q ↔ Xᶜ ∉ Q

theorem isQuasiIdeal_iff_hasStrength : IsQuasiIdeal Q ↔ HasStrength (· ∈ Q) antiAdditive :=
  forall₂_congr fun _ _ ↦ eq_iff_iff.symm

-- the second clause of (81) is consistency together with completeness
theorem forall_mem_iff_compl_notMem :
    (∀ X, X ∈ Q ↔ Xᶜ ∉ Q) ↔ Consistent Q ∧ Complete Q :=
  ⟨fun h ↦ ⟨fun X hc hX ↦ (h X).1 hX hc, fun X hX ↦ by_contra fun hc ↦ hX ((h X).2 hc)⟩,
    fun ⟨hc, hk⟩ X ↦ ⟨fun hX hXc ↦ hc X hXc hX, fun h ↦ by_contra fun hX ↦ h (hk X hX)⟩⟩

theorem isPrimeIdeal_iff_hasStrength : IsPrimeIdeal Q ↔ HasStrength (· ∈ Q) antimorphic :=
  and_congr isQuasiIdeal_iff_hasStrength <| forall_congr' fun X ↦ by
    rw [eq_iff_iff, compl_iff_not]
    tauto

/-- Zwarts's prime ideals are the prime ideals of the Boolean algebra. -/
theorem isPrimeIdeal_iff_exists_isPrime :
    IsPrimeIdeal Q ↔ ∃ I : Order.Ideal B, I.IsPrime ∧ ↑I = Q :=
  isPrimeIdeal_iff_hasStrength.trans <| hasStrength_antimorphic_iff_exists_isPrime.trans <|
    exists_congr fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ Set.ext fun X ↦ (h X).symm, fun h _ ↦ h ▸ Iff.rfl⟩

end Quantifier

end Zwarts1998
