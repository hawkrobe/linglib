module

public import Linglib.Data.Examples.Gajewski2011
public import Linglib.Semantics.Polarity.Licensing
public import Linglib.Semantics.Polarity.Context.Attitude
public import Linglib.Semantics.Polarity.Context.Clause
public import Linglib.Semantics.Polarity.Context.Focus
public import Linglib.Semantics.Polarity.Context.Quantifier
public import Studies.Zwarts1998

/-!
# Gajewski (2011): Licensing strong NPIs

Weak negative polarity items such as *any* and *ever* occur under every downward entailing
operator, and under *only*, conditionals and adversatives, which are downward entailing only
modulo presupposition. Strong items such as *in weeks*, *either* and punctual *until* occur under
*no* and not under *at most five*, *only*, a conditional or an adversative. Zwarts's condition on
the strong items is anti-additivity. Gajewski's is downward entailment alone, checked on a richer
meaning: a weak item ignores the presupposition and the direct implicature of the operator over
it, and a strong item counts both. *At most five* is then excluded by its implicature and *only*
by its presupposition, and no property beyond downward entailment is used.

The two conditions come apart at *few*, which is downward entailing, not anti-additive, and
attested with strong items. On Gajewski's account *few* fails only through its implicature, and an
operator close enough to the end of its scale can be read with its stronger scale-mate left off,
in which case it has none. Close enough means *Intolerant*: false of each argument or of its
complement. Every anti-additive function that is not constant is Intolerant, and Intolerance is
Zwarts's consistency.

## Implementation notes

* The conditions of the paper are stated on constituents of a logical form and also cover
  intervention by an operator between the licenser and the item. Here they are read on the
  meaning of the licenser as a function of the position of the item, which is the case of a
  single licenser with nothing between.
* The licensers are the levels of the `licenser` column of the example data, and a prediction is
  stated for each on the function the library gives it.

## TODO

* The proportional reading of *few* is Intolerant and the cardinal reading is not, which the paper
  uses to exclude strong items from existential sentences. The library has one *few*.
* Strong items are reported bad in the restrictors of *every* and *no*, which the paper attributes
  to an existence presupposition. The library's *every* and *no* carry no presupposition in
  their restrictors and would license the strong items there.
* The paper leaves *fewer than one*, *exactly zero* and *fewer than a third* unexplained.

## References

* [gajewski-2011]
* [zwarts-1998]
* [von-fintel-1999]
* [chierchia-2004]
-/

@[expose] public section

namespace Gajewski2011

open PolarityItem Examples Negation Negation.Strength Quantifier

/-! ### Intolerance -/

section Intolerant

variable {B : Type*} [BooleanAlgebra B] {f : B → Prop}

/-- (81): a function is trivial when it is constant. -/
def Trivial (f : B → Prop) : Prop := (∀ x, f x) ∨ ∀ x, ¬f x

/-- (80): a function is Intolerant when, unless it is trivial, it is false of each element or of
its complement. -/
def Intolerant (f : B → Prop) : Prop := ¬Trivial f → ∀ x, ¬f x ∨ ¬f xᶜ

/-- An anti-additive function is Intolerant, Appendix 2. -/
theorem intolerant_of_antiAdditive (h : HasStrength f antiAdditive) : Intolerant f := by
  intro hn x
  by_contra hx
  rw [not_or, not_not, not_not] at hx
  have htop : f ⊤ := by
    have := (eq_iff_iff.1 (h x xᶜ)).2 hx
    rwa [sup_compl_eq_top] at this
  exact hn (.inl fun y ↦ (HasStrength.of_le (s := monotoneDecreasing) h (by decide)) le_top htop)

/-- Intolerance of a function that is not trivial is the consistency of [zwarts-1998]. -/
theorem intolerant_iff_consistent (hn : ¬Trivial f) :
    Intolerant f ↔ Zwarts1998.Consistent {x | f x} :=
  ⟨fun h x hc hx ↦ (h hn x).elim (· hx) (· hc), fun h _ x ↦ by
    by_contra hx
    rw [not_or, not_not, not_not] at hx
    exact h x hx.2 hx.1⟩

end Intolerant

/-! ### The judgments -/

open Context in
/-- What the account predicts of an item of a strength under a licenser, stated on the meaning of
the licenser as a function of the position of the item. A strong item counts the implicature of
a scalar licenser, its exhaustification against the next stronger scale-mate, and the
presupposition of a presupposing one. -/
def Predicted : Licenser → Examples.Strength → Prop
  | .no, .weak => LicensesWeak fun p : Predicate ↦ Det.no p.A
  | .no, .strong => LicensesStrong (fun p : Predicate ↦ Det.no p.A) fun p ↦ Det.no p.A
  | .atMostFive, .weak => LicensesWeak fun p : BoundedPredicate ↦ Det.atMost p.n p.A
  | .atMostFive, .strong => LicensesStrong (fun p : BoundedPredicate ↦ Det.atMost p.n p.A)
      fun p ↦ Det.exhaustified (Det.atMost p.n) {Det.atMost (p.n - 1)} p.A
  | .few, .weak => LicensesWeak fun p : FinitePredicate ↦ Det.few p.A
  | .few, .strong => LicensesStrong (fun p : FinitePredicate ↦ Det.few p.A)
      fun p ↦ Det.exhaustified Det.few {Det.no} p.A
  | .some, .weak => LicensesWeak fun p : Predicate ↦ Det.some p.A
  | .some, .strong => LicensesStrong (fun p : Predicate ↦ Det.some p.A) fun p ↦ Det.some p.A
  | .only, .weak => StrawsonLicensesWeak fun (p : Focus) (Q : p.ι → Set p.W) ↦
      Focus.only (· = ·) Set.univ Q p.x
  | .only, .strong => StrawsonLicensesStrong fun (p : Focus) (Q : p.ι → Set p.W) ↦
      Focus.only (· = ·) Set.univ Q p.x
  | .conditional, .weak => StrawsonLicensesWeak fun (p : Horizon) (A : Set p.W) ↦
      Conditional.horizonCounterfactual p.horizon A p.q
  | .conditional, .strong => StrawsonLicensesStrong fun (p : Horizon) (A : Set p.W) ↦
      Conditional.horizonCounterfactual p.horizon A p.q
  | .sorry, .weak => StrawsonLicensesWeak fun p : Attitude ↦
      Desire.BestWorlds.regret p.dox p.base p.g
  | .sorry, .strong => StrawsonLicensesStrong fun p : Attitude ↦
      Desire.BestWorlds.regret p.dox p.base p.g

section Cells

open Context

theorem weak_no : Predicted .no .weak :=
  ⟨(hasStrength_nobody_iff (s := .monotoneDecreasing)).2 (by decide), not_monotone_nobody⟩

theorem weak_atMost : Predicted .atMostFive .weak :=
  ⟨(hasStrength_atMost_iff (s := .monotoneDecreasing)).2 le_rfl, not_monotone_atMost⟩

theorem weak_few : Predicted .few .weak :=
  ⟨(hasStrength_few_iff (s := .monotoneDecreasing)).2 le_rfl, not_monotone_few⟩

theorem not_weak_some : ¬ Predicted .some .weak := fun h ↦ by
  obtain ⟨x, -, hx⟩ := h.1 ⟨Bool, Set.univ⟩ (Set.empty_subset Set.univ) ⟨true, trivial, trivial⟩
  exact hx

instance : ∀ ℓ s, Decidable (Predicted ℓ s)
  | .no, .weak => isTrue weak_no
  | .no, .strong => isTrue ⟨weak_no, weak_no.1⟩
  | .atMostFive, .weak => isTrue weak_atMost
  | .atMostFive, .strong => isFalse fun h ↦ not_hasStrength_atMostEnriched h.2
  | .few, .weak => isTrue weak_few
  | .few, .strong => isFalse fun h ↦ not_hasStrength_fewEnriched h.2
  | .some, .weak => isFalse not_weak_some
  | .some, .strong => isFalse fun h ↦ not_weak_some h.1
  | .only, .weak => isTrue ⟨isStrawsonDE_onlyFocus, not_isStrawsonUE_onlyFocus⟩
  | .only, .strong => isFalse fun h ↦ not_hasStrength_onlyFocus h.2
  | .conditional, .weak =>
    isTrue ⟨isStrawsonDE_conditionalAntecedent, not_isStrawsonUE_conditionalAntecedent⟩
  | .conditional, .strong => isFalse fun h ↦ not_hasStrength_conditionalAntecedent h.2
  | .sorry, .weak => isTrue ⟨isStrawsonDE_adversative, not_isStrawsonUE_adversative⟩
  | .sorry, .strong => isFalse fun h ↦ not_hasStrength_adversative h.2

end Cells

/-- The conditions are necessary: apart from *few*, an item is acceptable only where its
licenser meets the condition for its strength, downward entailment modulo presupposition for a
weak item and downward entailment with presupposition and direct implicature counted for a
strong one, (14), (15), (39)–(41). -/
theorem judgments_predicted :
    ∀ x : Example, ∀ ℓ ∈ x.licenser, ℓ ≠ .few → ∀ s ∈ x.strength,
      x.datum.judgment.band = .accepted → Predicted ℓ s := by
  decide +kernel

-- The conditions exclude each example the paper stars: its licenser fails the condition for the
-- strength of its item, (1), (7), (15b), (39)–(41).
theorem starred_excluded :
    ∀ x : Example, ∀ ℓ ∈ x.licenser, ∀ s ∈ x.strength,
      x.datum.judgment.band = .rejected → ¬ Predicted ℓ s := by
  decide +kernel

-- Every example names its licenser and the strength of its item, so none is left untested.
theorem covered : ∀ x : Example, x.licenser.isSome ∧ x.strength.isSome := by
  decide +kernel

/-- Strong items are attested under *few*, (16)–(18), whose enriched meaning is not downward
entailing, so the condition on strong items fails there as it stands. -/
theorem few_attested :
    ∀ x : Example, x.licenser = some .few →
      x.datum.judgment.band = .accepted ∧ Predicted .few .weak ∧ ¬ Predicted .few .strong := by
  decide +kernel

/-- With *no* left off its scale, (78), *few* has no direct implicature and licenses the strong
items. -/
theorem licensesStrong_few_truncated :
    LicensesStrong (fun p : Context.FinitePredicate ↦ Det.few p.A) fun p ↦ Det.few p.A :=
  licensesStrong_self_iff.2 weak_few

end Gajewski2011
