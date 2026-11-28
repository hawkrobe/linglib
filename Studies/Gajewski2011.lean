module

public import Linglib.Data.Examples.Gajewski2011
public import Linglib.Semantics.PolarityItem.LicensingContext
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
  operator of a named context, which is the case of a single licenser with nothing between.
* The examples with *some*, *most* and *all* are not linked, since no named context stands for
  the scope of an upward entailing quantifier.

## TODO

* The proportional reading of *few* is Intolerant and the cardinal reading is not, which the paper
  uses to exclude strong items from existential sentences. The context table has one *few*.
* Strong items are reported bad in the restrictors of *every* and *no*, which the paper attributes
  to an existence presupposition. The operators of those two contexts carry no presupposition
  here and admit the strong items.
* The paper leaves *fewer than one*, *exactly zero* and *fewer than a third* unexplained.

## References

* [gajewski-2011]
* [zwarts-1998]
* [von-fintel-1999]
* [chierchia-2004]
-/

@[expose] public section

namespace Gajewski2011

open PolarityItem Examples Negation Negation.Strength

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

/-- The distribution of the items of the strength that the paper assigns an example's item. -/
def distribution : Examples.Strength → Distribution
  | .weak => .weak
  | .strong => .strong

/-- The named context of each example's licenser. -/
def links : List (Datum × LicensingContext) :=
  [(ex14a, .nobody), (ex15a, .nobody), (ex14b, .atMost), (ex15b, .atMost),
    (ex16, .few), (ex17, .few), (ex18, .few),
    (ex39a, .onlyFocus), (ex39b, .onlyFocus), (ex39c, .onlyFocus), (ex39d, .onlyFocus),
    (ex40a, .conditionalAntecedent), (ex40b, .conditionalAntecedent),
    (ex40c, .conditionalAntecedent), (ex40d, .conditionalAntecedent),
    (ex41a, .adversative), (ex41b, .adversative), (ex41c, .adversative), (ex41d, .adversative)]

/-- Apart from *few*, an example is acceptable exactly when its context lies in the distribution
of its item: the weak items wherever the context is downward entailing modulo presupposition, the
strong items where it is still downward entailing with presupposition and direct implicature
counted, (14), (15), (39)–(41). -/
theorem judgments_predicted :
    ∀ p ∈ links, p.2 ≠ .few → ∀ s ∈ strength p.1,
      (p.1.judgment = .acceptable ↔ p.2.Admits (distribution s)) := by
  decide +kernel

/-- Strong items are attested under *few*, (16)–(18), whose enriched meaning is not downward
entailing. -/
theorem few_attested :
    ∀ p ∈ links, p.2 = .few →
      p.1.judgment = .acceptable ∧ p.2.Admits .weak ∧ ¬ p.2.Admits .strong := by
  decide +kernel

/-- An operator with its stronger scale-mates left off, (78): it keeps its meaning and has no
direct implicature. -/
def truncated : Operator → Operator
  | .scalar F => .classical F.toClassicalFamily
  | L => L

/-- With *no* left off its scale, *few* admits the strong items. -/
theorem admits_strong_truncated_few :
    (truncated (LicensingContext.few.operator (by decide))).Admits .strong :=
  Operator.admits_strong_iff.2
    ⟨⟨Operator.isStrawsonDE_of_holds_monotoneDecreasing
        (LicensingContext.holds_few_iff.2 le_rfl), LicensingContext.not_isStrawsonUE_few⟩,
      LicensingContext.holds_few_iff.2 le_rfl⟩

end Gajewski2011
