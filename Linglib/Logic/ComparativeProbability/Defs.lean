module

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Defs.Unbundled

/-!
# Qualitative probability

Comparative probability reads a relation `r a b` on a Boolean algebra `α` as "`a` is at
least as likely as `b`". This file states the axioms of the subject as unbundled mixin
classes on such a relation, in the style of `IsTrans`, and collects de Finetti's system, the
standard base of comparative probability that Kraft, Pratt and Seidenberg and Scott build
on, as the class `IsQualitativeProbability`: `⊥` is not at least as likely as `⊤`, every
event is at least as likely as `⊥`, and the relation is total, transitive and qualitatively
additive (`a ≿ b ↔ a \ b ≿ b \ a`). Monotonicity follows from these axioms.

## Main definitions

* `ComparativeProbability.IsLikelihoodMono`, `ComparativeProbability.IsQualitativeAdditive`,
  `ComparativeProbability.IsNontrivial`, `ComparativeProbability.IsComplementReversing`: the axiom
  mixins on a relation.
* `ComparativeProbability.IsQualitativeProbability`: de Finetti's axioms on a relation.

## Main results

* `ComparativeProbability.IsQualitativeAdditive.toIsComplementReversing`: qualitative additivity
  implies complement reversal, via `bᶜ \ aᶜ = a \ b` (`compl_sdiff_compl`).
* `ComparativeProbability.IsQualitativeProbability.toIsLikelihoodMono`: a qualitative probability is
  monotone.

## References

* [kraft-pratt-seidenberg-1959]
* [scott-1964]
-/

@[expose] public section

namespace ComparativeProbability

variable {α : Type*} [BooleanAlgebra α]

/-! ### The axioms as mixins -/

/-- A relation is monotone when every event is at least as likely as its subevents. -/
class IsLikelihoodMono (r : α → α → Prop) : Prop where
  mono : ∀ a b : α, a ≤ b → r b a

/-- A relation reverses complements when `a ≽ b` gives `bᶜ ≽ aᶜ`. -/
class IsComplementReversing (r : α → α → Prop) : Prop where
  rel_compl_compl : ∀ a b : α, r a b → r bᶜ aᶜ

/-- A relation is qualitatively additive when `a ≽ b` holds exactly when `a \ b ≽ b \ a`. This
is de Finetti's additivity axiom with the common part `a ⊓ b` cancelled from both sides;
`rel_sup_sup_right_iff` recovers the axiom as printed. -/
class IsQualitativeAdditive (r : α → α → Prop) : Prop where
  rel_iff_sdiff : ∀ a b : α, r a b ↔ r (a \ b) (b \ a)

/-- A relation is non-trivial when `⊥` is not at least as likely as `⊤`. -/
class IsNontrivial (r : α → α → Prop) : Prop where
  bot_not_ge_top : ¬ r ⊥ ⊤

export IsLikelihoodMono (mono)
export IsComplementReversing (rel_compl_compl)
export IsQualitativeAdditive (rel_iff_sdiff)

/-- Qualitative additivity implies complement reversal. -/
instance (priority := 100) IsQualitativeAdditive.toIsComplementReversing
    {r : α → α → Prop} [h : IsQualitativeAdditive r] : IsComplementReversing r where
  rel_compl_compl a b hab := by
    rw [h.rel_iff_sdiff bᶜ aᶜ, compl_sdiff_compl, compl_sdiff_compl]
    exact (h.rel_iff_sdiff a b).mp hab

/-! ### Qualitative probabilities -/

/-- A **qualitative probability** on a Boolean algebra `α` is a relation `r`, read "`a` is at
least as likely as `b`", satisfying de Finetti's axioms as [scott-1964] lists them (p. 246):
`⊥` is not at least as likely as `⊤`, every event is at least as likely as `⊥`, any two events
compare, `r` is transitive, and `r` is qualitatively additive, which is axiom (v) with the
common part of the two sides cancelled (`rel_sup_sup_right_iff`). -/
class IsQualitativeProbability (r : α → α → Prop) : Prop
    extends IsNontrivial r, Std.Total r, IsTrans α r, IsQualitativeAdditive r where
  /-- Every event is at least as likely as `⊥`. Use the lemma `rel_bot`. -/
  rel_bot' : ∀ a, r a ⊥

/-- A qualitative probability is monotone. -/
instance (priority := 100) IsQualitativeProbability.toIsLikelihoodMono {r : α → α → Prop}
    [IsQualitativeProbability r] : IsLikelihoodMono r where
  mono a b h := by
    rw [rel_iff_sdiff (r := r), sdiff_eq_bot_iff.mpr h]; exact IsQualitativeProbability.rel_bot' _

instance (priority := 100) IsQualitativeProbability.toIsPreorder {r : α → α → Prop}
    [IsQualitativeProbability r] : IsPreorder α r where

variable {r : α → α → Prop}

theorem rel_bot [IsLikelihoodMono r] (a : α) : r a ⊥ := mono _ _ bot_le

theorem top_rel [IsLikelihoodMono r] (a : α) : r ⊤ a := mono _ _ le_top

end ComparativeProbability
