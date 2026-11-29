module

public import Linglib.Pragmatics.Probabilistic.Preferences
public import Linglib.Pragmatics.Probabilistic.Recursion
public import Linglib.Semantics.Composition.Basic

/-!
# Utterances as derivations

The utterances a speaker chooses among are derivations of the sentence type in a language of
rules, and the denotation of an utterance is the proposition its derivation has for a value in a
structure. The listener sees a derivation only through this value: two derivations with the same
value are read alike by the literal listener and at every level of the recursion, whatever their
costs. The generator of the denotations pairs a derivation with the states of its proposition.

## Main definitions

* `RSA.denotation`: the proposition that the derivation of an utterance has for a value.

## Main results

* `RSA.literalListener_denotation_eq`: derivations of one value have one literal listener.
* `RSA.iterate_recurse_literalListener_denotation_eq`: and one listener at every level.

## Implementation notes

The alternatives are a family `form` of derivations, indexed by the type of utterances, and
`toProp` reads a value of the sentence type as a set of states. Nothing is assumed of where the
derivations come from, as in `ManySorted.Language.Deriv`.

## References

* [frank-goodman-2012]
* [bergen-levy-goodman-2016]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ManySorted ManySorted.Language

namespace RSA

universe u v w x

variable {T : Type u} {L : Language.{u, v} T} {It : T → Type w} {D : T → Type x} {t : T}
  {W U O : Type*} (M : L.Structure D) (ρ : ∀ {a : T}, It a → D a) (toProp : D t → Set W)
  (form : U → Deriv L It t)

/-- The denotation of an utterance: the proposition its derivation has for a value. -/
def denotation (u : U) : Set W := toProp ((form u).realize M ρ)

variable {M ρ toProp form} {u u' : U} {w : W}

theorem mem_generator_denotation :
    (u, w) ∈ generator (denotation M ρ toProp form) ↔ w ∈ toProp ((form u).realize M ρ) := .rfl

variable [MeasurableSpace W] [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]
  {μ : Measure W}

/-- Derivations of one value have one literal listener. -/
theorem literalListener_denotation_eq (h : (form u).realize M ρ = (form u').realize M ρ) :
    literalListener μ (denotation M ρ toProp form) u' =
      literalListener μ (denotation M ρ toProp form) u := by
  rw [listener_apply, listener_apply]
  congr 2
  funext w
  rw [truthful_apply_singleton, truthful_apply_singleton, denotation, denotation, h]

variable [Fintype W] [Fintype U] [MeasurableSpace O] [Countable O] [MeasurableSingletonClass O]
  {κ : Kernel W O} {b : O → Measure W} {α : ℝ} {C : U → ℝ}

/-- Derivations of one value have one listener at every level of the recursion, whatever their
costs. -/
theorem iterate_recurse_literalListener_denotation_eq
    (h : (form u).realize M ρ = (form u').realize M ρ) (n : ℕ) :
    (recurse μ κ b α C)^[n] (literalListener μ (denotation M ρ toProp form)) u' =
      (recurse μ κ b α C)^[n] (literalListener μ (denotation M ρ toProp form)) u :=
  iterate_recurse_apply_eq_of_apply_eq (literalListener_denotation_eq h).symm n

end RSA
