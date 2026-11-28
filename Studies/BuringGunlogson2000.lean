module

public import Linglib.Semantics.Questions.Bias
public import Linglib.Data.Examples.BuringGunlogson2000
public import Mathlib.Data.Fintype.Option

/-!
# Büring and Gunlogson 2000: aren't positive and negative polar questions the same?

This file formalizes Büring and Gunlogson's felicity conditions. Standard question
semantics gives *Is she left-handed?*, *Isn't she left-handed?* and *Is she right-handed?* one and
the same denotation, yet the three types are felicitous in different contexts: a positive question
is barred by compelling contextual evidence against its proposition, an inner-negation question
requires such evidence, and an outer-negation question is barred by evidence for it. The paper's
appendix derives all three from one proto-condition applied to the question's proposition, to its
negation, or negated in turn. Two morphosyntactic probes classify a question independently of those
judgements: the negative determiner, *kein* and *no* showing inner negation and *nicht ein* and
*not some* outer negation, and, following Ladd, the polarity item, a negative one forcing the
inner reading and a positive one the outer. Where an example has both, it is acceptable only if
they agree, and each starred example has them disagree.

The three question types are readings, `Option Polarity`: `none` is the paper's PPQ, and a
negative question is an inner-negation NPQ, `some .negative`, when the negation sits inside the
questioned proposition, and an outer-negation NPQ, `some .positive`, when it sits outside. The
contextual evidence a question type admits is a bias value, a set of signs of the `p` the
evidence supports.

## Main definitions

* `E`, `evidential` — the proto-condition and the evidence each question type admits
* `polarity`, `forces` — the reading a negative determiner shows and the reading a polarity item
  forces

## Implementation notes

* The reading an item forces is recorded as the paper states it, as a fact about the item, and is
  not derived from a theory of licensing: the paper offers only that outer negation is outside
  the questioned proposition and so unable to license.
* Examples with a polarity item and no negative determiner test neither probe against the other
  and are not covered.

## References

* [buring-gunlogson-2000]
* [ladd-1981]
* [hamblin-1973b]
-/

@[expose] public section

namespace BuringGunlogson2000

open Question
open Examples (Example)

/-! ### The evidence conditions -/

/-- The proto-condition on the proposition of polarity `s`: there is no compelling contextual
evidence against it. Evidence is compelling for a proposition when it would on its own justify
inferring it, and compelling against it when it is compelling for the opposite one. -/
def E (s : Polarity) : BiasValue := .minus (.negative * s)

/-- The evidence each question type admits, as one proto-condition applied three ways: a positive
question imposes it on its own proposition, an outer-negation question on the negation, and an
inner-negation question imposes its negation. -/
def evidential : Option Polarity → BiasValue
  | none => E .positive
  | some .negative => (E .positive)ᶜ
  | some .positive => E .negative

variable {ev : SignType}

/-- A positive question requires no compelling evidence against `p`. -/
theorem mem_evidential_none : ev ∈ evidential none ↔ ev ≠ -1 := by
  simp [evidential, E]

/-- An outer-negation question requires no compelling evidence for `p`. -/
theorem mem_evidential_outer : ev ∈ evidential (some .positive) ↔ ev ≠ 1 := by
  simp [evidential, E]

/-- An inner-negation question requires compelling evidence against `p`. -/
theorem mem_evidential_inner : ev ∈ evidential (some .negative) ↔ ev = -1 := by
  simp [evidential, E]

-- the proto-condition holds of a consistent body of evidence that does not support the opposite
-- proposition, which is what it is for the evidence not to be compelling against it
theorem bias_mem_E_iff {W : Type*} {F : Filter W} [F.NeBot] {p : Set W} (s : Polarity) :
    F.bias p ∈ E s ↔ (s • p)ᶜ ∉ F := by
  rw [E, bias_mem_minus_iff, mul_smul, Polarity.negative_smul_set]

/-- No two question types admit the same evidence, so the predicted synonymies of a Hamblin
denotation ([hamblin-1973b]) are not real. -/
theorem evidential_injective : Function.Injective evidential := by decide

/-! ### The morphosyntactic probes -/

/-- The polarity of the proposition a question with the determiner double-checks, (12): *nicht ein*
and *not some* leave the negation outside it, so it is positive; *kein* and *no* place it inside. -/
def polarity : Examples.Negation → Polarity
  | .kein | .no => .negative
  | .nichtEin | .notSome => .positive

/-- Whether the determiner also occurs in a declarative. The non-amalgamated forms do not, even
under rising intonation. -/
def DeclarativeOK : Examples.Negation → Prop
  | .kein | .no => True
  | .nichtEin | .notSome => False

instance : ∀ d : Examples.Negation, Decidable (DeclarativeOK d)
  | .kein | .no => inferInstanceAs (Decidable True)
  | .nichtEin | .notSome => inferInstanceAs (Decidable False)

/-- An outer-negation construal is confined to the syntactic category of interrogative: exactly the
determiners that fail in declaratives are the outer-negation ones. -/
theorem outer_is_interrogative_only (d : Examples.Negation) :
    polarity d = .positive ↔ ¬ DeclarativeOK d := by
  cases d <;> decide

/-- The reading a polarity item forces, (13): the negative polarity items *either* and *brauchen*
the inner-negation reading, and the positive polarity item *too* the outer-negation one. -/
def forces : Examples.Item → Polarity
  | .either | .brauchen => .negative
  | .too => .positive

/-- The probes agree, (14) and (16): a question with a negative determiner and a polarity item is
acceptable only if the reading the determiner shows is the one the item forces. -/
theorem probes_agree :
    ∀ x : Example, ∀ d ∈ x.negation, ∀ i ∈ x.item,
      x.datum.judgment.band = .accepted → polarity d = forces i := by
  decide +kernel

-- each starred combination of a determiner and an item has the probes disagree, (14), (16)
theorem starred_disagree :
    ∀ x : Example, ∀ d ∈ x.negation, ∀ i ∈ x.item,
      x.datum.judgment.band = .rejected → polarity d ≠ forces i := by
  decide +kernel

end BuringGunlogson2000
