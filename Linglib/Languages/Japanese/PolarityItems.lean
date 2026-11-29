module

public import Linglib.Semantics.Polarity.Item
public import Linglib.Languages.Japanese.Indefinites

/-!
# Japanese polarity items

The polarity items among the Japanese indefinites, typed by `PolarityItem`: *dare-mo* with
clausemate negation, a negative-concord item, and the free-choice *dare-demo*
([kratzer-shimoyama-2002]). Their forms are those of the series of `Japanese.Indefinites`.

## References

* [haspelmath-1997]
* [kratzer-shimoyama-2002]
* [shimoyama-2006]
* [shimoyama-2011]
* [watanabe-2004]
-/

@[expose] public section

namespace Japanese.PolarityItems

open PolarityItem

/-! ### NPI -/

/-- *dare-mo* (with clausemate negation) — n-word: *dare-mo ko-nakat-ta*
    'nobody came'. Requires clausemate sentential negation and is
    ungrammatical in weak-DE contexts like questions and conditionals, which
    take *dare-ka* or bare indeterminates instead ([shimoyama-2011]);
    [watanabe-2004] analyzes it as a negative-concord item.

    On the Hamblin-universal analysis of *-mo* ([shimoyama-2006],
    [kratzer-shimoyama-2002]; so also `Japanese.Determiners.dareMo`)
    *dare-mo…nai* is ∀ scoping over negation; the rival negative-indefinite
    tradition posits ¬∃
    (truth-conditionally equivalent under plain clausemate negation, teased
    apart by the scope diagnostics of [shimoyama-2011]). The affirmative
    *dare-mo* 'everyone' is the same wh + mo formation without negation. -/
def dareMo : PolarityItem :=
  { form := Indefinites.dareMo.form }

/-! ### FCI -/

/-- *dare-demo* — free choice item: *dare-demo dekiru* 'anyone can do it'.
    wh + demo (built on the additive/'even' particle *mo*); free choice and
    concessive-conditional uses ([kratzer-shimoyama-2002]). -/
def dareDemo : PolarityItem :=
  { form := Indefinites.dareDemo.form }

end Japanese.PolarityItems
