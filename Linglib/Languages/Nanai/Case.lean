module

public import Linglib.Syntax.Feature.Case.Basic

/-!
# Nanai case

Nanai, a Tungusic language, has seven cases: nominative, accusative, dative, locative, ablative,
instrumental and allative. It has no genitive. Blake reports that the possessor relation is
expressed by a bound pronoun that cross-references the possessor, and gives the system as one
whose gap on his inflectional case hierarchy a bound pronoun accounts for.

## Main definitions

* `Nanai.Case`, `Nanai.Case.label`: the seven cases, and the comparative value each is
  named for.

## References

* [blake-1994]
* [blake-2001]
-/

@[expose] public section

namespace Nanai

/-- The seven cases. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The accusative. -/
  | acc
  /-- The dative. -/
  | dat
  /-- The locative. -/
  | loc
  /-- The ablative. -/
  | abl
  /-- The instrumental. -/
  | inst
  /-- The allative. -/
  | all
  deriving DecidableEq, Fintype, Repr

/-- The comparative value a case is named for. -/
def Case.label : Case → _root_.Case
  | nom => .nom
  | acc => .acc
  | dat => .dat
  | loc => .loc
  | abl => .abl
  | inst => .inst
  | all => .all

end Nanai
