module

public import Linglib.Syntax.Feature.Case.Basic

/-!
# Warndarang case

Warndarang, a language of northern Australia, has six cases: nominative, locative, ablative,
instrumental, allative and purposive. It has no genitive, no dative and no second core case,
ergative or accusative. Blake reports that bound pronouns encode subject, object and possessor,
that with the verb for giving the object series encodes the recipient, and that a verbal prefix
marks the object series as encoding a beneficiary.

## Main definitions

* `Warndarang.Case`, `Warndarang.Case.label`: the six cases, and the comparative value each is named for.

## References

* [blake-1994]
* [blake-2001]
-/

@[expose] public section

namespace Warndarang

/-- The six cases. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The locative. -/
  | loc
  /-- The ablative. -/
  | abl
  /-- The instrumental. -/
  | inst
  /-- The allative. -/
  | all
  /-- The purposive. -/
  | purp
  deriving DecidableEq, Fintype, Repr

/-- The comparative value a case is named for. -/
def Case.label : Case → _root_.Case
  | nom => .nom
  | loc => .loc
  | abl => .abl
  | inst => .inst
  | all => .all
  | purp => .purp

end Warndarang
