module

public import Linglib.Syntax.Feature.Case.Basic

/-!
# Tarascan case

Tarascan, also called Purépecha, has six cases: nominative, accusative, genitive, locative,
instrumental and comitative. It has no dative and no ablative. Blake reports that the language
has no indirect object, the recipient and the beneficiary being expressed in the accusative, and
that the locative covers source and goal as well as location.

## Main definitions

* `Tarascan.Case`, `Tarascan.Case.label`: the six cases, and the comparative value each is
  named for.

## References

* [blake-1994]
* [blake-2001]
-/

@[expose] public section

namespace Tarascan

/-- The six cases. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The accusative. -/
  | acc
  /-- The genitive. -/
  | gen
  /-- The locative. -/
  | loc
  /-- The instrumental. -/
  | inst
  /-- The comitative. -/
  | com
  deriving DecidableEq, Fintype, Repr

/-- The comparative value a case is named for. -/
def Case.label : Case → _root_.Case
  | nom => .nom
  | acc => .acc
  | gen => .gen
  | loc => .loc
  | inst => .inst
  | com => .com

end Tarascan
