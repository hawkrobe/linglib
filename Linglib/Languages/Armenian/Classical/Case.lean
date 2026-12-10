module

public import Linglib.Syntax.Feature.Case.Basic

/-!
# Classical Armenian case

Classical Armenian has seven cases: nominative, accusative, genitive, dative, locative, ablative
and instrumental. The Universal Dependencies documentation for the language gives the same seven
values of its case feature, and notes that the vocative has no form of its own and is expressed by
the nominative. Blake gives the system as that of Proto-Indo-European without the vocative, and
as the seven-case stage of his inflectional case hierarchy, with an instrumental and an ablative
beside the six cases of Turkish.

## Main definitions

* `Armenian.Classical.Case`, `Armenian.Classical.Case.label`: the seven cases, and the comparative
  value each is named for.

## References

* [universal-dependencies-2024]
* [blake-1994]
* [blake-2001]
-/

@[expose] public section

namespace Armenian.Classical

/-- The seven cases. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The accusative. -/
  | acc
  /-- The genitive. -/
  | gen
  /-- The dative. -/
  | dat
  /-- The locative. -/
  | loc
  /-- The ablative. -/
  | abl
  /-- The instrumental. -/
  | inst
  deriving DecidableEq, Fintype, Repr

/-- The comparative value a case is named for. -/
def Case.label : Case → _root_.Case
  | nom => .nom
  | acc => .acc
  | gen => .gen
  | dat => .dat
  | loc => .loc
  | abl => .abl
  | inst => .inst

end Armenian.Classical
