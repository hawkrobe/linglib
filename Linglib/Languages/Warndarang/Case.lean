module

public import Linglib.Syntax.Feature.Case.Basic

/-!
# Warndarang case

Warndarang, a language of northern Australia, has six cases. Heath lists the suffixes that make
up the case system: a zero nominative, the ablative *-wala*, the instrumental *-miri*, the
allative *-ñiyi*, the purposive *-ni* and the locative *-yaŋa*. The nominative marks the subjects
of intransitive and transitive clauses, direct objects and indirect objects. There is no genitive
case: the possessor is a nominative noun phrase followed by a pronominal possessive
postposition. Transitive verb complexes distinguish subject from object, and auxiliary verbs and
a benefactive prefix on the verb specify the role of the object further.

Blake cites the inventory as one whose gaps on his inflectional case hierarchy, the genitive, the
dative and a second core case, are covered by bound pronouns.

## Main definitions

* `Warndarang.Case`, `Warndarang.Case.label`: the six cases, and the comparative value each is
  named for.

## References

* [heath-1980]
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
