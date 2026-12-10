module

public import Linglib.Syntax.Feature.Case.Basic

/-!
# Irula case

Irula, a Dravidian language, has ten cases: the eight of Tamil, nominative, accusative,
genitive, dative, locative, ablative, instrumental and comitative, with a purposive and a
vocative. Blake gives the system, vocative aside, as the nine-case stage of his inflectional case
hierarchy.

## Main definitions

* `Irula.Case`, `Irula.Case.label`: the ten cases, and the comparative value each is
  named for.

## References

* [blake-1994]
* [blake-2001]
-/

@[expose] public section

namespace Irula

/-- The ten cases. -/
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
  /-- The comitative. -/
  | com
  /-- The purposive. -/
  | purp
  /-- The vocative. -/
  | voc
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
  | com => .com
  | purp => .purp
  | voc => .voc

end Irula
