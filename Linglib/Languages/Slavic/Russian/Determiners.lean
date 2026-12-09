module

public import Linglib.Syntax.Category.Determiner.Basic
public import Linglib.Languages.Slavic.Russian.Pronouns

/-!
# Russian demonstrative determiners

Russian has no articles. Its demonstratives *ètot* 'this', for something close to hand, and *tot*
'that', for something further removed, stand before a noun as well as alone, and before a noun they
are its determiners.

## References

* [wade-2020]
-/

@[expose] public section

namespace Russian.Determiners

/-- *ètot* (этот) 'this' before a noun, for something close to hand ([wade-2020] §126). -/
def ètot : DemonstrativePronoun :=
  { form := "ètot", ontology := .determiner, deixis := Pronouns.ètot.deixis }

/-- *tot* (тот) 'that' before a noun, for something further removed ([wade-2020] §126). -/
def tot : DemonstrativePronoun :=
  { form := "tot", ontology := .determiner, deixis := Pronouns.tot.deixis }

/-- The demonstrative determiners, masculine singular. -/
def allDemonstratives : List DemonstrativePronoun := [ètot, tot]

/-- The determiner inventory holds the demonstratives, there being no articles. -/
def inventory : Determiner.Inventory := allDemonstratives.map .demonstrative

end Russian.Determiners
