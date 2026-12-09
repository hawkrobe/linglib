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

/-- The demonstrative determiners are the demonstratives used before a noun, *ètot* and *tot*. -/
def allDemonstratives : List DemonstrativePronoun :=
  Pronouns.demonstratives.filter (.DET ∈ ·.cats)

/-- The determiner inventory holds the demonstratives, there being no articles. -/
def inventory : Determiner.Inventory := allDemonstratives.map .demonstrative

end Russian.Determiners
