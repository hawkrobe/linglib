module

public import Linglib.Semantics.Polarity.Item

/-!
# English polarity items

This file defines the English polarity-sensitive items as `PolarityItem` entries. The weak
negative polarity items *any*, *ever*, *yet*, *anymore*, *at all*, *in the least*, *a single*
and *whatsoever* are licensed by any downward-entailing operator; the strong ones, *lift a
finger*, *budge an inch*, *in years*, *until* and additive *either*, need an anti-additive
licenser, and Gajewski shows that *either* is out under *only* although *only* is Strawson
anti-additive. *Any* and the free relatives *whatever*, *whoever* and *whichever* have free choice
readings. The positive polarity items are blocked by clausal negation: *someone*, *already* and
*rather* also by the other anti-additive operators but not by *at most five* (Ladusaw, Szabolcsi),
and *too* (the positive counterpart of *either*), *somewhat*, *tons of* and *awfully* at least by
clausal negation. The idioms *wild horses*, *all the tea in China*, *a ten-foot pole* and *in a
million years* are Israel's maximizer negative polarity items and *at the drop of a hat*, *in a
jiffy*, *for a pittance* and *for a song* his minimizer positive ones; his classification of the
items by force, quantity and propositional role is the matter of `Studies/Israel2001.lean`. The
entries are tested against cited judgments in the studies of the papers that report them: *any*
and *ever* in `Studies/Chierchia2013.lean` and `Studies/KadmonLandman1993.lean`, and *someone* in
`Studies/Szabolcsi2004.lean`.

## Main definitions

* `English.PolarityItems.items`: the entries.

## Implementation notes

An entry records the form of an item and no class. The classes named above are those of the
sources, and the studies that test them state them. Where a source attests or excludes an item
is in its examples, the rows of `Data/Examples/`.

## References

* [ladusaw-1979]
* [van-rooy-2003a]
* [israel-2011]
* [gajewski-2011]
* [chierchia-2006]
* [rullmann-2003]
* [ladd-1981]
* [szabolcsi-2004]
* [vanderwouden-1997]
-/

@[expose] public section

namespace English.PolarityItems

open PolarityItem

/-! ### Weak NPIs -/

/-- *any*, the prototypical negative polarity and free choice item ([chierchia-2006]). -/
def any : PolarityItem :=
  { form := "any" }

/-- *ever*, a temporal negative polarity item. It stands in a polar question, *Have you ever been
to China?*, and in a constituent question, *Who has ever been to China?* ([van-rooy-2003a] (9b),
(8b)). -/
def ever : PolarityItem :=
  { form := "ever" }

/-- *yet*, a temporal negative polarity item. -/
def yet : PolarityItem :=
  { form := "yet" }

/-- *anymore*, a temporal negative polarity item. -/
def anymore : PolarityItem :=
  { form := "anymore" }

/-- *at all*, a degree negative polarity item. -/
def atAll : PolarityItem :=
  { form := "at all" }

/-- *in the least*, a degree negative polarity item. -/
def inTheLeast : PolarityItem :=
  { form := "in the least" }

/-- *a single*, an emphatic existential negative polarity item. -/
def aSingle : PolarityItem :=
  { form := "a single" }

/-- *whatsoever*, an emphatic post-nominal negative polarity item. -/
def whatsoever : PolarityItem :=
  { form := "whatsoever" }

/-! ### Strong NPIs -/

/-- *lift a finger*, an idiomatic minimizer needing an anti-additive licenser. It stands under
negation, *John didn't lift a finger to help Mary*, in a polar question, *Did John lift a finger to
help Mary?*, and in a constituent question, *Who lifted a finger to help Mary?*
([van-rooy-2003a] (26a), (12a), (12b)). -/
def liftAFinger : PolarityItem :=
  { form := "lift a finger" }

/-- *budge an inch*, an idiomatic minimizer needing an anti-additive licenser. -/
def budgeAnInch : PolarityItem :=
  { form := "budge an inch" }

/-- *in years*, a temporal strong negative polarity item. -/
def inYears : PolarityItem :=
  { form := "in years" }

/-- *until*, a temporal strong negative polarity item in its punctual use. -/
def until_ : PolarityItem :=
  { form := "until" }

/-- Additive *either* ([rullmann-2003], [gajewski-2011]), out under the Strawson anti-additive
*only*: *\*Only John likes pancakes, either* ([gajewski-2011] p. 120). -/
def either : PolarityItem :=
  { form := "either" }

/-- *one bit*, which needs clausal negation: *The men weren't one bit happy about these facts*
([zwarts-1998] (21)). -/
def oneBit : PolarityItem :=
  { form := "one bit" }

/-! ### Free choice items -/

/-- *whatever*, a free-relative free choice item. -/
def whatever : PolarityItem :=
  { form := "whatever" }

/-- *whoever*, a free-relative free choice item. -/
def whoever : PolarityItem :=
  { form := "whoever" }

/-- *whichever*, a free-relative free choice item. -/
def whichever : PolarityItem :=
  { form := "whichever" }

/-! ### Positive polarity items -/

/-- *someone*, a positive polarity item out in the immediate scope of a clausemate anti-additive
operator, *\*John didn't call someone*, *\*No one called someone*, *\*John came to the party
without someone*, and fine below *at most five*, *At most five boys called someone*
([szabolcsi-2004] (10)–(13); [vanderwouden-1997]). -/
def someone : PolarityItem :=
  { form := "someone" }

/-- *already*, a temporal positive polarity item, blocked under *no one* and not under *few* or *at
most three*, *\*No one has already finished his exam* ([ladusaw-1979]). -/
def already : PolarityItem :=
  { form := "already" }

/-- *too*, an additive positive polarity item, the positive counterpart of *either*
([ladd-1981]). -/
def too : PolarityItem :=
  { form := "too" }

/-- *somewhat*, a degree positive polarity item. -/
def somewhat : PolarityItem :=
  { form := "somewhat" }

/-- *rather*, a positive polarity item, blocked under *no one* and not under *few* or *at most
three*, *\*No one would rather be in Cleveland* ([ladusaw-1979]). -/
def rather : PolarityItem :=
  { form := "rather" }

/-- *tons of*, an emphatic positive polarity item, as in *She has tons of friends.* -/
def tonsOf : PolarityItem :=
  { form := "tons of" }

/-- *awfully*, an emphatic positive polarity item, as in *I was awfully depressed.* -/
def awfully : PolarityItem :=
  { form := "awfully" }

/-! ### Maximizer NPIs -/

/-- *wild horses*, an idiomatic maximizer negative polarity item, as in *Wild horses couldn't
keep me away.* -/
def wildHorses : PolarityItem :=
  { form := "wild horses" }

/-- *all the tea in China*, an idiomatic maximizer negative polarity item, as in *I wouldn't do
it for all the tea in China.* -/
def allTheTeaInChina : PolarityItem :=
  { form := "all the tea in China" }

/-- *a ten-foot pole*, an idiomatic maximizer negative polarity item, as in *I wouldn't touch it
with a ten-foot pole.* -/
def aTenFootPole : PolarityItem :=
  { form := "a ten-foot pole" }

/-- *in a million years*, an idiomatic maximizer negative polarity item, as in *I wouldn't marry
that woman in a million years.* -/
def inAMillionYears : PolarityItem :=
  { form := "in a million years" }

/-! ### Minimizer PPIs -/

/-- *at the drop of a hat*, an idiomatic minimizer positive polarity item, as in *He'd quit at the
drop of a hat.* -/
def atTheDropOfAHat : PolarityItem :=
  { form := "at the drop of a hat" }

/-- *in a jiffy*, an idiomatic minimizer positive polarity item, as in *We'll be back in a
jiffy.* -/
def inAJiffy : PolarityItem :=
  { form := "in a jiffy" }

/-- *for a pittance*, an idiomatic minimizer positive polarity item, as in *He got Madonna to
play for peanuts.* -/
def forAPittance : PolarityItem :=
  { form := "for a pittance" }

/-- *for a song*, an idiomatic minimizer positive polarity item, as in *He bought that painting
for a song.* -/
def forASong : PolarityItem :=
  { form := "for a song" }

/-! ### The entries -/

/-- The polarity items. -/
def items : List PolarityItem :=
  [any, ever, yet, anymore, atAll, inTheLeast, aSingle, whatsoever, liftAFinger, budgeAnInch,
    inYears, until_, either, oneBit, whatever, whoever, whichever, someone, already, too, somewhat,
    rather, tonsOf, awfully, wildHorses, allTheTeaInChina, aTenFootPole, inAMillionYears,
    atTheDropOfAHat, inAJiffy, forAPittance, forASong]

end English.PolarityItems
