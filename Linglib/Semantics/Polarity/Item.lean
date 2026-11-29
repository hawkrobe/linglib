/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

/-!
# Polarity items

A *polarity item* is a lexical item whose distribution is restricted to certain contexts. A
*negative polarity item*, such as English *any*, is acceptable under negation and not in the
corresponding affirmative sentence. A *positive polarity item*, such as *already* or *some*, shows
the reverse pattern.

Examples [ladusaw-1979]: p. 1 (1); p. 1 (2); p. 1 (3); p. 1 (4)

Negative quantifiers, adverbs such as *rarely* and quantifiers such as *few* also license negative
polarity items.

Examples [ladusaw-1979]: p. 111 (35); p. 111 (37); p. 111 (40c)

The item must be in the scope of its licenser and follow it.

Examples [ladusaw-1979]: p. 111 (34); p. 111 (38); p. 111 (40d)

An entry holds the form of an item and does not classify it. The contexts that accept an item are
recorded by judged sentences, and what those contexts have in common is stated as a condition on
the contexts.

## References

* [ladusaw-1979]
* [zwarts-1998]
* [haspelmath-1997]
-/

@[expose] public section

/-- The **entry** of a polarity item holds its form. -/
structure PolarityItem where
  /-- The surface form. -/
  form : String
