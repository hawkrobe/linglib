/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

/-!
# Polarity items

A *polarity item* is a lexical item whose distribution is restricted to certain contexts. English
*any* is acceptable under negation and not in the plain affirmative sentence, and *already* and
*some* show the reverse pattern.

Examples [ladusaw-1979]: p. 1 (1); p. 1 (2); p. 1 (3); p. 1 (4)

An item like *any*, which needs a negative context, is a *negative polarity item*, and an item
like *already*, which is at home outside one, is a *positive polarity item*.

Negation is not the only context that licenses a negative polarity item: a negative quantifier,
an adverb like *rarely* and a quantifier like *few* license one too.

Examples [ladusaw-1979]: p. 111 (35); p. 111 (37); p. 111 (40c)

The item must also stand in the scope of its licenser and after it.

Examples [ladusaw-1979]: p. 111 (34); p. 111 (38); p. 111 (40d)

An entry holds the form of an item and does not classify it. Which contexts accept an item is
recorded by judged sentences like these, and what the accepting contexts have in common is stated
as a condition on the contexts.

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
