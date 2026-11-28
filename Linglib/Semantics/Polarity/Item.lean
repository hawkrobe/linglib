/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

/-!
# Polarity items

A *polarity item* is a lexical item whose distribution is restricted to certain contexts. An
entry holds the form of the item. Where a source attests an item and where it excludes it is
recorded by the judged sentences of `Data/Examples/`, and an entry does not classify the item:
the conditions under which a context licenses an item are the subject of
`Semantics/Polarity/Licensing.lean`.

## References

* [zwarts-1998]
* [haspelmath-1997]
-/

@[expose] public section

/-- The entry of a polarity-sensitive lexical item. -/
structure PolarityItem where
  /-- The surface form. -/
  form : String
