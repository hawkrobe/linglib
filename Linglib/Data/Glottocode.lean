/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

/-!
# Glottocodes

A dataset names a language by its Glottocode, so that rows of different datasets about one
language can be joined.

## Implementation notes

* The Glottocodes the data uses are the rows of the language table `Linglib/Data/languages.csv`,
  drawn from Glottolog, and each generator rejects a code that is not listed there. The generated
  module `Linglib/Data/Languages.lean` names each of them.

## References

* [hammarstrom-etal-2026]
-/

@[expose] public section

/-- A **Glottocode** is Glottolog's identifier for a language, such as `"stan1293"` for Standard
English. -/
abbrev Glottocode := String
