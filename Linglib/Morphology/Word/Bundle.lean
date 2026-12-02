/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Morphology.Word.Features
public import Linglib.Syntax.Feature.Bundle

/-!
# The agreement bundle of token features

Six of a token's features are features of an agreement bundle: person, clusivity, number,
gender, case and definiteness. The agreement bundle of a token's features keeps their values and
forgets the other features.

## Main definitions

* `Agreement.Bundle.ofFeatures`: the agreement bundle of a token's features.

## References

* [corbett-2006]
* [de-marneffe-zeman-2021]
-/

@[expose] public section

namespace Agreement.Bundle

/-- The agreement bundle of a token's features is their restriction to the six features of a
bundle. -/
def ofFeatures (f : Word.Features) : Bundle
  | .person => f .person
  | .clusivity => f .clusivity
  | .number => f .number
  | .gender => f .gender
  | .case => f .case
  | .definiteness => f .definiteness

end Agreement.Bundle
