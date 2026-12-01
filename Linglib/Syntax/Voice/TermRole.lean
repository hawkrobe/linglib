/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Clause.ArgumentRole

/-!
# Transitivity-related roles

Creissels's transitivity-related roles classify the nominal terms of a clause by their coding in
it. A and P are the terms of a transitive clause coded like the agent and the patient of a
prototypical transitive verb, and S is the term of an intransitive clause coded like the sole
argument of a monovalent verb. These are the core terms, and the three roles are the comparative
concepts S, A and P of alignment typology in Comrie's sense. A nominal term that is none of the
three is an oblique, written X.

A role is a property of a term in a construction, not of a participant: the perceiver of *see*
is the A of *the man saw the snake* and an oblique of *the snake was seen by the man*.

## Main definitions

* `Voice.TermRole`: the roles S, A, P and X.
* `Voice.TermRole.ofArgumentRole`: the role of a core term with a given comparative role, where
  both objects of a double-object construction are P.

## Implementation notes

`Voice.TermRole.ofArgumentRole` sends the recipient R and the theme T to P, which is Creissels's
double-P coding of a trivalent verb. A recipient coded as a dative or another oblique is not a
core term and has no image under the map; `ArgumentFrame.argumentRole` assigns R and T only to
the two objects of a double-object frame, so the composite never meets one.

## References

* [creissels-2024]
-/

@[expose] public section

namespace Voice

/-- The transitivity-related role of a nominal term, after [creissels-2024]: one of the core
roles S, A and P, or X for an oblique. -/
inductive TermRole where
  /-- The sole core term of an intransitive clause. -/
  | S
  /-- The agent-like core term of a transitive clause. -/
  | A
  /-- The patient-like core term of a transitive clause. -/
  | P
  /-- An oblique. -/
  | X
  deriving DecidableEq, Repr

/-- The transitivity-related role of a core term with a given comparative role. The recipient
and the theme of a double-object construction are both P. -/
def TermRole.ofArgumentRole : ArgumentRole → TermRole
  | .S => .S
  | .A => .A
  | .P | .R | .T => .P

end Voice
