module

/-!
# Rules of threshold consequence

A probability function `p` and a threshold `t` define a consequence relation: `x` follows from
`a` when the probability of `x` conditional on `a` is at least `t`. Such relations satisfy
reflexivity, right weakening and left equivalence, and for every threshold strictly between
zero and one some probability function violates And, Or, cautious monotonicity and cut.

Hawthorne's family O holds the closure conditions tailored to them. It keeps reflexivity, right
weakening and left equivalence, takes very cautious monotony, from `a |~ x ∧ y` to
`a ∧ x |~ y`, and weakens Or and And: a consequence of `a ∧ b` and of `a ∧ ¬b` is a consequence
of `a`, and from `a |~ x` and `a ∧ ¬y |~ y` follows `a |~ x ∧ y`. In the presence of the other
rules the weak Or is Or restricted to incompatible premises.

## TODO

* The family O as a predicate on a consequence relation, below the cumulative relations in
  strength on And and Or and incomparable with them on cut.
* Every preferential relation satisfies the family.
* The preface and lottery conditions, which depend on the threshold.

## References

* [hawthorne-makinson-2007]
-/
