module

/-!
# Probabilistic consequence

The consequence relation of a probability function at a threshold is the relation the threshold
rules describe. At threshold one it is the relation of what holds with conditional probability
one.

Adams reads conditional assertions as demands for high conditional probability. A set of them
probabilistically entails an assertion when for every `ε` there is a `δ` such that every
probability function proper for them that gives each premise at least `1 - δ` gives the
conclusion at least `1 - ε`.

## TODO

* The threshold relation of a measure satisfies the family O.
* For each threshold strictly between zero and one, a probability function whose relation fails
  And.
* At threshold one the relation is preferential.
* Probabilistic entailment agrees with preferential entailment.

## References

* [adams-1975]
* [hawthorne-makinson-2007]
* [lehmann-magidor-1992]
-/
