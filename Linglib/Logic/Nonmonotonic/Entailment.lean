module

/-!
# Entailment from conditional assertions

A set of conditional assertions *preferentially entails* an assertion when every preferential
model that satisfies the set satisfies the assertion. The assertions so entailed form the least
preferential relation containing the set. Ranked models entail no more: an assertion satisfied
by every ranked model of the set is satisfied by every preferential model of it.

## TODO

* Satisfaction of a set of conditional assertions by a model, and preferential entailment.
* Preferential entailment as closure under the rules of system P.
* Entailment over ranked models agrees with preferential entailment.

## References

* [kraus-lehmann-magidor-1990]
* [lehmann-magidor-1992]
-/
