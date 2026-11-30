module

/-!
# Plausibility measures

A plausibility measure in the sense of Friedman and Halpern assigns each set of worlds an
element of a partially ordered set with a least and a greatest element, monotonically in the
set. Probability measures, possibility measures, ranking functions and preferential orderings
are instances. A default *if `φ` then `ψ`* holds when `φ ∩ ψ` is more plausible than
`φ ∩ ψᶜ`, or `φ` has the least plausibility. Friedman and Halpern give a condition on a
plausibility measure that is necessary for the rules of system P to be sound, and a further
condition under which the rules are complete.

## TODO

* Plausibility measures and the consequence relation of one.
* The condition for soundness of system P.
* Orderings of worlds, ranking functions and probability measures as plausibility measures.

## References

* [friedman-halpern-1998]
-/
