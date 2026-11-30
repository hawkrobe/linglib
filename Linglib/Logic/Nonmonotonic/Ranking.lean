module

/-!
# Ranking functions

A ranking function assigns each world a degree of surprise, an ordinal that is zero for some
world, and each nonempty proposition the least degree of its worlds. It ranks the worlds, so it
defines a rational consequence relation: `ψ` follows from `φ` when the least degree of
`φ ∩ ψᶜ` exceeds that of `φ`.

## TODO

* Ranking functions and the consequence relation of one.
* Conditionalization of a ranking function.
* The relation of a ranking function is rational.

## References

* [spohn-1988]
* [goldszmidt-pearl-1996]
-/
