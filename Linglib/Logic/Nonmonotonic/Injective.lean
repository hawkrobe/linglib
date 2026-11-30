module

/-!
# Injective preferential models

A preferential model is *injective* when no two of its states carry the same world, so that its
order is an order on worlds. Not every preferential relation has an injective model. Freund
calls an injective model *standard* for a relation when the states minimal for a proposition
are exactly those whose worlds satisfy every consequence of it. Over a logically finite
language a preferential relation has an injective model exactly when every consequence of a
disjunction follows classically from the consequences of the two disjuncts together.

A model is *filtered* when any two states that satisfy a proposition without being minimal for
it have a state below both that satisfies it. A preferential relation is disjunctively rational
exactly when a standard filtered model defines it, and the standard model of a disjunctively
rational relation is ranked exactly when the relation is rational.

## TODO

* Injective and standard models as predicates on a preferential model.
* The characterization of the relations with an injective model, on finitely many worlds.
* Filtered models, and their equivalence with disjunctive rationality.
* The model whose states are the worlds under a preorder is injective.

## References

* [freund-1993]
* [kraus-lehmann-magidor-1990]
-/
