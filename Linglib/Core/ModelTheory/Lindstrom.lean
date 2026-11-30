module

public import Mathlib.ModelTheory.Bundled

/-!
# Lindström generalized quantifiers

`[UPSTREAM]` candidate. A generalized quantifier over a language `L`, in Lindström's sense, is a
class of `L`-structures closed under isomorphism, which is the same thing as a set of isomorphism
types. Taking it to be `Set (Quotient equivSetoid)` makes the invariance Mostowski imposed on
quantifiers hold by construction, and makes the Boolean operations he defines on quantifiers those
of `Set`: the complement is outer negation.

## Implementation notes

Lindström takes classes of relational structures of a finite type; here `L` may have function
symbols and infinitely many symbols, which costs nothing since isomorphism invariance is the only
condition. His type `⟨2⟩` is `Language.graph`. Structures may be empty, as throughout mathlib's
model theory, while his satisfaction relation runs over assignments in `|𝔄|^ω`, which presupposes
a nonempty domain.

## References

* [lindstrom-1966]
* [mostowski-1957]
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language

open CategoryTheory
open scoped FirstOrder

/-- A Lindström quantifier over `L` is a class of `L`-structures closed under `L`-isomorphism, given
as the set of isomorphism types of its members. -/
abbrev LindstromQuantifier (L : Language.{u, v}) : Type (max u v (w + 1)) :=
  Set (Quotient (equivSetoid.{u, v, w} (L := L)))

namespace LindstromQuantifier

variable {L : Language.{u, v}} {M N : Bundled.{w} L.Structure}

theorem is_equiv_invariant (Q : LindstromQuantifier.{u, v, w} L) (h : Nonempty (M ≃[L] N)) :
    ⟦M⟧ ∈ Q ↔ ⟦N⟧ ∈ Q := by
  rw [Quotient.sound h]

end LindstromQuantifier

end FirstOrder.Language
