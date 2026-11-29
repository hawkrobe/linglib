module

public import Linglib.Core.Relation.SetRel
public import Mathlib.Tactic.DeriveFintype

/-!
# The family of sentences

The family of sentences of an atomic sentence is the sentence itself, its negative and
interrogative variants, the sentence as the complement of an epistemic possibility modal and as
the antecedent of a conditional. A content of the sentence projects when the embedded members
still carry it.

Each member evaluates its sentence along a relation on worlds: the accessibility relation of the
modal for the modal member, and the identity for the others. The image of a context under that
relation is the context in which the member evaluates the sentence. When the modal's relation is
reflexive every member's is, so that the context of a member is included in the context of its
sentence, and what is required of the latter is required of the former.

## Main definitions

* `Presupposition.FamilyVariant`: the members of the family of sentences.
* `Presupposition.FamilyVariant.rel`: the relation along which a member evaluates its sentence.

## References

* [chierchia-mcconnell-ginet-1990]
* [tonhauser-beaver-roberts-simons-2013]
-/

@[expose] public section

namespace Presupposition

/-- A member of the family of sentences is named by the position of its sentence, unembedded or
under an entailment-cancelling operator. -/
inductive FamilyVariant where
  | unembedded
  | negation
  | question
  | conditionalAntecedent
  | epistemicModal
  deriving DecidableEq, Repr, Fintype

namespace FamilyVariant

variable {W : Type*}

/-- The relation along which a member of the family evaluates its sentence, where `M` is the
accessibility of the possibility modal. The other members evaluate the sentence at the member's own
world. -/
def rel (M : SetRel W W) : FamilyVariant → SetRel W W
  | epistemicModal => M
  | _ => .id

instance (M : SetRel W W) [M.IsRefl] (e : FamilyVariant) : (e.rel M).IsRefl := by
  cases e
  case epistemicModal => exact ‹M.IsRefl›
  all_goals exact SetRel.isRefl_id

@[simp] theorem rel_id (e : FamilyVariant) : e.rel (SetRel.id : SetRel W W) = .id := by
  cases e <;> rfl

end FamilyVariant

end Presupposition
