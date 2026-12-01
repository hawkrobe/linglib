module

public import Mathlib.Order.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Centering theory: ranking by grammatical role

This file defines the grammatical roles by which Grosz, Joshi, and Weinstein rank the
forward-looking centers of an English utterance: the subject above the objects, and the objects
above every other role. Sidner's focusing theory had ordered its potential foci by thematic role
instead. Grosz, Joshi, and Weinstein call grammatical role a major factor in the ranking, not the
only one, and Gordon, Grosz, and Gilliom found that surface-initial position also raises an
entity's prominence, whether or not it is the subject.

## References

* [grosz-joshi-weinstein-1995]
* [sidner-1979]
* [gordon-grosz-gilliom-1993]
-/

@[expose] public section

namespace Centering

/-- The grammatical roles by which [grosz-joshi-weinstein-1995] rank forward-looking centers,
SUBJECT > OBJECT(S) > OTHER (p. 214): the subject, an object, and every other role. -/
inductive GrammaticalRole where
  | subject
  | object
  | other
  deriving DecidableEq, Repr, Fintype

namespace GrammaticalRole

/-- The prominence of a role, the subject the most prominent. -/
def rank : GrammaticalRole → ℕ
  | .subject => 2
  | .object => 1
  | .other => 0

instance : LinearOrder GrammaticalRole := LinearOrder.lift' rank (by decide)

/-- `rank` as an order embedding. -/
def rankOrderEmbedding : GrammaticalRole ↪o ℕ := ⟨⟨rank, by decide⟩, Iff.rfl⟩

@[simp] theorem coe_rankOrderEmbedding : ⇑rankOrderEmbedding = rank := rfl

theorem object_lt_subject : object < subject := by decide

theorem other_lt_object : other < object := by decide

end GrammaticalRole

end Centering
