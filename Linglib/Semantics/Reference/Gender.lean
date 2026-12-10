module

public import Mathlib.Data.Set.Disjoint
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Tactic.DeriveFintype
public import Linglib.Data.UD.Features

/-!
# Referent gender

The gender a word restricts its referents to, which a language's semantic rules of gender
assignment read: for people the gender they are taken to have, for the animals a language
differentiates their sex. A noun or name restricts it where the language has a form for each, as
*mother* and *father* or *lioness* and *lion*; *teacher* imposes no restriction. A word token
realizes a referent gender as a Universal Dependencies gender tag.

Which individuals have which gender is given by a partial map `gender : E → Option ReferentGender`,
since an individual may have neither. Over a domain of individuals and their sums, the genders of
a referent are those of its parts, so a group of a man and a woman has both, and the genders of a
sum are those of its summands when a gendered individual is part of a sum only by being part of a
summand.

## Main definitions

* `ReferentGender`: the gender a word restricts its referents to.
* `ReferentGender.ofParts`: the genders of the parts of a referent.
* `ReferentGender.ofPartsSupHom`: the genders of a referent, as a map preserving sums.

## References

* [corbett-1991] — the semantic rules over sex-differentiable nouns
* [konnelly-cowper-2020] — the gender nouns and names bear lexically
* [corbett-fedden-2016]
-/

@[expose] public section

/-- The gender a word restricts its referents to. -/
inductive ReferentGender where
  | male
  | female
  deriving DecidableEq, Repr, Fintype

namespace ReferentGender

/-- A referent gender realizes as the masculine or the feminine tag. -/
def toUD : ReferentGender → UD.Gender
  | .male => .Masc
  | .female => .Fem

/-! ### The genders of a referent -/

section Preorder

variable {E : Type*} [Preorder E] (gender : E → Option ReferentGender) {x y : E}
  {g : ReferentGender}

/-- The genders of a referent are the genders of its parts. -/
def ofParts (x : E) : Set ReferentGender := {g | ∃ a ≤ x, gender a = some g}

variable {gender}

theorem mem_ofParts : g ∈ ofParts gender x ↔ ∃ a ≤ x, gender a = some g := Iff.rfl

theorem mem_ofParts_self (h : gender x = some g) : g ∈ ofParts gender x := ⟨x, le_rfl, h⟩

variable (gender) in
/-- A larger referent has at least the genders of a smaller one. -/
theorem monotone_ofParts : Monotone (ofParts gender) :=
  fun _ _ h _ ⟨a, ha, hg⟩ ↦ ⟨a, ha.trans h, hg⟩

end Preorder

section SemilatticeSup

variable {E : Type*} [SemilatticeSup E] (gender : E → Option ReferentGender)
  (h : ∀ a, (gender a).isSome → ∀ ⦃x y⦄, a ≤ x ⊔ y → a ≤ x ∨ a ≤ y)

include h in
/-- Where a gendered individual is part of a sum only by being part of a summand, the genders of
a sum are those of its summands. -/
theorem ofParts_sup (x y : E) : ofParts gender (x ⊔ y) = ofParts gender x ∪ ofParts gender y := by
  refine (Set.union_subset (monotone_ofParts gender le_sup_left)
    (monotone_ofParts gender le_sup_right)).antisymm' ?_
  rintro g ⟨a, ha, hg⟩
  exact (h a (hg ▸ rfl) ha).imp (⟨a, ·, hg⟩) (⟨a, ·, hg⟩)

/-- The genders of a referent, as a map preserving sums. -/
def ofPartsSupHom : SupHom E (Set ReferentGender) where
  toFun := ofParts gender
  map_sup' := ofParts_sup gender h

@[simp] theorem ofPartsSupHom_apply (x : E) : ofPartsSupHom gender h x = ofParts gender x := rfl

end SemilatticeSup

end ReferentGender
