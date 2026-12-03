module

public import Linglib.Semantics.Questions.Hamblin.Unrestricted
public import Mathlib.Data.Set.Semiring
public import Mathlib.RingTheory.Congruence.Defs

/-!
# The semiring of possibilities

Possibilities, sets of worlds, form a commutative monoid under intersection with the trivial
possibility as unit, so sets of possibilities form an idempotent commutative semiring: the sum is
the union and the product of `S` and `T` is the set of intersections `a ∩ b` with `a ∈ S` and
`b ∈ T`. Two sets of possibilities with the same nonempty members are congruent, and the
propositional closure does not change the class of a set. In the quotient, the proposition of a
disjunction in unrestricted inquisitive semantics is the sum of the propositions of its disjuncts,
that of a conjunction their product, the tautology is `1` and the contradiction is `0`.

## Main definitions

* `Inquisitive.Unrestricted.Possibility`: sets of worlds as a commutative monoid under
  intersection.
* `Inquisitive.Unrestricted.Possibility.con`: the congruence of having the same nonempty members.
* `Inquisitive.Unrestricted.mk`: the class of a set of possibilities.

## Main results

* `Inquisitive.Unrestricted.mk_pro`: the propositional closure of a set is in its class.
* `Inquisitive.Unrestricted.mk_eq_mk_iff_of_isProposition`: two propositions with the same class
  are equal.
* `Inquisitive.Unrestricted.mk_add_eq_left_iff`: adding `T` does not change the class of `S` iff
  the nonempty members of `T` are members of `S`.

## Implementation notes

`Possibility W` is a type synonym of `Set W`, since `Set W` carries pointwise multiplication when
`W` has one. The quotient is not given an order; that a class absorbs another is stated as an
equation between sums.

## References

* [ciardelli-groenendijk-roelofsen-2009]
-/

@[expose] public section

namespace Inquisitive.Unrestricted

open Set

variable {W : Type*} {S T : Set (Set W)}

/-- A possibility is a set of worlds. Possibilities are multiplied by intersecting them, and the
trivial possibility is the unit. -/
def Possibility (W : Type*) := Set W

instance : CommMonoid (Possibility W) where
  mul a b := (a ∩ b : Set W)
  one := (univ : Set W)
  mul_assoc := inter_assoc (α := W)
  mul_comm := inter_comm (α := W)
  one_mul := univ_inter (α := W)
  mul_one := inter_univ (α := W)

/-! ### Nonempty possibilities -/

theorem image2_inter_diff_singleton_empty :
    image2 (· ∩ ·) (S \ {∅}) (T \ {∅}) \ {∅} = image2 (· ∩ ·) S T \ {∅} := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hx⟩
    exact ⟨⟨a, ha.1, b, hb.1, rfl⟩, hx⟩
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hx⟩
    have hx' : (a ∩ b).Nonempty := nonempty_iff_ne_empty.2 hx
    exact ⟨⟨a, ⟨ha, hx'.left.ne_empty⟩, b, ⟨hb, hx'.right.ne_empty⟩, rfl⟩, hx⟩

/-- A proposition is determined by its nonempty possibilities. -/
theorem IsProposition.eq_of_diff_singleton_empty_eq (hS : IsProposition S) (hT : IsProposition T)
    (h : S \ {∅} = T \ {∅}) : S = T := by
  have key : ∀ {P Q : Set (Set W)}, IsProposition P → IsProposition Q →
      P \ {∅} = Q \ {∅} → P ⊆ Q := by
    intro P Q hP hQ h p hp
    by_cases h0 : p = ∅
    · subst h0
      have hQ0 : Q \ {∅} = ∅ := by rw [← h, hP.2.resolve_left (not_not.2 hp), sdiff_self]
      obtain ⟨q, hq⟩ := hQ.1
      have hq0 : q = ∅ := by_contra fun hq0 ↦ (hQ0 ▸ (⟨hq, hq0⟩ : q ∈ Q \ {∅}) : q ∈ (∅ : Set _))
      exact hq0 ▸ hq
    · exact ((h ▸ (⟨hp, h0⟩ : p ∈ P \ {∅}) : p ∈ Q \ {∅})).1
  exact (key hS hT h).antisymm (key hT hS h.symm)

/-! ### The congruence -/

/-- Two sets of possibilities are congruent when they have the same nonempty members. -/
def Possibility.con : RingCon (SetSemiring (Possibility W)) where
  r A B := (show Set (Set W) from A.toSet) \ {∅} = (show Set (Set W) from B.toSet) \ {∅}
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  add' h₁ h₂ := union_sdiff_distrib.trans ((congrArg₂ (· ∪ ·) h₁ h₂).trans union_sdiff_distrib.symm)
  mul' h₁ h₂ := image2_inter_diff_singleton_empty.symm.trans
    ((congrArg₂ (fun x y : Set (Set W) ↦ image2 (· ∩ ·) x y \ {∅}) h₁ h₂).trans
      image2_inter_diff_singleton_empty)

/-- The class of a set of possibilities modulo the empty possibility. -/
def mk (S : Set (Set W)) : (Possibility.con (W := W)).Quotient :=
  ((SetSemiring.ofSet S : SetSemiring (Possibility W)) : (Possibility.con (W := W)).Quotient)

theorem mk_eq_mk_iff : mk S = mk T ↔ S \ {∅} = T \ {∅} := RingCon.eq _

theorem mk_union (S T : Set (Set W)) : mk (S ∪ T) = mk S + mk T := rfl

theorem mk_image2_inter (S T : Set (Set W)) : mk (image2 (· ∩ ·) S T) = mk S * mk T := rfl

@[simp] theorem mk_singleton_univ : mk ({univ} : Set (Set W)) = 1 := rfl

@[simp] theorem mk_empty : mk (∅ : Set (Set W)) = 0 := rfl

@[simp] theorem mk_singleton_empty : mk ({∅} : Set (Set W)) = 0 :=
  mk_eq_mk_iff.2 (by rw [sdiff_self, empty_sdiff])

/-- The propositional closure of a set of possibilities is in its class. -/
@[simp] theorem mk_pro (S : Set (Set W)) : mk (pro S) = mk S :=
  mk_eq_mk_iff.2 pro_diff_singleton_empty

/-- Two propositions with the same class are equal. -/
theorem mk_eq_mk_iff_of_isProposition (hS : IsProposition S) (hT : IsProposition T) :
    mk S = mk T ↔ S = T :=
  ⟨fun h ↦ hS.eq_of_diff_singleton_empty_eq hT (mk_eq_mk_iff.1 h), fun h ↦ h ▸ rfl⟩

/-- Addition of classes is idempotent. -/
theorem Possibility.add_self (x : (Possibility.con (W := W)).Quotient) : x + x = x :=
  Quotient.inductionOn' x fun a ↦ congrArg _ (add_idem a)

/-- Adding `T` does not change the class of `S` just in case the nonempty members of `T` are
members of `S`. -/
theorem mk_add_eq_left_iff : mk S + mk T = mk S ↔ ∀ x ∈ T, x.Nonempty → x ∈ S := by
  rw [← mk_union, mk_eq_mk_iff, union_sdiff_distrib, union_eq_left]
  exact ⟨fun h x hx hne ↦ (h ⟨hx, hne.ne_empty⟩).1,
    fun h x hx ↦ ⟨h x hx.1 (nonempty_iff_ne_empty.2 hx.2), hx.2⟩⟩

end Inquisitive.Unrestricted
