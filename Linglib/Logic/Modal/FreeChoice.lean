module

public import Linglib.Logic.Modal.Basic

/-!
# Possibility of every member of a domain

Possibility commutes with existential quantification: a witness in the domain `D` is possible
exactly when some member of `D` is possibly a witness. Free choice is the stronger conclusion
that every member is, `∀ x ∈ D, ◇[R] (Q · x) w`: the meet of the family of possibilities whose
join is the possibility of a witness. This file gives conditions under which that conclusion
holds. The domain is any set: a set of individuals, or a set of propositions with the scope
`fun v p ↦ p v`.

## Main results

* `ModalLogic.forall_diamond_of_diamond_exists`, `ModalLogic.forall_diamond_of_box_exists`: every
  member is possible where it is possible, or necessary with some world accessible, that the
  domain has a witness, and the same of each proper subdomain gives it of the rest of the domain.
* `ModalLogic.forall_diamond_iff_of_isGreatest`: over a domain with a greatest member and a scope
  closed under parts, every member is possible exactly when the greatest is.

## Implementation notes

The conclusion is written out and not named. It is a bounded infimum of possibilities, and the
sources that name it name a component of the meaning of one item: the distribution requirement of
Kratzer and Shimoyama, the Free Choice component of Alonso-Ovalle and Menéndez-Benito.

## References

* [kratzer-shimoyama-2002]
* [alonso-ovalle-menendez-benito-2010]
-/

public section

namespace ModalLogic

open SetRel

variable {W' W E : Type*} {R : SetRel W' W} {w : W'} {D : Set E} {Q : W → E → Prop}

/-- Over a domain with a greatest member, such as the sums of a number-neutral noun, and a scope
closed under parts, every member is a witness in some accessible world exactly when the greatest
member is. -/
theorem forall_diamond_iff_of_isGreatest [Preorder E] {m : E} (hm : IsGreatest D m)
    (hQ : ∀ v, IsLowerSet {x | Q v x}) : (∀ x ∈ D, ◇[R] (Q · x) w) ↔ ◇[R] (Q · m) w :=
  ⟨fun h ↦ h m hm.1, fun ⟨v, hv, hmv⟩ _ hx ↦ ⟨v, hv, hQ v (hm.2 hx) hmv⟩⟩

/-- Every member of the domain is possible where it is possible that the domain has a witness and
the possibility of a witness in a proper subdomain gives the possibility of one in the rest of the
domain. -/
theorem forall_diamond_of_diamond_exists (h : ◇[R] (fun v ↦ ∃ x ∈ D, Q v x) w)
    (hI : ∀ S ⊂ D, ◇[R] (fun v ↦ ∃ x ∈ S, Q v x) w → ◇[R] (fun v ↦ ∃ x ∈ D \ S, Q v x) w) :
    ∀ x ∈ D, ◇[R] (Q · x) w := by
  intro x hx
  by_cases hs : ◇[R] (fun v ↦ ∃ y ∈ D \ {x}, Q v y) w
  · obtain ⟨v, hv, y, hy, hq⟩ := hI _ (Set.sdiff_singleton_ssubset.2 hx) hs
    rw [sdiff_sdiff_eq_self (Set.singleton_subset_iff.2 hx)] at hy
    exact ⟨v, hv, Set.mem_singleton_iff.1 hy ▸ hq⟩
  · obtain ⟨v, hv, y, hy, hq⟩ := h
    by_cases e : y = x
    · exact ⟨v, hv, e ▸ hq⟩
    · exact (hs ⟨v, hv, y, ⟨hy, e⟩, hq⟩).elim

/-- Every member of the domain is possible where it is necessary that the domain has a witness,
some world is accessible, and the necessity of a witness in a proper subdomain gives the necessity
of one in the rest of the domain. -/
theorem forall_diamond_of_box_exists (h : □[R] (fun v ↦ ∃ x ∈ D, Q v x) w)
    (hI : ∀ S ⊂ D, □[R] (fun v ↦ ∃ x ∈ S, Q v x) w → □[R] (fun v ↦ ∃ x ∈ D \ S, Q v x) w)
    (hw : ∃ v, w ~[R] v) : ∀ x ∈ D, ◇[R] (Q · x) w := by
  intro x hx
  by_cases hs : □[R] (fun v ↦ ∃ y ∈ D \ {x}, Q v y) w
  · obtain ⟨v, hv⟩ := hw
    obtain ⟨y, hy, hq⟩ := hI _ (Set.sdiff_singleton_ssubset.2 hx) hs v hv
    rw [sdiff_sdiff_eq_self (Set.singleton_subset_iff.2 hx)] at hy
    exact ⟨v, hv, Set.mem_singleton_iff.1 hy ▸ hq⟩
  · simp only [Box, not_forall] at hs
    obtain ⟨v, hv, hn⟩ := hs
    obtain ⟨y, hy, hq⟩ := h v hv
    by_cases e : y = x
    · exact ⟨v, hv, e ▸ hq⟩
    · exact (hn ⟨y, ⟨hy, e⟩, hq⟩).elim

end ModalLogic
