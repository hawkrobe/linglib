module

public import Linglib.Logic.Modal.Basic

/-!
# Free Choice of a modalized existential

For a domain `D`, a scope `Q` and an accessibility relation `R`, Free Choice holds at `w` when
every member of `D` is a witness of `Q` at some world accessible from `w`. This is the
distribution requirement of Kratzer and Shimoyama. The domain is any set: a set of individuals,
or a set of propositions with the scope `fun v p ↦ p v`.

## Main definitions

* `Modality.FreeChoice`: every member of the domain is a witness in some accessible world.

## Main results

* `Modality.freeChoice_of_diamond`, `Modality.freeChoice_of_box`: Free Choice holds where it is
  possible, or necessary with some world accessible, that the domain has a witness, and the same
  of each proper subdomain gives it of the rest of the domain.
* `Modality.freeChoice_iff_of_isGreatest`: over a domain with a greatest member and a scope
  closed under parts, Free Choice is the possibility of the greatest member.

## References

* [kratzer-shimoyama-2002]
* [alonso-ovalle-menendez-benito-2010]
-/

@[expose] public section

namespace Modality

open ModalLogic SetRel

variable {W' W E : Type*} (R : SetRel W' W) (w : W')

/-- Free Choice holds when every member of the domain is a witness in some accessible world. -/
def FreeChoice (D : Set E) (Q : W → E → Prop) : Prop := ∀ x ∈ D, ◇[R] (Q · x) w

/-- Over a domain with a greatest member, such as the sums of a number-neutral noun, Free Choice
for a scope closed under parts says only that the greatest member is a witness in some accessible
world. -/
theorem freeChoice_iff_of_isGreatest (D : Set E) (Q : W → E → Prop) [Preorder E] {m : E}
    (hm : IsGreatest D m)
    (hQ : ∀ v, IsLowerSet {x | Q v x}) : FreeChoice R w D Q ↔ ◇[R] (Q · m) w :=
  ⟨fun h ↦ h m hm.1, fun ⟨v, hv, hmv⟩ _ hx ↦ ⟨v, hv, hQ v (hm.2 hx) hmv⟩⟩

variable {R w} {D : Set E} {Q : W → E → Prop}

/-- Free Choice holds where it is possible that the domain has a witness and the possibility of a
witness in a proper subdomain gives the possibility of one in the rest of the domain. -/
theorem freeChoice_of_diamond (h : ◇[R] (fun v ↦ ∃ x ∈ D, Q v x) w)
    (hI : ∀ S ⊂ D, ◇[R] (fun v ↦ ∃ x ∈ S, Q v x) w → ◇[R] (fun v ↦ ∃ x ∈ D \ S, Q v x) w) :
    FreeChoice R w D Q := by
  intro x hx
  by_cases hs : ◇[R] (fun v ↦ ∃ y ∈ D \ {x}, Q v y) w
  · obtain ⟨v, hv, y, hy, hq⟩ := hI _ (Set.sdiff_singleton_ssubset.2 hx) hs
    rw [sdiff_sdiff_eq_self (Set.singleton_subset_iff.2 hx)] at hy
    exact ⟨v, hv, Set.mem_singleton_iff.1 hy ▸ hq⟩
  · obtain ⟨v, hv, y, hy, hq⟩ := h
    by_cases e : y = x
    · exact ⟨v, hv, e ▸ hq⟩
    · exact (hs ⟨v, hv, y, ⟨hy, e⟩, hq⟩).elim

/-- Free Choice holds where it is necessary that the domain has a witness, some world is
accessible, and the necessity of a witness in a proper subdomain gives the necessity of one in
the rest of the domain. -/
theorem freeChoice_of_box (h : □[R] (fun v ↦ ∃ x ∈ D, Q v x) w)
    (hI : ∀ S ⊂ D, □[R] (fun v ↦ ∃ x ∈ S, Q v x) w → □[R] (fun v ↦ ∃ x ∈ D \ S, Q v x) w)
    (hw : ∃ v, w ~[R] v) : FreeChoice R w D Q := by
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

end Modality
