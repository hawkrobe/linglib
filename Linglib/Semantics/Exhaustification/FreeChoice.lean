module

public import Linglib.Logic.Modal.Basic

/-!
# Free Choice of a modalized existential

For a domain `D`, a scope `Q` and an accessibility relation `R`, the existential claim over a
subdomain `S` says that some member of `S` is a witness, `∃ x ∈ S, Q v x`, and Free Choice holds
at `w` when every member of `D` is a witness at some world accessible from `w`. The domain is any
set: a set of individuals, or a set of propositions with the scope `fun v p ↦ p v`.

## Main definitions

* `Exhaustification.claim`: the existential claim over a subdomain.
* `Exhaustification.FreeChoice`: every member of the domain is a witness in some accessible world.

## Main results

* `Exhaustification.freeChoice_of_diamond_claim`, `Exhaustification.freeChoice_of_box_claim`: Free
  Choice holds where the claim is possible, or necessary with some world accessible, and the claim
  over each proper subdomain gives the claim over the rest of the domain.
* `Exhaustification.freeChoice_iff_of_isGreatest`: over a domain with a greatest member and a
  scope closed under parts, Free Choice is the possibility of the greatest member.

## References

* [kratzer-shimoyama-2002]
* [alonso-ovalle-menendez-benito-2010]
-/

@[expose] public section

namespace Exhaustification

open ModalLogic SetRel

variable {W' W E : Type*} (R : SetRel W' W) (w : W')

/-- The existential claim over the subdomain `S` says that some member of `S` is a witness. -/
def claim (Q : W → E → Prop) (S : Set E) (v : W) : Prop := ∃ x ∈ S, Q v x

/-- Free Choice holds when every member of the domain is a witness in some accessible world. -/
def FreeChoice (D : Set E) (Q : W → E → Prop) : Prop := ∀ x ∈ D, ◇[R] (Q · x) w

/-- Over a domain with a greatest member, such as the sums of a number-neutral noun, Free Choice
for a scope closed under parts says only that the greatest member is a witness in some accessible
world. -/
theorem freeChoice_iff_of_isGreatest (D : Set E) (Q : W → E → Prop) [Preorder E] {m : E}
    (hm : IsGreatest D m)
    (hQ : ∀ v, IsLowerSet {x | Q v x}) : FreeChoice R w D Q ↔ ◇[R] (Q · m) w :=
  ⟨fun h ↦ h m hm.1, fun ⟨v, hv, hmv⟩ _ hx ↦ ⟨v, hv, hQ v (hm.2 hx) hmv⟩⟩

section Set

variable {R w} {D : Set E} {Q : W → E → Prop}

theorem claim_mono : Monotone (claim Q) := fun _ _ h _ ⟨x, hx, hq⟩ ↦ ⟨x, h hx, hq⟩

/-- Free Choice holds where the claim is possible and the possibility of the claim over a proper
subdomain gives its possibility over the rest of the domain. -/
theorem freeChoice_of_diamond_claim (h : ◇[R] (claim Q D) w)
    (hI : ∀ S ⊂ D, ◇[R] (claim Q S) w → ◇[R] (claim Q (D \ S)) w) : FreeChoice R w D Q := by
  intro x hx
  by_cases hs : ◇[R] (claim Q (D \ {x})) w
  · obtain ⟨v, hv, y, hy, hq⟩ := hI _ (Set.sdiff_singleton_ssubset.2 hx) hs
    rw [sdiff_sdiff_eq_self (Set.singleton_subset_iff.2 hx)] at hy
    exact ⟨v, hv, Set.mem_singleton_iff.1 hy ▸ hq⟩
  · obtain ⟨v, hv, y, hy, hq⟩ := h
    by_cases e : y = x
    · exact ⟨v, hv, e ▸ hq⟩
    · exact (hs ⟨v, hv, y, ⟨hy, e⟩, hq⟩).elim

/-- Free Choice holds where the claim is necessary, some world is accessible, and the necessity
of the claim over a proper subdomain gives its necessity over the rest of the domain. -/
theorem freeChoice_of_box_claim (h : □[R] (claim Q D) w)
    (hI : ∀ S ⊂ D, □[R] (claim Q S) w → □[R] (claim Q (D \ S)) w) (hw : ∃ v, w ~[R] v) :
    FreeChoice R w D Q := by
  intro x hx
  by_cases hs : □[R] (claim Q (D \ {x})) w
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

end Set

end Exhaustification
