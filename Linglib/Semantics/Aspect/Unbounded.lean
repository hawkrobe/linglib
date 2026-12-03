module

public import Linglib.Semantics.Aspect.Incremental
public import Linglib.Semantics.Mereology.Unbounded

/-!
# Unbounded verb phrases

Kiparsky's rule is that a verb phrase is unbounded if its verb or its object is. This file derives
the half of the rule that concerns the object, for a verb whose thematic relation is strictly
incremental. Along a summative relation with unique participants that maps to subevents and to
subobjects, and that relates atoms to atoms, the verb phrase of an object predicate whose members
all take part in some event is unbounded exactly when the object predicate is.

Each of the three conditions of unboundedness carries over under its own hypotheses, and so does
each converse. Cumulativity carries over to the verb phrase along a summative relation with unique
participants, and back along one that maps to subobjects. Divisiveness carries over along a
relation that maps to subevents and relates atomic objects to atomic events only, and back along
one that maps to subobjects and relates atomic events to atomic objects only. The failure of
quantization carries over along a relation that maps to subevents.

## Main results

* `Mereology.Boundedness.IsCumulative.vp`, `Mereology.Boundedness.IsCumulative.of_vp`:
  cumulativity of the object predicate and of the verb phrase.
* `Mereology.Boundedness.IsDivisive.vp`, `Mereology.Boundedness.IsDivisive.of_vp`: divisiveness
  of the object predicate and of the verb phrase.
* `Aspect.not_qua_vp`: an object predicate that is not quantized gives a verb phrase that is not.
* `Aspect.isUnbounded_vp_iff`, `Aspect.SINC.isUnbounded_vp_iff`: the verb phrase is unbounded iff
  the object predicate is.

## Implementation notes

The hypothesis on atoms is not one of Krifka's conditions on thematic relations. Divisiveness in
Kiparsky's sense exempts atoms, and the proofs use that the events of atomic objects are atoms
and conversely.

For a single object the verb phrase is the predicate of events the relation gives that object
(`Aspect.vp_eq`), so the half of the rule that concerns the verb holds by definition there. No
general form of it is stated.

## References

* [kiparsky-1998], [krifka-1998]
-/

@[expose] public section

namespace Aspect

open Mereology Mereology.Boundedness
open scoped SetRel

variable {α β : Type*} {θ : SetRel α β} {OBJ : Set α}

section PartialOrder

variable [PartialOrder α] [PartialOrder β]

/-- A relation that maps to subevents carries the failure of quantization from an object
predicate whose members all take part in an event to the verb phrase. -/
theorem not_qua_vp (hE : MSE θ) (hdom : OBJ ⊆ θ.dom) (h : ¬ QUA OBJ) : ¬ QUA (VP θ OBJ) := by
  obtain ⟨x, hx, y, hy, hne, hle⟩ : ∃ x ∈ OBJ, ∃ y ∈ OBJ, x ≠ y ∧ x ≤ y := by
    simpa [QUA, IsAntichain, Set.Pairwise] using h
  obtain ⟨e, hye⟩ := hdom hy
  obtain ⟨e', hlt, hxe⟩ := hE hye (lt_of_le_of_ne hle hne)
  exact fun hQ ↦ hQ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ hlt.ne hlt.le

theorem qua_vp_iff (hU : UP θ) (hE : MSE θ) (hO : MSO θ) (hdom : OBJ ⊆ θ.dom) :
    QUA (VP θ OBJ) ↔ QUA OBJ :=
  ⟨fun h ↦ by_contra fun hn ↦ not_qua_vp hE hdom hn h, vp_qua hU hO⟩

/-- A relation with unique participants that maps to subobjects carries cumulativity from the
verb phrase back to an object predicate whose members all take part in an event. -/
theorem _root_.Mereology.Boundedness.IsCumulative.of_vp (hU : UP θ) (hO : MSO θ)
    (hdom : OBJ ⊆ θ.dom) (h : IsCumulative (VP θ OBJ)) : IsCumulative OBJ := by
  intro x hx hub
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ OBJ, ¬ y ≤ x := by simpa [upperBounds] using hub
  obtain ⟨e, hxe⟩ := hdom hx
  obtain ⟨e₂, hye⟩ := hdom hy
  have hub' : e ∉ upperBounds (VP θ OBJ) := fun hu ↦ by
    obtain ⟨y', hy', hθ⟩ := hO.mo hxe (hu ⟨y, hy, hye⟩)
    exact hyx (up_iff.1 hU hye (SetRel.mem_inv.1 hθ) ▸ hy')
  obtain ⟨e', hlt, z, hz, hze⟩ := h e ⟨x, hx, hxe⟩ hub'
  obtain ⟨x', hx'z, hθ⟩ := hO hze hlt
  exact ⟨z, up_iff.1 hU (SetRel.mem_inv.1 hθ) hxe ▸ hx'z, hz⟩

end PartialOrder

section Sup

variable [SemilatticeSup α] [SemilatticeSup β]

/-- A summative relation with unique participants carries cumulativity from an object predicate
whose members all take part in an event to the verb phrase. -/
theorem _root_.Mereology.Boundedness.IsCumulative.vp (hs : SUM θ) (hU : UP θ) (hdom : OBJ ⊆ θ.dom)
    (h : IsCumulative OBJ) : IsCumulative (VP θ OBJ) := by
  rintro e ⟨x, hx, hxe⟩ hub
  by_cases hxub : x ∈ upperBounds OBJ
  · obtain ⟨e₂, y, hy, hye, hle⟩ : ∃ e₂, ∃ y ∈ OBJ, y ~[θ] e₂ ∧ ¬ e₂ ≤ e := by
      simpa [upperBounds] using hub
    have hθ := hs.sup hxe hye
    rw [sup_eq_left.2 (hxub hy)] at hθ
    exact ⟨e ⊔ e₂, lt_of_le_of_ne le_sup_left fun he ↦ hle (he ▸ le_sup_right), x, hx, hθ⟩
  · obtain ⟨z, hxz, hz⟩ := h x hx hxub
    obtain ⟨e₃, hze⟩ := hdom hz
    have hθ := hs.sup hxe hze
    rw [sup_eq_right.2 hxz.le] at hθ
    exact ⟨e ⊔ e₃, lt_of_le_of_ne le_sup_left fun he ↦ hxz.ne (up_iff.1 hU hxe (he ▸ hθ)),
      z, hz, hθ⟩

end Sup

section Atoms

variable [PartialOrder α] [PartialOrder β] [OrderBot α] [OrderBot β]

/-- A relation that maps to subevents and relates atomic objects to atomic events only carries
divisiveness from the object predicate to the verb phrase. -/
theorem _root_.Mereology.Boundedness.IsDivisive.vp (hE : MSE θ)
    (hat : ∀ ⦃x e⦄, x ~[θ] e → IsAtom x → IsAtom e) (h : IsDivisive OBJ) :
    IsDivisive (VP θ OBJ) := by
  rintro e ⟨x, hx, hxe⟩ he
  obtain ⟨y, hyx, hy⟩ := h x hx (mt (hat hxe) he)
  obtain ⟨e', hlt, hye⟩ := hE hxe hyx
  exact ⟨e', hlt, y, hy, hye⟩

/-- A relation with unique participants that maps to subobjects and relates atomic events to
atomic objects only carries divisiveness from the verb phrase back to an object predicate whose
members all take part in an event. -/
theorem _root_.Mereology.Boundedness.IsDivisive.of_vp (hU : UP θ) (hO : MSO θ)
    (hat : ∀ ⦃x e⦄, x ~[θ] e → IsAtom e → IsAtom x) (hdom : OBJ ⊆ θ.dom)
    (h : IsDivisive (VP θ OBJ)) : IsDivisive OBJ := by
  intro x hx hna
  obtain ⟨e, hxe⟩ := hdom hx
  obtain ⟨e', hlt, y, hy, hye⟩ := h e ⟨x, hx, hxe⟩ (mt (hat hxe) hna)
  obtain ⟨y', hlt', hθ⟩ := hO hxe hlt
  exact ⟨y, up_iff.1 hU (SetRel.mem_inv.1 hθ) hye ▸ hlt', hy⟩

end Atoms

section Unbounded

variable [SemilatticeSup α] [SemilatticeSup β] [OrderBot α] [OrderBot β]

/-- Along a summative relation with unique participants that maps to subevents and to subobjects
and relates atoms to atoms, the verb phrase of an object predicate whose members all take part
in an event is unbounded iff the object predicate is. -/
theorem isUnbounded_vp_iff (hs : SUM θ) (hU : UP θ) (hE : MSE θ) (hO : MSO θ)
    (hat : ∀ ⦃x e⦄, x ~[θ] e → (IsAtom e ↔ IsAtom x)) (hdom : OBJ ⊆ θ.dom) :
    IsUnbounded (VP θ OBJ) ↔ IsUnbounded OBJ :=
  ⟨fun h ↦ ⟨.of_vp hU hO (fun _ _ hθ ↦ (hat hθ).1) hdom h.divisive,
      .of_vp hU hO hdom h.cumulative, fun hq ↦ h.not_qua (vp_qua hU hO hq)⟩,
    fun h ↦ ⟨.vp hE (fun _ _ hθ ↦ (hat hθ).2) h.divisive, .vp hs hU hdom h.cumulative,
      not_qua_vp hE hdom h.not_qua⟩⟩

/-- Along a summative strictly incremental relation that relates atoms to atoms, the verb phrase
is unbounded iff the object predicate is: the object's half of Kiparsky's rule for the
boundedness of a verb phrase. -/
theorem SINC.isUnbounded_vp_iff (h : SINC θ) (hs : SUM θ)
    (hat : ∀ ⦃x e⦄, x ~[θ] e → (IsAtom e ↔ IsAtom x)) (hdom : OBJ ⊆ θ.dom) :
    IsUnbounded (VP θ OBJ) ↔ IsUnbounded OBJ :=
  Aspect.isUnbounded_vp_iff hs (h.up_of_sum hs) h.mse h.mso hat hdom

end Unbounded

end Aspect
