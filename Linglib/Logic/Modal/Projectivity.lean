module

public import Linglib.Logic.Modal.Definability
public import Linglib.Logic.Natural.ProjectivitySignature

/-!
# Projectivity of possibility and necessity

This file places possibility and necessity along a relation in the function classes of natural
logic. Possibility along `R` sends a set of points to the worlds that access one of them,
`R.preimage`, and necessity sends it to the worlds that access only points of it, `R.core`.
Possibility preserves unions and necessity preserves intersections. The unit condition of each
class holds when the relation is serial: every world then accesses a point, so everything is
possible and nothing contradictory is necessary. Possibility is not multiplicative and necessity is
not additive at a world that accesses two points.

## Main results

* `ModalLogic.holdsFor_additive_preimage`: possibility along a serial relation is additive.
* `ModalLogic.holdsFor_mult_core`: necessity along a serial relation is multiplicative.
* `ModalLogic.not_holdsFor_mult_preimage`, `ModalLogic.not_holdsFor_additive_core`: at a world
  that accesses two points, possibility is not multiplicative and necessity is not additive.

## References

* [icard-2012]
-/

@[expose] public section

open NaturalLogic ProjectivitySignature SetRel

namespace ModalLogic

variable {W W' : Type*} (R : SetRel W' W)

/-- Possibility along a serial relation is additive. -/
theorem holdsFor_additive_preimage [IsSerial R] : additive.HoldsFor R.preimage :=
  holdsFor_additive_iff.2 ⟨fun _ _ ↦ R.preimage_union _ _,
    (preimage_univ_right).trans (isSerial_iff_dom_eq_univ.1 ‹_›)⟩

/-- Necessity along a serial relation is multiplicative. -/
theorem holdsFor_mult_core [IsSerial R] : mult.HoldsFor R.core :=
  holdsFor_mult_iff.2 ⟨fun _ _ ↦ R.core_inter _ _, Set.eq_empty_of_forall_notMem fun w hw ↦
    let ⟨_, hv⟩ := IsSerial.serial (R := R) w
    hw hv⟩

variable {R} in
/-- Possibility is not multiplicative at a world that accesses two points. -/
theorem not_holdsFor_mult_preimage {w : W'} {u v : W} (hu : w ~[R] u) (hv : w ~[R] v)
    (huv : u ≠ v) : ¬ mult.HoldsFor R.preimage := fun h ↦ by
  have := congrArg (w ∈ ·) ((holdsFor_mult_iff.1 h).1 {u} {v})
  obtain ⟨x, ⟨hxu, hxv⟩, -⟩ := (eq_iff_iff.1 this).2 ⟨⟨u, rfl, hu⟩, ⟨v, rfl, hv⟩⟩
  exact huv (hxu.symm.trans hxv)

variable {R} in
/-- Necessity is not additive at a world that accesses two points. -/
theorem not_holdsFor_additive_core {w : W'} {u v : W} (hu : w ~[R] u) (hv : w ~[R] v)
    (huv : u ≠ v) : ¬ additive.HoldsFor R.core := fun h ↦ by
  have := congrArg (w ∈ ·) ((holdsFor_additive_iff.1 h).1 {u}ᶜ {v}ᶜ)
  rcases (eq_iff_iff.1 this).1 fun x _ ↦ (em (x = u)).elim
    (fun hx ↦ .inr fun hxv ↦ huv (hx.symm.trans hxv)) .inl with h' | h'
  exacts [h' hu rfl, h' hv rfl]

end ModalLogic
