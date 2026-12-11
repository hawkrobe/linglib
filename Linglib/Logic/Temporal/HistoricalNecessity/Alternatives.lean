module

public import Linglib.Logic.Temporal.HistoricalNecessity.Defs

/-!
# Historical alternatives

The *historical alternatives* of a world at a time are the worlds historically equivalent to it
at that time in a T × W frame. This file defines them and settledness of a property over a common
ground. The alternatives of a world shrink as time advances. A property is settled when it or its
negation is historically necessary at each world of the common ground; it then stays settled and
is historically possible only where it holds.

## Main definitions

* `Temporal.TWFrame.alternatives`: the historical alternatives of a world at a time.
* `Temporal.TWFrame.IsSettled`: a property on which every world of a common ground agrees with
  its historical alternatives.

## Main results

* `Temporal.TWFrame.alternatives_anti`: alternatives shrink as time advances.
* `Temporal.TWFrame.isSettled_iff`: a property is settled when it or its negation is
  historically necessary.
* `Temporal.TWFrame.IsSettled.mono`: a settled property stays settled.

## References

* [lewis-1979-time-arrow]
* [thomason-1984]
* [von-kutschera-1997]
* [condoravdi-2002]
* [kaufmann-condoravdi-harizanov-2006]
* [cariani-santorio-2018]
-/

@[expose] public section

open Set
open scoped SetRel ModalLogic

namespace Temporal.TWFrame

variable {W T : Type*}

/-! ### The alternatives of a world at a time -/

section Alternatives

variable [Preorder T] (F : TWFrame W T) {w v : W} {t t' : T}

/-- `F.alternatives i` is the set of worlds historically equivalent to the world of `i` at the
time of `i`, the metaphysical modal base of [condoravdi-2002]. -/
def alternatives (i : Index W T) : Set W := {v | F.sim i.time i.world v}

variable {F}

@[simp] theorem mem_alternatives : v ∈ F.alternatives ⟨w, t⟩ ↔ F.sim t w v := Iff.rfl

theorem mem_alternatives_self : w ∈ F.alternatives ⟨w, t⟩ := (F.sim t).refl' w

/-- A historical alternative of a world has the same historical alternatives. -/
theorem alternatives_eq_of_mem (h : v ∈ F.alternatives ⟨w, t⟩) :
    F.alternatives ⟨v, t⟩ = F.alternatives ⟨w, t⟩ :=
  Set.ext fun _ ↦ ⟨(F.sim t).trans' h, (F.sim t).trans' ((F.sim t).symm' h)⟩

/-- The historical alternatives of a world at a time are among its alternatives at every earlier
time ([thomason-1984]). -/
theorem alternatives_anti (h : t ≤ t') : F.alternatives ⟨w, t'⟩ ⊆ F.alternatives ⟨w, t⟩ :=
  fun _ hv ↦ F.antitone_sim h hv

end Alternatives

/-! ### Settledness -/

section Settled

variable [Preorder T] (F : TWFrame W T) {cg : Set W} {t t' : T} {P : W → Prop}

/-- A property `P` of worlds is *settled* at `t` over a common ground `cg` when every world of
`cg` agrees on `P` with each of its historical alternatives at `t` ([condoravdi-2002]). -/
def IsSettled (cg : Set W) (t : T) (P : W → Prop) : Prop :=
  ∀ w ∈ cg, ∀ v ∈ F.alternatives ⟨w, t⟩, (P w ↔ P v)

variable {F}

/-- A property is settled at `t` over `cg` if and only if at every world of `cg` it or its
negation is historically necessary at `t`. -/
theorem isSettled_iff :
    F.IsSettled cg t P ↔ ∀ w ∈ cg, □[F.alt t] P w ∨ □[F.alt t] (fun v ↦ ¬ P v) w := by
  refine forall₂_congr fun w _ ↦ ⟨fun h ↦ ?_, fun h v hv ↦ ?_⟩
  · by_cases hw : P w
    exacts [.inl fun v hv ↦ (h v hv).1 hw, .inr fun v hv hv' ↦ hw ((h v hv).2 hv')]
  · rcases h with h | h
    · exact iff_of_true (h w ((F.sim t).refl' w)) (h v hv)
    · exact iff_of_false (h w ((F.sim t).refl' w)) (h v hv)

/-- A property settled at a time is settled at every later time. -/
theorem IsSettled.mono (h : F.IsSettled cg t P) (htt' : t ≤ t') : F.IsSettled cg t' P :=
  fun w hw v hv ↦ h w hw v (alternatives_anti htt' hv)

/-- A property is settled over all worlds if and only if historically equivalent worlds agree
on it ([kaufmann-condoravdi-harizanov-2006]). -/
theorem isSettled_univ_iff :
    F.IsSettled univ t P ↔ ∀ ⦃w v⦄, F.sim t w v → (P w ↔ P v) :=
  ⟨fun h _ _ hv ↦ h _ trivial _ hv, fun h _ _ _ hv ↦ h hv⟩

/-- At a world of a common ground over which a property is settled, the property is historically
possible if and only if it holds. -/
theorem IsSettled.diamond_iff {w : W} (h : F.IsSettled cg t P) (hw : w ∈ cg) :
    ◇[F.alt t] P w ↔ P w :=
  ⟨fun ⟨v, hv, hP⟩ ↦ (h w hw v hv).2 hP, fun hP ↦ ⟨w, (F.sim t).refl' w, hP⟩⟩

/-- If membership in `cg` is settled over all worlds, then a property is settled over `cg` if and
only if its conjunction with membership in `cg` is settled over all worlds. -/
theorem isSettled_iff_isSettled_univ_and (hcg : F.IsSettled univ t (· ∈ cg)) :
    F.IsSettled cg t P ↔ F.IsSettled univ t (fun w ↦ w ∈ cg ∧ P w) := by
  refine ⟨fun h w _ v hv ↦ ?_, fun h w hw v hv ↦ ?_⟩
  · have hc := hcg w trivial v hv
    by_cases hw : w ∈ cg
    · exact and_congr hc (h w hw v hv)
    · exact iff_of_false (fun h' ↦ hw h'.1) fun h' ↦ hw (hc.2 h'.1)
  · have hP := h w trivial v hv
    exact ⟨fun hw' ↦ (hP.1 ⟨hw, hw'⟩).2, fun hv' ↦ (hP.2 ⟨(hcg w trivial v hv).1 hw, hv'⟩).2⟩

end Settled

end Temporal.TWFrame
