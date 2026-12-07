/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.ArgumentStructure.Relation.Control
public import Linglib.Syntax.Voice.Apply

/-!
# The relation a diathesis denotes

A verb denotes a relation `R : A → (Fin n → E) → Ψ` of its `n` participants. A diathesis `d`
links each participant to a slot, or to no slot.

We define `d.denote R : A → (Slot → E) → Ψ` as `mapIndex d.links.get R`. So `d.denote R a y` is
the supremum of `R a x` over the tuples of participants `x` such that `x i = y s` whenever
participant `i` is at slot `s`. A participant at no slot is existentially quantified.

We show how the denotation interacts with relinking the slots of a diathesis along a partial map
`τ` of slots. Mapping the slots of the denoted relation along `τ` gives a relation below the one
the relinked diathesis denotes, and the two are equal when no two participants share a slot that
`τ` sends to no slot.

When `R` is a relation to a property that is controlled at a participant, `d.denote R` is
controlled at the slot of that participant. The denotation does not depend on the entity at a slot
that holds no participant; the slot that the subject of a complement depends on in a raising
diathesis is such a slot.

## Main definitions

* `Diathesis.denote`: the relation of the slots of a diathesis given by a relation of its
  participants.

## Main results

* `Diathesis.denote_relink_le`: `mapIndex τ (d.denote R) ≤ (d.relink τ gr).denote R`.
* `Diathesis.denote_relink`: equality when no two participants share a slot that `τ` drops.
* `Diathesis.isControlledAt_denote`: control at a participant gives control at its slot.
* `Diathesis.IsRaising.denote_eq`: the denotation of a raising diathesis does not depend on the
  entity at the slot its complement's subject depends on.

## References

* [melcuk-1993]
* [chierchia-1984]
* [dowty-1985]
-/

@[expose] public section

open ArgumentStructure ArgumentFrame

namespace Diathesis

variable {A E Ψ : Type*} [CompleteLattice Ψ] {n : ℕ}

/-- The relation of the slots of a diathesis given by a relation `R` of its participants. -/
def denote (d : Diathesis n) (R : A → (Fin n → E) → Ψ) : A → (Slot → E) → Ψ :=
  mapIndex d.links.get R

theorem denote_relink_le (τ : Slot → Option Slot) (gr : ArgumentFrame) (d : Diathesis n)
    (R : A → (Fin n → E) → Ψ) : mapIndex τ (d.denote R) ≤ (d.relink τ gr).denote R := by
  have h : (d.relink τ gr).links.get = fun i ↦ (d.links.get i).bind τ :=
    funext (get_links_relink τ gr d)
  simpa only [denote, h] using mapIndex_mapIndex_le d.links.get τ R

theorem denote_relink (τ : Slot → Option Slot) (gr : ArgumentFrame) (d : Diathesis n)
    (h : ∀ i i' s, d.links.get i = some s → d.links.get i' = some s → τ s = none → i = i')
    (R : A → (Fin n → E) → Ψ) : (d.relink τ gr).denote R = mapIndex τ (d.denote R) := by
  have hl : (d.relink τ gr).links.get = fun i ↦ (d.links.get i).bind τ :=
    funext (get_links_relink τ gr d)
  funext a y
  have : Nonempty E := ⟨y .external⟩
  simp only [denote, hl, mapIndex_mapIndex d.links.get τ h R]

/-- If `R` is controlled at a participant, `d.denote R` is controlled at the slot of that
participant. -/
theorem isControlledAt_denote {Φ : Type*} {d : Diathesis n} {R : (E → Φ) → (Fin n → E) → Ψ}
    {i : Fin n} {s : Slot} (hi : d.links.get i = some s)
    (h : IsControlledAt R (↑(fun x : Fin n → E ↦ x i) : (Fin n → E) →. E)) :
    IsControlledAt (d.denote R) (↑(fun y : Slot → E ↦ y s) : (Slot → E) →. E) :=
  h.mapIndex fun x y hx e he ↦ by
    rw [PFun.coe_val, Part.mem_some_iff] at he ⊢
    exact he.trans (hx i s hi)

/-- The denotation does not depend on the entity at a slot that holds no participant. -/
theorem denote_eq_of_participantAt_eq_none {d : Diathesis n} {s : Slot}
    (hs : d.participantAt s = none) (R : A → (Fin n → E) → Ψ) (a : A) {y y' : Slot → E}
    (h : ∀ t, t ≠ s → y t = y' t) : d.denote R a y = d.denote R a y' :=
  mapIndex_apply_eq_of_forall_ne _ R (fun i hi ↦ by
    simpa [hi] using List.find?_eq_none.1 hs i (List.mem_finRange i)) a h

/-- The denotation of a raising diathesis does not depend on the entity at the slot that the
subject of its complement depends on. A relation to a property that is raising at that slot,
as in [dowty-1985], is therefore not the denotation of a raising diathesis unless it is constant
in the property. -/
theorem IsRaising.denote_eq {d : Diathesis n} (hd : d.IsRaising) (R : A → (Fin n → E) → Ψ) :
    ∃ s ∈ d.controllerSlot?, ∀ a (y y' : Slot → E), (∀ t, t ≠ s → y t = y' t) →
      d.denote R a y = d.denote R a y' :=
  let ⟨s, hs, _, hp⟩ := hd
  ⟨s, hs, fun a _ _ h ↦ denote_eq_of_participantAt_eq_none hp R a h⟩

end Diathesis
