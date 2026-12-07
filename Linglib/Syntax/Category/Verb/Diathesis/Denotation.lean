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
controlled at the slot of that participant, and reading the property at the participant before
linking is reading it at the slot after. The denotation does not depend on the entity at a slot
that holds no participant. In a raising diathesis the slot that the subject of a complement
depends on is such a slot, so the relation of a raising diathesis to a proposition, taken at the
proposition the complement forms with the entity at that slot, is raising there over the other
slots.

## Main definitions

* `Diathesis.denote`: the relation of the slots of a diathesis given by a relation of its
  participants.

## Main results

* `Diathesis.denote_relink_le`: `mapIndex τ (d.denote R) ≤ (d.relink τ gr).denote R`.
* `Diathesis.denote_relink`: equality when no two participants share a slot that `τ` drops.
* `Diathesis.isControlledAt_denote`: control at a participant gives control at its slot.
* `Diathesis.denote_eval`: reading the property at a linked participant commutes with `denote`.
* `Diathesis.IsRaising.isRaisingAt`: a raising diathesis denotes a relation that is raising at
  the slot its complement's subject depends on.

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

/-- Reading the property at a participant and then linking is linking and then reading the
property at the slot of that participant. -/
theorem denote_eval {Φ : Type*} {d : Diathesis n} {i : Fin n} {s : Slot}
    (hi : d.links.get i = some s) (S : Φ → (Fin n → E) → Ψ) :
    d.denote (fun (P : E → Φ) x ↦ S (P (x i)) x) = fun P y ↦ d.denote S (P (y s)) y := by
  funext P y
  exact iSup_congr fun x ↦ iSup_congr fun hx ↦ congrArg (fun e ↦ S (P e) x) (hx i s hi)

/-- Reading the property at the controller is reading it at the slot that the subject of the
complement depends on. -/
theorem denote_eval_of_mem_controller {Φ : Type*} {d : Diathesis n} {i : Fin n}
    (hi : i ∈ d.controller) (S : Φ → (Fin n → E) → Ψ) : ∃ s ∈ d.controllerSlot?,
      d.denote (fun (P : E → Φ) x ↦ S (P (x i)) x) = fun P y ↦ d.denote S (P (y s)) y := by
  obtain ⟨s, hs, hi⟩ := Option.bind_eq_some_iff.1 hi
  exact ⟨s, hs, denote_eval (by simpa using List.find?_some hi) S⟩

/-- The relation of a raising diathesis to a proposition, taken at the proposition the complement
forms with the entity at the slot its subject depends on, is raising at that slot over the other
slots. -/
theorem IsRaising.isRaisingAt {Φ : Type*} {d : Diathesis n} (hd : d.IsRaising)
    (S : Φ → (Fin n → E) → Ψ) : ∃ s ∈ d.controllerSlot?,
      IsRaisingAt (fun (P : E → Φ) y ↦ d.denote S (P (y s)) y) (· s)
        fun y (t : {t // t ≠ s}) ↦ y t :=
  let ⟨s, hs, _, hp⟩ := hd
  ⟨s, hs, fun P Q y y' hPQ h ↦ by
    simp only [hPQ]
    exact denote_eq_of_participantAt_eq_none hp S _ fun t ht ↦ congrFun h ⟨t, ht⟩⟩

end Diathesis
