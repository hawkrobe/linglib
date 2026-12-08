module

public import Linglib.Logic.Nonmonotonic.Preferential
public import Linglib.Logic.Nonmonotonic.Selection.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Preferential models

A preferential model in the sense of Kraus, Lehmann and Magidor is a set of states, each
labelled with a world, and a strict partial order of preference on the states. A state is
minimal for a proposition `φ` when its world is in `φ` and no state whose world is in `φ` is
preferred to it, and `φ |~ ψ` holds in the model when the world of every state minimal for `φ`
is in `ψ`. The states of a proposition are required to be smooth: each is minimal or has a
minimal one preferred to it.

Two states may carry the same world. A model whose states are the worlds themselves is the
ordering semantics of the conditional, and such models define fewer relations. A relation in
which a world is normal among each of two pairs and not among the three is defined by a
preferential model and by none with an injective labelling.

## Main definitions

* `Nonmonotonic.IsSmooth`: the smoothness condition on a set of states.
* `Nonmonotonic.PreferentialModel`: states labelled with worlds under a strict partial order.
* `Nonmonotonic.PreferentialModel.consequence`: the consequence relation of a model.
* `Nonmonotonic.PreferentialModel.selection`: the selection of a model, the worlds of the states
  minimal for a proposition.

## Main results

* `Nonmonotonic.PreferentialModel.isPreferential_consequence`: soundness of system P.
* `Nonmonotonic.PreferentialModel.consequence_iff_select_selection_subset`: the consequences of
  a proposition in a model are the supersets of the worlds of its minimal states.
* `Nonmonotonic.PreferentialModel.exists_forall_injective_consequence_ne`: some preferential
  model defines a relation that no model with an injective labelling defines.

## Implementation notes

Propositions are sets of worlds, so smoothness is required of the states of every set of worlds and
not only of those a formula defines. The consequences of a proposition in a model are then closed
under arbitrary intersection, which a preferential relation need not be, so not every preferential
relation between sets of worlds has a model. The model without an injective counterpart has four
states over three worlds, the worlds that label its states.

## TODO

* The representation theorem: a preferential relation whose consequences of each proposition
  are closed under arbitrary intersection is the consequence relation of a preferential model.
* Ranked models, whose order is modular, and the representation theorem for rational relations
  over them in place of total preorders on the worlds.
* Preferential entailment from a set of conditional assertions and its rational closure.
* Probabilistic entailment in the sense of Adams and its agreement with preferential
  entailment.
* The consequence relation of the minimal worlds of a well-founded preorder as that of the model
  whose states are the worlds.

## References

* [kraus-lehmann-magidor-1990]
* [lehmann-magidor-1992]
-/

@[expose] public section

namespace Nonmonotonic

variable {S W : Type*}

/-- A set of states is *smooth* for a relation of preference when each of its members is minimal
in it or has a minimal member preferred to it. -/
def IsSmooth (lt : S → S → Prop) (P : Set S) : Prop :=
  ∀ t ∈ P, (∃ s ∈ P, (∀ u ∈ P, ¬ lt u s) ∧ lt s t) ∨ ∀ u ∈ P, ¬ lt u t

/-- A *preferential model*: states labelled with worlds under a strict partial order of
preference for which the states of every proposition are smooth. -/
structure PreferentialModel (S W : Type*) where
  /-- The world of a state. -/
  label : S → W
  /-- The preference between states: `lt s t` when `s` is more normal than `t`. -/
  lt : S → S → Prop
  /-- No state is preferred to itself. -/
  irrefl : ∀ s, ¬ lt s s
  /-- Preference is transitive. -/
  trans : ∀ s t u, lt s t → lt t u → lt s u
  /-- The states of every proposition are smooth. -/
  smooth : ∀ φ : Set W, IsSmooth lt (label ⁻¹' φ)

namespace PreferentialModel

variable (M : PreferentialModel S W) {φ ψ : Set W}

/-- The states minimal for a proposition: those whose world is in it with no state whose world
is in it preferred to them. -/
def minimal (φ : Set W) : Set S :=
  {s | M.label s ∈ φ ∧ ∀ t, M.label t ∈ φ → ¬ M.lt t s}

/-- The consequence relation of a preferential model: `ψ` follows from `φ` when the world of
every state minimal for `φ` is in `ψ`. -/
def consequence : Set W → Set W → Prop :=
  fun φ ψ ↦ ∀ s ∈ M.minimal φ, M.label s ∈ ψ

/-- The consequence relation of a preferential model is preferential. -/
theorem isPreferential_consequence : IsPreferential M.consequence where
  refl _ _ hs := hs.1
  rightWeakening h hψχ s hs := hψχ (h s hs)
  and h h' s hs := ⟨h s hs, h' s hs⟩
  or h h' s hs := by
    rcases hs.1 with hφ | hψ
    · exact h s ⟨hφ, fun t ht ↦ hs.2 t (Or.inl ht)⟩
    · exact h' s ⟨hψ, fun t ht ↦ hs.2 t (Or.inr ht)⟩
  cautiousMonotonicity {φ _ _} h h' s hs := by
    refine h' s ⟨hs.1.1, ?_⟩
    rcases M.smooth φ s hs.1.1 with ⟨u, hu, hmin, hus⟩ | hmin
    · exact absurd hus (hs.2 u ⟨hu, h u ⟨hu, hmin⟩⟩)
    · exact hmin

/-- The selection of a preferential model: the worlds of the states minimal for a proposition. -/
def selection : Selection W :=
  ⟨fun φ ↦ M.label '' M.minimal φ, fun _ ↦ Set.image_subset_iff.2 fun _ hs ↦ hs.1⟩

/-- The consequences of a proposition in a preferential model are the supersets of the worlds of
its minimal states. -/
theorem consequence_iff_select_selection_subset :
    M.consequence φ ψ ↔ M.selection.select φ ⊆ ψ :=
  Set.image_subset_iff.symm

/-- Four states over three worlds: the third world labels two states, one below each of the
others' states. -/
def fourStates : PreferentialModel (Fin 4) (Fin 3) where
  label := ![0, 1, 2, 2]
  lt s t := s = 0 ∧ t = 2 ∨ s = 1 ∧ t = 3
  irrefl := by decide
  trans := by decide
  smooth φ t _ := by
    by_cases h : ∃ s, ![0, 1, 2, 2] s ∈ φ ∧ (s = 0 ∧ t = 2 ∨ s = 1 ∧ t = 3)
    · obtain ⟨s, hs, hst⟩ := h
      refine Or.inl ⟨s, hs, fun u _ hu ↦ ?_, hst⟩
      rcases hst with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hu with ⟨-, h⟩ | ⟨-, h⟩ <;>
        exact absurd h (by decide)
    · exact Or.inr fun u hu hut ↦ h ⟨u, hu, hut⟩

/-- Some preferential model defines a consequence relation that no preferential model with an
injective labelling defines. -/
theorem exists_forall_injective_consequence_ne :
    ∃ M : PreferentialModel (Fin 4) (Fin 3), ∀ (S : Type) (M' : PreferentialModel S (Fin 3)),
      Function.Injective M'.label → M'.consequence ≠ M.consequence := by
  refine ⟨fourStates, fun S M' hinj heq ↦ ?_⟩
  have key : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hA : M'.consequence Set.univ {0, 1} := by
    rw [heq]
    intro s hs
    have h0 : ¬ fourStates.lt 0 s := hs.2 0 trivial
    have h1 : ¬ fourStates.lt 1 s := hs.2 1 trivial
    match s, h0, h1 with
    | 0, _, _ => exact Or.inl rfl
    | 1, _, _ => exact Or.inr rfl
    | 2, h0, _ => exact absurd (Or.inl ⟨rfl, rfl⟩) h0
    | 3, _, h1 => exact absurd (Or.inr ⟨rfl, rfl⟩) h1
  have hB : ¬ M'.consequence {0, 2} {0} := by
    rw [heq]
    intro h
    refine absurd (show (2 : Fin 3) = 0 from h 3 ⟨Or.inr rfl, fun t ht hlt ↦ ?_⟩) (by decide)
    rcases hlt with ⟨-, h⟩ | ⟨rfl, -⟩
    · exact absurd h (by decide)
    · exact ht.elim (fun h : (1 : Fin 3) = 0 ↦ absurd h (by decide))
        fun h : (1 : Fin 3) = 2 ↦ absurd h (by decide)
  have hC : ¬ M'.consequence {1, 2} {1} := by
    rw [heq]
    intro h
    refine absurd (show (2 : Fin 3) = 1 from h 2 ⟨Or.inr rfl, fun t ht hlt ↦ ?_⟩) (by decide)
    rcases hlt with ⟨rfl, -⟩ | ⟨-, h⟩
    · exact ht.elim (fun h : (0 : Fin 3) = 1 ↦ absurd h (by decide))
        fun h : (0 : Fin 3) = 2 ↦ absurd h (by decide)
    · exact absurd h (by decide)
  by_cases hc : ∃ c, M'.label c = 2
  · obtain ⟨c, hc⟩ := hc
    have hnot : c ∉ M'.minimal Set.univ := fun hmin ↦ by
      have := hA c hmin
      rw [hc] at this
      exact absurd this (by decide)
    obtain ⟨u, huc⟩ : ∃ u, M'.lt u c := by
      by_contra hno
      exact hnot ⟨trivial, fun t _ ht ↦ hno ⟨t, ht⟩⟩
    have hrest {a : Fin 3} (ha : M'.label u = a) (h2 : a ≠ 2) : M'.consequence {a, 2} {a} := by
      intro s hs
      rcases hs.1 with h | h
      · exact h
      · have : s = c := hinj ((show M'.label s = 2 from h).trans hc.symm)
        exact absurd huc (this ▸ hs.2 u (Or.inl ha))
    rcases key (M'.label u) with h | h | h
    · exact hB (hrest h (by decide))
    · exact hC (hrest h (by decide))
    · exact M'.irrefl c (hinj (h.trans hc.symm) ▸ huc)
  · refine hB fun s hs ↦ ?_
    rcases hs.1 with h | h
    · exact h
    · exact absurd ⟨s, h⟩ hc

end PreferentialModel

end Nonmonotonic
