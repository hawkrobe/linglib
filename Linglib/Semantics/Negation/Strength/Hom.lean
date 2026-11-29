/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Negation.Strength.Basic
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Strengths of negation as homomorphisms into the order dual

A map between Boolean algebras that has a strength of negation is a homomorphism into the order
dual of its codomain, of a kind that the strength fixes: an order homomorphism when it is monotone
decreasing, a join-preserving one when it is anti-additive, and a bounded lattice homomorphism when
it is antimorphic.

A map has three companions, obtained by a complement before it, after it, or both. A map with a
complement before it is its *inner negation*, and one with a complement after it its *outer
negation*. The inner negation of a monotone map and the outer negation of a monotone map are
monotone decreasing. The inner negation of a map that preserves meets is anti-additive, as *no* is
the inner negation of *every*, and so is the outer negation of a map that preserves joins. A
family of inner negations of meet-preserving maps holds the anti-additive strength and no more
unless its members also commute with complement.

## Main definitions

* `Negation.HasStrength.toOrderHom`, `Negation.HasStrength.toSupHom`,
  `Negation.HasStrength.toBoundedLatticeHom`: the homomorphism into the order dual.

## Main results

* `Negation.hasStrength_ofDual_comp`: a bounded lattice homomorphism into the order dual is
  antimorphic.
* `Negation.hasStrength_comp_compl_antiAdditive`,
  `Negation.hasStrength_compl_comp_antiAdditive`: the two corners at which anti-additivity
  arises.
* `Negation.forall_hasStrength_iff_le_antiAdditive`: the strengths of a family of inner negations
  of meet-preserving maps.

## References

* [zwarts-1998]
* [peters-westerstahl-2006]
-/

@[expose] public section

namespace Negation

open Strength

variable {α β : Type*} [BooleanAlgebra α] [BooleanAlgebra β] {f g : α → β}

/-! ### Homs into the order dual -/

/-- A monotone decreasing map as an order hom into the order dual. -/
def HasStrength.toOrderHom (h : HasStrength f monotoneDecreasing) : α →o βᵒᵈ :=
  ⟨OrderDual.toDual ∘ f, fun _ _ hab ↦ h hab⟩

/-- An anti-additive map as a join-preserving hom into the order dual. -/
def HasStrength.toSupHom (h : HasStrength f antiAdditive) : SupHom α βᵒᵈ :=
  ⟨OrderDual.toDual ∘ f, h⟩

theorem HasStrength.map_inf (h : HasStrength f antimorphic) (x y : α) :
    f (x ⊓ y) = f x ⊔ f y := by
  rw [← compl_compl (x ⊓ y), compl_inf, h.2, h.1, h.2, h.2, compl_inf, compl_compl, compl_compl]

/-- An antimorphic map as a bounded lattice hom into the order dual. -/
def HasStrength.toBoundedLatticeHom (h : HasStrength f antimorphic) : BoundedLatticeHom α βᵒᵈ where
  toFun := OrderDual.toDual ∘ f
  map_sup' := fun x y ↦ congrArg OrderDual.toDual (h.1 x y)
  map_inf' := fun x y ↦ congrArg OrderDual.toDual (h.map_inf x y)
  map_top' := congrArg OrderDual.toDual h.map_top
  map_bot' := congrArg OrderDual.toDual h.map_bot

/-- A bounded lattice hom into the order dual is antimorphic. -/
theorem hasStrength_ofDual_comp (g : BoundedLatticeHom α βᵒᵈ) :
    HasStrength (OrderDual.ofDual ∘ g) antimorphic :=
  ⟨fun x y ↦ congrArg OrderDual.ofDual (g.map_sup' x y), fun x ↦ by
    have h1 : (OrderDual.ofDual (g x)) ⊓ (OrderDual.ofDual (g xᶜ)) = ⊥ := by
      have := congrArg OrderDual.ofDual (g.map_sup' x xᶜ)
      rw [sup_compl_eq_top, g.map_top'] at this
      exact this.symm
    have h2 : (OrderDual.ofDual (g x)) ⊔ (OrderDual.ofDual (g xᶜ)) = ⊤ := by
      have := congrArg OrderDual.ofDual (g.map_inf' x xᶜ)
      rw [inf_compl_eq_bot, g.map_bot'] at this
      exact this.symm
    exact ((IsCompl.of_eq h1 h2).compl_eq).symm⟩

/-! ### The corners: inner negation -/

theorem hasStrength_comp_compl_monotoneDecreasing :
    HasStrength (g ∘ compl) monotoneDecreasing ↔ Monotone g :=
  ⟨fun h x y hxy ↦ by simpa using h (compl_le_compl hxy),
    fun h _ _ hxy ↦ h (compl_le_compl hxy)⟩

theorem hasStrength_comp_compl_antiAdditive :
    HasStrength (g ∘ compl) antiAdditive ↔ ∀ x y, g (x ⊓ y) = g x ⊓ g y :=
  ⟨fun h x y ↦ by simpa [compl_sup] using h xᶜ yᶜ,
    fun h x y ↦ by simp [compl_sup, h]⟩

/-! ### The corners: outer negation -/

theorem hasStrength_compl_comp_monotoneDecreasing :
    HasStrength (compl ∘ g) monotoneDecreasing ↔ Monotone g :=
  ⟨fun h _ _ hxy ↦ compl_le_compl_iff_le.1 (h hxy),
    fun h _ _ hxy ↦ compl_le_compl (h hxy)⟩

theorem hasStrength_compl_comp_antiAdditive :
    HasStrength (compl ∘ g) antiAdditive ↔ ∀ x y, g (x ⊔ y) = g x ⊔ g y :=
  ⟨fun h x y ↦ compl_injective (by simpa [compl_sup] using h x y),
    fun h _ _ ↦ by simp [h, compl_sup]⟩

/-! ### Composites with negation

A map that preserves meets, applied after complement, is anti-additive, and it is antimorphic
only if it also commutes with complement. Complement applied after a monotone map is monotone
decreasing, and it is anti-additive only if the map preserves joins. -/

section Composite


private theorem map_sup_of_map_inf_of_map_compl (hg : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
    (hc : ∀ x, g xᶜ = (g x)ᶜ) (x y : α) : g (x ⊔ y) = g x ⊔ g y := by
  rw [← compl_compl (x ⊔ y), hc, compl_sup, hg, hc, hc, ← compl_sup, compl_compl]

variable {ι : Type*} {α β : ι → Type*} [∀ i, BooleanAlgebra (α i)] [∀ i, BooleanAlgebra (β i)]
  {s : Strength} {f g : ∀ i, α i → β i}

/-- Maps that all have a strength, and not all any strength above it, have exactly the strengths
up to it. -/
theorem forall_hasStrength_iff_le {f : ∀ i, α i → β i} {s s₀ : Strength}
    (h : ∀ i, HasStrength (f i) s₀) (hn : ∀ s, s₀ < s → ¬∀ i, HasStrength (f i) s) :
    (∀ i, HasStrength (f i) s) ↔ s ≤ s₀ :=
  ⟨fun hs ↦ not_lt.mp fun hlt ↦ hn s hlt hs, fun hs i ↦ (h i).of_le hs⟩

/-- Maps that preserve meets, applied after complement, not all of them commuting with complement,
have exactly the strengths up to anti-additive. -/
theorem forall_hasStrength_iff_le_antiAdditive (hfg : ∀ i, f i = g i ∘ compl)
    (hg : ∀ i x y, g i (x ⊓ y) = g i x ⊓ g i y) (hn : ∃ i, ¬∀ x, f i xᶜ = (f i x)ᶜ) :
    (∀ i, HasStrength (f i) s) ↔ s ≤ antiAdditive := by
  have haa : ∀ i x y, f i (x ⊔ y) = f i x ⊓ f i y := fun i x y ↦ by
    simp only [hfg, Function.comp_apply, compl_sup, hg]
  cases s
  · exact iff_of_true (fun i ↦ HasStrength.of_le (t := antiAdditive) (haa i) (by decide))
      (by decide)
  · exact iff_of_true haa le_rfl
  · exact iff_of_false (fun h ↦ hn.elim fun i hi ↦ hi (h i).2) (by decide)

/-- Maps that preserve meets and not all of them joins, applied after complement, have exactly the
strengths up to anti-additive. -/
theorem forall_hasStrength_iff_le_antiAdditive_of_not_map_sup (hfg : ∀ i, f i = g i ∘ compl)
    (hg : ∀ i x y, g i (x ⊓ y) = g i x ⊓ g i y)
    (hn : ∃ i, ¬∀ x y, g i (x ⊔ y) = g i x ⊔ g i y) :
    (∀ i, HasStrength (f i) s) ↔ s ≤ antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive hfg hg <| hn.imp fun i hi hc ↦
    hi (map_sup_of_map_inf_of_map_compl (hg i) fun x ↦ by simpa [hfg] using hc xᶜ)

/-- Complement applied after monotone maps, not all of them preserving joins, is monotone
decreasing and no stronger. -/
theorem forall_hasStrength_iff_le_monotoneDecreasing (hfg : ∀ i, f i = compl ∘ g i)
    (hg : ∀ i, Monotone (g i)) (hn : ∃ i, ¬∀ x y, g i (x ⊔ y) = g i x ⊔ g i y) :
    (∀ i, HasStrength (f i) s) ↔ s ≤ monotoneDecreasing := by
  have key : ∀ i, (∀ x y, f i (x ⊔ y) = f i x ⊓ f i y) → ∀ x y, g i (x ⊔ y) = g i x ⊔ g i y :=
    fun i h x y ↦ compl_injective (by simpa [hfg] using h x y)
  cases s
  · exact iff_of_true (fun i ↦ hfg i ▸ fun _ _ hab ↦ compl_le_compl (hg i hab)) le_rfl
  · exact iff_of_false (fun h ↦ hn.elim fun i hi ↦ hi (key i (h i))) (by decide)
  · exact iff_of_false (fun h ↦ hn.elim fun i hi ↦ hi (key i (h i).1)) (by decide)

end Composite

end Negation
