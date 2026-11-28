/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Concept
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Nat
public import Mathlib.Tactic.DeriveFintype

/-!
# Strengths of negation

This file defines the strengths of negation a context can carry, Zwarts's hierarchy of monotone
decreasing, anti-additive and antimorphic contexts, which are van der Wouden's minimal, regular and
classical negation. A map between Boolean algebras is *monotone decreasing* if it reverses the
order, *anti-additive* if `f (x ⊔ y) = f x ⊓ f y`, and *antimorphic* if it is anti-additive and
`f xᶜ = (f x)ᶜ`, as clausal negation is. Each class contains the next, and the order on the three
strengths is that inclusion. A truth-valued map is monotone decreasing when the elements it holds
of form a lower set, and anti-additive when that lower set is also closed under joins.

## Main definitions

* `Negation.Strength`: the three strengths, a chain.
* `Negation.HasStrength`: a map has a strength.

## Main results

* `Negation.HasStrength.of_le`: a map of a strength has every weaker strength.
* `Negation.Strength.le_iff_forall_hasStrength`: one strength is below another exactly when every
  map of the second has the first.

## Implementation notes

The conditions are written on mathlib's order, with no named predicate between: the classes are
those of the maps `x ↦ OrderDual.toDual (f x)` that are monotone, that preserve joins, and that
also commute with complement.

## References

* [zwarts-1998]
* [vanderwouden-1997]
* [ladusaw-1979]
-/

@[expose] public section

namespace Negation

/-- The three strengths of negation. A map is `monotoneDecreasing` if it reverses the order,
`antiAdditive` if it also sends joins to meets, as *nobody* does, and `antimorphic` if it also
commutes with complement, as clausal negation does. -/
inductive Strength where
  | monotoneDecreasing
  | antiAdditive
  | antimorphic
  deriving DecidableEq, Repr, Fintype

namespace Strength

/-- Rank in the chain `monotoneDecreasing < antiAdditive < antimorphic`. -/
def toNat : Strength → ℕ
  | .monotoneDecreasing => 0
  | .antiAdditive => 1
  | .antimorphic => 2

theorem toNat_injective : Function.Injective toNat := by decide

/-- The Zwarts hierarchy as the linear order `monotoneDecreasing < antiAdditive < antimorphic`. -/
instance : LinearOrder Strength :=
  LinearOrder.lift' toNat toNat_injective

instance : BoundedOrder Strength where
  bot := monotoneDecreasing
  bot_le := by decide
  top := antimorphic
  le_top := by decide

@[simp] theorem bot_eq_monotoneDecreasing : (⊥ : Strength) = monotoneDecreasing := rfl

@[simp] theorem top_eq_antimorphic : (⊤ : Strength) = antimorphic := rfl

@[simp] theorem monotoneDecreasing_le (s : Strength) : monotoneDecreasing ≤ s := bot_le

@[simp] theorem le_antimorphic (s : Strength) : s ≤ antimorphic := le_top

@[simp] theorem le_monotoneDecreasing_iff {s : Strength} :
    s ≤ monotoneDecreasing ↔ s = monotoneDecreasing :=
  le_bot_iff

end Strength

open Strength

/-! ### The maps of a strength -/

section HasStrength

variable {α β : Type*} [BooleanAlgebra α] [BooleanAlgebra β] {s t : Strength} {f : α → β}

/-- A map has a strength of negation: it is monotone decreasing, anti-additive, or antimorphic
([zwarts-1998]'s (91), (107) and (114)). -/
def HasStrength (f : α → β) : Strength → Prop
  | monotoneDecreasing => Antitone f
  | antiAdditive => ∀ x y, f (x ⊔ y) = f x ⊓ f y
  | antimorphic => (∀ x y, f (x ⊔ y) = f x ⊓ f y) ∧ ∀ x, f xᶜ = (f x)ᶜ

@[simp] theorem hasStrength_monotoneDecreasing : HasStrength f monotoneDecreasing ↔ Antitone f :=
  Iff.rfl

@[simp] theorem hasStrength_antiAdditive :
    HasStrength f antiAdditive ↔ ∀ x y, f (x ⊔ y) = f x ⊓ f y :=
  Iff.rfl

@[simp] theorem hasStrength_antimorphic :
    HasStrength f antimorphic ↔ (∀ x y, f (x ⊔ y) = f x ⊓ f y) ∧ ∀ x, f xᶜ = (f x)ᶜ :=
  Iff.rfl

private theorem antitone_of_map_sup (h : ∀ x y, f (x ⊔ y) = f x ⊓ f y) : Antitone f :=
  Monotone.of_map_sup (β := βᵒᵈ) h

/-- A map of a strength has every weaker strength. -/
theorem HasStrength.of_le (h : HasStrength f t) (hst : s ≤ t) : HasStrength f s := by
  cases s <;> cases t
  · exact h
  · exact antitone_of_map_sup h
  · exact antitone_of_map_sup h.1
  · exact absurd hst (by decide)
  · exact h
  · exact h.1
  · exact absurd hst (by decide)
  · exact absurd hst (by decide)
  · exact h

/-- Complement has every strength. -/
theorem hasStrength_compl (s : Strength) : HasStrength (compl : α → α) s :=
  HasStrength.of_le (t := antimorphic) ⟨fun _ _ ↦ compl_sup, fun _ ↦ rfl⟩ le_top

/-- A meet-preserving map after an anti-additive map is anti-additive. -/
theorem HasStrength.map_inf_comp {γ : Type*} [BooleanAlgebra γ] {g : β → γ}
    (hf : HasStrength f antiAdditive) (hg : ∀ a b, g (a ⊓ b) = g a ⊓ g b) :
    HasStrength (g ∘ f) antiAdditive :=
  fun p q ↦ (congrArg g (hf p q)).trans (hg _ _)

/-- Anti-additive maps are closed under pointwise infima, generalizing the binary case of
[icard-2012] Lemma 1.12. -/
theorem hasStrength_antiAdditive_iInf {ι : Sort*} {β : Type*} [CompleteBooleanAlgebra β]
    {f : ι → α → β} (h : ∀ i, HasStrength (f i) antiAdditive) :
    HasStrength (fun a ↦ ⨅ i, f i a) antiAdditive :=
  fun p q ↦ (iInf_congr fun i ↦ h i p q).trans iInf_inf_eq

theorem hasStrength_antiAdditive_iff_mem {γ δ : Type*} {f : Set γ → Set δ} :
    HasStrength f antiAdditive ↔ ∀ p q x, x ∈ f (p ∪ q) ↔ x ∈ f p ∧ x ∈ f q := by
  simp only [hasStrength_antiAdditive, Set.ext_iff, Set.mem_inter_iff]

/-- The polar of a relation is anti-additive: what is related to everything in a union is
related to everything in each part. -/
theorem hasStrength_antiAdditive_upperPolar {γ δ : Type*} (r : γ → δ → Prop) :
    HasStrength (upperPolar r) antiAdditive :=
  upperPolar_union r

/-- An antimorphic map sends `⊤` to `⊥`. -/
theorem HasStrength.map_top (h : HasStrength f antimorphic) : f ⊤ = ⊥ := by
  rw [← sup_compl_eq_top (x := ⊥), h.1, h.2, inf_compl_self]

/-- An antimorphic map sends `⊥` to `⊤`. -/
theorem HasStrength.map_bot (h : HasStrength f antimorphic) : f ⊥ = ⊤ := by
  rw [← compl_top, h.2, h.map_top, compl_bot]

/-- One strength is below another exactly when every map of the second has the first. -/
theorem Strength.le_iff_forall_hasStrength :
    s ≤ t ↔ ∀ f : Set Bool → Prop, HasStrength f t → HasStrength f s := by
  refine ⟨fun h f hf ↦ hf.of_le h, fun h ↦ ?_⟩
  have hT : ({true} : Set Bool) ≠ Set.univ := fun h ↦ by simpa using Set.ext_iff.1 h false
  have hF : ({false} : Set Bool) ≠ Set.univ := fun h ↦ by simpa using Set.ext_iff.1 h true
  -- `(· ≠ univ)` is monotone decreasing and not anti-additive
  have a1 : Antitone fun S : Set Bool ↦ S ≠ Set.univ := fun A B hAB hB hA ↦
    hB (Set.univ_subset_iff.1 (hA ▸ hAB))
  have h1 : ¬∀ S T : Set Bool, (S ∪ T ≠ Set.univ) = (S ≠ Set.univ ∧ T ≠ Set.univ) := fun ha ↦
    (eq_iff_iff.1 (ha {true} {false})).2 ⟨hT, hF⟩ (by ext b; cases b <;> simp)
  -- `(· = ∅)` is anti-additive and does not commute with complement
  have a2 : ∀ S T : Set Bool, (S ∪ T = ∅) = (S = ∅ ∧ T = ∅) := fun S T ↦ by
    simp [Set.union_empty_iff]
  have h2 : ¬∀ S : Set Bool, (Sᶜ = ∅) = (S = ∅)ᶜ := fun hc ↦ by
    have := hc {true}
    simp only [eq_iff_iff, compl_iff_not, Set.singleton_ne_empty, not_false_eq_true,
      iff_true] at this
    have hm : false ∈ ({true} : Set Bool)ᶜ := by simp
    rw [this] at hm
    exact hm
  cases s <;> cases t
  · exact le_rfl
  · decide
  · decide
  · exact absurd (h (fun S : Set Bool ↦ S ≠ Set.univ) a1) h1
  · exact le_rfl
  · decide
  · exact absurd (h (fun S : Set Bool ↦ S ≠ Set.univ) a1).1 h1
  · exact absurd (h (fun S : Set Bool ↦ S = ∅) a2).2 h2
  · exact le_rfl

end HasStrength

end Negation
