module

public import Linglib.Core.Order.Crossing
public import Linglib.Semantics.Space.Defs

/-!
# Shapes of paths

A *path* is a map from a bounded linear order of positions, and a ground is given by a map `d`
from locations to an order with a least element, the distance of a location from the ground: a
location is in the region of the ground where its distance is `⊥`. The shape of a path relative to
the ground depends only on the distances along it, the map `d ∘ γ` from positions to distances.
For example, a path is *cofinal* if its distance becomes `⊥` and stays `⊥`, and *approximative* if
its distance strictly decreases and is never `⊥`.

This file defines `Locative.HasShape f s`, which says that the distances `f` along a path have the
shape `s`. We prove that the shape is kept when a path is reparametrized, and we determine the
shape of a reversed path and of a concatenation.

## Main definitions

* `Locative.HasShape`: the distances along a path have a shape.

## Main results

* `Locative.exists_hasShape_iff`: distances that reach `⊥` have some shape if and only if the
  positions where they are `⊥` form an order-connected set.
* `Locative.exists_hasShape_of_monotone`: monotone distances that reach `⊥` have a shape.
* `Locative.hasShape_reverse`: the reverse of a series has a shape if and only if the series has
  the reversed shape.
* `Locative.HasShape.concat`: if a shape is not bounded, the concatenation of two series of that
  shape has that shape.
* `Locative.HasShape.not_concat`: if a shape is bounded, the concatenation of two series of that
  shape does not have it.

## Implementation notes

A region `R` without a measure of distance is the ground whose distance is the proposition of
being outside `R`, in the order of propositions, where `⊥` is `False`. No path is approximative
or recessive relative to it.

## References

* [zwarts-2005]
* [pantcheva-2011]
-/

@[expose] public section

namespace Locative

open Order OrderDual Set
open scoped SetRel

section Shapes

variable {ι κ β : Type*} [LinearOrder ι] [BoundedOrder ι] [LinearOrder κ] [BoundedOrder κ]
  [Preorder β] [OrderBot β] (f : ι → β)

/-- `HasShape f s` says that the distances `f` along a path have the shape `s`. -/
def HasShape : Shape → Prop
  | .cofinal => Enters f {⊥}
  | .coinitial => Leaves f {⊥}
  | .transitive => Crosses f {⊥}
  | .terminative => Reaches f {⊥}
  | .egressive => Departs f {⊥}
  | .approximative => (∀ i, f i ∉ ({⊥} : Set β)) ∧ StrictAnti f ∧ (⊥ : ι) ≠ ⊤
  | .recessive => (∀ i, f i ∉ ({⊥} : Set β)) ∧ StrictMono f ∧ (⊥ : ι) ≠ ⊤
  | .prolative => StaysIn f {⊥}

variable {f}

theorem HasShape.ordConnected {s : Shape} (h : HasShape f s) : (f ⁻¹' {⊥}).OrdConnected := by
  cases s with
  | cofinal | coinitial => exact h.1.ordConnected
  | transitive => exact h.1
  | terminative | egressive => rw [h.1]; exact ordConnected_singleton
  | prolative => rw [show f ⁻¹' {⊥} = univ from eq_univ_of_forall h]; exact ordConnected_univ
  | approximative | recessive =>
    rw [show f ⁻¹' {⊥} = ∅ from eq_empty_of_forall_notMem h.1]; exact ordConnected_empty

/-- Distances that reach `⊥` have a shape exactly when the positions where they are `⊥` are one
stretch. -/
theorem exists_hasShape_iff (hne : (f ⁻¹' {⊥}).Nonempty) :
    (∃ s, HasShape f s) ↔ (f ⁻¹' {⊥}).OrdConnected := by
  refine ⟨fun ⟨_, h⟩ ↦ h.ordConnected, fun h ↦ ?_⟩
  by_cases h₀ : f ⊥ ∈ ({⊥} : Set β) <;> by_cases h₁ : f ⊤ ∈ ({⊥} : Set β)
  · exact ⟨.prolative, fun _ ↦ h.out h₀ h₁ ⟨bot_le, le_top⟩⟩
  · exact ⟨.coinitial, leaves_iff_ordConnected.2 ⟨h, h₀, h₁⟩⟩
  · exact ⟨.cofinal, enters_iff_ordConnected.2 ⟨h, h₀, h₁⟩⟩
  · exact ⟨.transitive, h, hne, h₀, h₁⟩

/-- Relative to a region with no measure of distance, whose distance is the proposition of being
outside it, a path is cofinal exactly when it enters the region. -/
theorem hasShape_cofinal_notMem {α : Type*} {γ : ι → α} {R : Set α} :
    HasShape (fun i ↦ γ i ∉ R) .cofinal ↔ Enters γ R := by
  have h : (fun i ↦ γ i ∉ R) ⁻¹' {⊥} = γ ⁻¹' R := by ext i; simp
  show Enters _ {⊥} ↔ _
  unfold Enters
  rw [h]
  simp

private theorem HasShape.ends {s : Shape} (h : HasShape f s) :
    (f ⊥ ∈ ({⊥} : Set β) ↔ s ∈ [Shape.coinitial, .egressive, .prolative]) ∧
      (f ⊤ ∈ ({⊥} : Set β) ↔ s ∈ [Shape.cofinal, .terminative, .prolative]) := by
  cases s with
  | cofinal | coinitial => simp [h.2.1, h.2.2]
  | terminative => have h := Reaches.enters h; simp [h.2.1, h.2.2]
  | egressive => have h := Departs.leaves h; simp [h.2.1, h.2.2]
  | transitive => simp [h.2.2.1, h.2.2.2]
  | prolative => simp [h ⊥, h ⊤]
  | approximative | recessive => simp [h.1 ⊥, h.1 ⊤]

/-- Two shapes of the same distances agree in direction and in being bounded, so they differ at
most in delimitation. -/
theorem HasShape.direction_eq {s t : Shape} (hs : HasShape f s) (ht : HasShape f t) :
    s.direction = t.direction ∧ (s.IsBounded ↔ t.IsBounded) := by
  have h₀ := hs.ends.1.symm.trans ht.ends.1
  have h₁ := hs.ends.2.symm.trans ht.ends.2
  have outside (hs : Crosses f {⊥}) (ht : ∀ i, f i ∉ ({⊥} : Set β)) : False :=
    hs.2.1.elim fun i hi ↦ ht i hi
  have opposite (ha : StrictAnti f ∧ (⊥ : ι) ≠ ⊤) (hr : StrictMono f) : False :=
    have hlt := lt_of_le_of_ne (bot_le (a := (⊤ : ι))) ha.2
    lt_asymm (ha.1 hlt) (hr hlt)
  cases s <;> cases t <;> first
    | decide
    | (exfalso; revert h₀ h₁; decide)
    | exact (outside hs ht.1).elim
    | exact (outside ht hs.1).elim
    | exact (opposite hs.2 ht.2.1).elim
    | exact (opposite ht.2 hs.2.1).elim

theorem HasShape.comp {s : Shape} (h : HasShape f s) (e : κ ≃o ι) : HasShape (f ∘ e) s := by
  have hpre : (f ∘ e) ⁻¹' {⊥} = e ⁻¹' (f ⁻¹' {⊥}) := rfl
  have hne : ((⊥ : κ) ≠ ⊤ ↔ (⊥ : ι) ≠ ⊤) := by
    rw [ne_eq, ne_eq, ← e.injective.eq_iff, map_bot, map_top]
  cases s with
  | cofinal => exact ⟨hpre ▸ h.1.preimage e.monotone, by simpa using h.2.1, by simpa using h.2.2⟩
  | coinitial => exact ⟨hpre ▸ h.1.preimage e.monotone, by simpa using h.2.1, by simpa using h.2.2⟩
  | transitive =>
    obtain ⟨hc, ⟨i, hi⟩, h₀, h₁⟩ := h
    exact ⟨hpre ▸ hc.preimage_mono e.monotone, ⟨e.symm i, by simpa using hi⟩,
      by simpa using h₀, by simpa using h₁⟩
  | terminative =>
    refine ⟨?_, hne.2 h.2⟩
    ext k
    show e k ∈ f ⁻¹' {⊥} ↔ k = ⊤
    rw [h.1, mem_singleton_iff, ← map_top e, e.injective.eq_iff]
  | egressive =>
    refine ⟨?_, hne.2 h.2⟩
    ext k
    show e k ∈ f ⁻¹' {⊥} ↔ k = ⊥
    rw [h.1, mem_singleton_iff, ← map_bot e, e.injective.eq_iff]
  | prolative => exact fun k ↦ h (e k)
  | approximative => exact ⟨fun k ↦ h.1 (e k), h.2.1.comp_strictMono e.strictMono, hne.2 h.2.2⟩
  | recessive => exact ⟨fun k ↦ h.1 (e k), h.2.1.comp e.strictMono, hne.2 h.2.2⟩

/-- Reparametrizing a path by an order isomorphism keeps its shape. -/
theorem hasShape_comp (e : κ ≃o ι) {s : Shape} : HasShape (f ∘ e) s ↔ HasShape f s :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp e.symm, fun h ↦ h.comp e⟩

/-- Traversing a path the other way, on the dual order of positions, reverses its shape. -/
theorem hasShape_comp_ofDual {s : Shape} : HasShape (f ∘ ofDual) s ↔ HasShape f s.reverse := by
  have hpre : (f ∘ ofDual) ⁻¹' {⊥} = ofDual ⁻¹' (f ⁻¹' {⊥}) := rfl
  have hne : ((⊥ : ιᵒᵈ) ≠ ⊤ ↔ (⊥ : ι) ≠ ⊤) := by
    rw [ne_eq, ne_eq, ← toDual_top, ← toDual_bot, toDual_inj, eq_comm]
  cases s with
  | cofinal =>
    simp only [HasShape, Shape.reverse, Enters, Leaves, hpre,
      isUpperSet_preimage_ofDual_iff, Function.comp_apply, ofDual_bot, ofDual_top]
    tauto
  | coinitial =>
    simp only [HasShape, Shape.reverse, Enters, Leaves, hpre,
      isLowerSet_preimage_ofDual_iff, Function.comp_apply, ofDual_bot, ofDual_top]
    tauto
  | transitive =>
    simp only [HasShape, Shape.reverse, Crosses, hpre, ordConnected_dual,
      Function.comp_apply, ofDual_bot, ofDual_top, OrderDual.ofDual.surjective.nonempty_preimage]
    tauto
  | terminative =>
    refine and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ hne
    · ext i
      have := congrArg (toDual i ∈ ·) h
      simpa [hpre, ← toDual_bot] using this
    · ext i
      rw [hpre, mem_preimage, h, mem_singleton_iff, mem_singleton_iff, ← toDual_bot]
      exact ⟨fun h' ↦ by rw [← h', toDual_ofDual], fun h' ↦ by rw [h', ofDual_toDual]⟩
  | egressive =>
    refine and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ hne
    · ext i
      have := congrArg (toDual i ∈ ·) h
      simpa [hpre, ← toDual_top] using this
    · ext i
      rw [hpre, mem_preimage, h, mem_singleton_iff, mem_singleton_iff, ← toDual_top]
      exact ⟨fun h' ↦ by rw [← h', toDual_ofDual], fun h' ↦ by rw [h', ofDual_toDual]⟩
  | prolative => exact OrderDual.forall
  | approximative =>
    simp only [HasShape, Shape.reverse, OrderDual.forall, Function.comp_apply, ofDual_toDual,
      strictAnti_comp_ofDual_iff, hne]
  | recessive =>
    simp only [HasShape, Shape.reverse, OrderDual.forall, Function.comp_apply, ofDual_toDual,
      strictMono_comp_ofDual_iff, hne]

end Shapes

/-- Monotone distances that reach `⊥` have a shape. -/
theorem exists_hasShape_of_monotone {ι β : Type*} [LinearOrder ι] [BoundedOrder ι]
    [PartialOrder β] [OrderBot β] {f : ι → β} (hf : Monotone f) (hne : (f ⁻¹' {⊥}).Nonempty) :
    ∃ s, HasShape f s :=
  (exists_hasShape_iff hne).2 (ordConnected_singleton.preimage_mono hf)

/-! ### Shapes of series -/

section Series

variable {α β : Type*} {r : SetRel α α} {p q : RelSeries r} [Preorder β] [OrderBot β]
  {d : α → β} {s : Shape}

/-- Reversing a series reverses its shape. -/
theorem hasShape_reverse (p : RelSeries r) :
    HasShape (d ∘ p.reverse) s ↔ HasShape (d ∘ p) s.reverse :=
  (hasShape_comp (f := d ∘ p ∘ OrderDual.ofDual) Fin.revOrderIso.symm).trans
    (hasShape_comp_ofDual (f := d ∘ p))

/-- A path with a shape that starts inside the region never enters it. -/
theorem HasShape.entries_eq_zero_of_head_mem (h : HasShape (d ∘ p) s) (h0 : d p.head = ⊥) :
    p.entries (d ⁻¹' {⊥}) = 0 := by
  have h0 : p.head ∈ d ⁻¹' {⊥} := h0
  cases s with
  | cofinal => exact absurd h0 h.2.1
  | coinitial => exact Leaves.entries_eq (R := d ⁻¹' {⊥}) h
  | transitive => exact absurd h0 h.2.2.1
  | terminative => exact absurd h0 (Reaches.enters h).2.1
  | egressive => exact (Departs.leaves (R := d ⁻¹' {⊥}) (γ := p) h).entries_eq
  | prolative => exact StaysIn.entries_eq (R := d ⁻¹' {⊥}) h
  | approximative => exact absurd h0 (h.1 _)
  | recessive => exact absurd h0 (h.1 _)

/-- Concatenation keeps a shape without a transition. -/
theorem HasShape.concat (hs : ¬ s.IsBounded) (hp : HasShape (d ∘ p) s) (hq : HasShape (d ∘ q) s)
    (h : p.last = q.head) : HasShape (d ∘ p.smash q h) s := by
  have hne (hne : (⊥ : Fin (p.length + 1)) ≠ ⊤) : (⊥ : Fin (p.length + q.length + 1)) ≠ ⊤ := by
    simp only [ne_eq, Fin.ext_iff, bot_eq_zero, Fin.top_eq_last, Fin.val_zero, Fin.val_last]
      at hne ⊢
    omega
  cases s with
  | prolative => exact (RelSeries.forall_smash_apply h (P := (· ∈ d ⁻¹' {⊥}))).2 ⟨hp, hq⟩
  | approximative =>
    exact ⟨(RelSeries.forall_smash_apply h (P := (· ∉ d ⁻¹' {⊥}))).2 ⟨hp.1, hq.1⟩,
      RelSeries.strictAnti_comp_smash h hp.2.1 hq.2.1, hne hp.2.2⟩
  | recessive =>
    exact ⟨(RelSeries.forall_smash_apply h (P := (· ∉ d ⁻¹' {⊥}))).2 ⟨hp.1, hq.1⟩,
      RelSeries.strictMono_comp_smash h hp.2.1 hq.2.1, hne hp.2.2⟩
  | _ => exact absurd (by decide) hs

/-- Concatenation never keeps a shape with a transition: the ends of a cofinal or a coinitial path
lie on opposite sides of the region, so no two of them concatenate, and a concatenation of two
transitive paths enters the region twice. -/
theorem HasShape.not_concat (hs : s.IsBounded) (hp : HasShape (d ∘ p) s)
    (hq : HasShape (d ∘ q) s) (h : p.last = q.head) : ¬ HasShape (d ∘ p.smash q h) s := by
  have cofinal (hp : Enters p (d ⁻¹' {⊥})) (hq : Enters q (d ⁻¹' {⊥})) : False :=
    hq.2.1 (by rw [RelSeries.apply_bot, ← h, ← RelSeries.apply_top]; exact hp.2.2)
  have coinitial (hp : Leaves p (d ⁻¹' {⊥})) (hq : Leaves q (d ⁻¹' {⊥})) : False :=
    hp.2.2 (by rw [RelSeries.apply_top, h, ← RelSeries.apply_bot]; exact hq.2.1)
  cases s with
  | cofinal => exact (cofinal hp hq).elim
  | terminative => exact (cofinal (Reaches.enters hp) (Reaches.enters hq)).elim
  | coinitial => exact (coinitial hp hq).elim
  | egressive => exact (coinitial (Departs.leaves hp) (Departs.leaves hq)).elim
  | transitive =>
    intro hr
    have := Crosses.entries_eq (R := d ⁻¹' {⊥}) hr
    rw [RelSeries.entries_smash, Crosses.entries_eq (R := d ⁻¹' {⊥}) hp,
      Crosses.entries_eq (R := d ⁻¹' {⊥}) hq] at this
    exact absurd this (by decide)
  | _ => exact absurd hs (by decide)

end Series

end Locative
