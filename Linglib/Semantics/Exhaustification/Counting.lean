module

public import Linglib.Semantics.Exhaustification.Transfer
public import Linglib.Semantics.Quantifier.Counting

/-!
# Innocent exclusion under *exactly one*

A prejacent `φ` about points is embedded under *exactly one* as the sets of points exactly one of
which lies in `φ`, and each alternative likewise. When every alternative entails the prejacent,
such a set verifies the embedded alternatives that its one point of `φ` verifies. The embedded
alternatives that are innocently excludable are then the images of those of `φ`, and denying them
leaves the sets whose one point of `φ` survives innocent exclusion.

## Main results

* `Exhaustification.mem_IE_image_exactly_one_iff`: an alternative under *exactly one* is
  innocently excludable iff the alternative is.
* `Exhaustification.exhIE_image_exactly_one_subset`: innocent exclusion of the embedded prejacent
  entails that exactly one point satisfies the innocently exclusive prejacent.

## Implementation notes

* The hypothesis that every alternative entails the prejacent is used: with the alternative
  `{u, v}` of the prejacent `{u}`, the set `{u, v}` verifies the embedded prejacent and not the
  embedded alternative.

## References

* [chemla-spector-2011]
* [gotzner-romoli-santorio-2020]
-/

@[expose] public section

namespace Exhaustification

open Set Quantifier

variable {World : Type*} {ALT : Set (Set World)} {φ a : Set World}

private theorem ncard_inter_eq_one {w b : Set World} {u : World} (hu : w ∩ φ = {u}) (hb : b ⊆ φ)
    (hub : u ∈ b) : (w ∩ b).ncard = 1 := by
  have huw : u ∈ w ∩ φ := hu ▸ mem_singleton u
  refine ncard_eq_one.2 ⟨u, eq_singleton_iff_unique_mem.2 ⟨⟨huw.1, hub⟩, fun x hx ↦ ?_⟩⟩
  have hx' : x ∈ w ∩ φ := ⟨hx.1, hb hx.2⟩
  rwa [hu] at hx'

/-- When every alternative entails the prejacent, an alternative under *exactly one* is innocently
excludable iff the alternative is. -/
theorem mem_IE_image_exactly_one_iff (hfin : ALT.Finite) (hφ : ∀ b ∈ ALT, b ⊆ φ) (ha : a ∈ ALT) :
    {w | Det.exactly 1 w a} ∈
        IE ((fun b ↦ {w | Det.exactly 1 w b}) '' ALT) {w | Det.exactly 1 w φ} ↔ a ∈ IE ALT φ := by
  refine mem_IE_image_iff (ℓ := fun b ↦ {w | Det.exactly 1 w b}) hfin
    (fun u hu ↦ ⟨{u}, ?_, fun b _ ↦ ⟨fun h ↦ ?_, fun hub ↦ ?_⟩⟩) (fun w hw ↦ ?_) ha
  · show ({u} ∩ φ).ncard = 1
    rw [inter_eq_left.2 (singleton_subset_iff.2 hu), ncard_singleton]
  · by_contra hub
    have h' : ({u} ∩ b).ncard = 1 := h
    rw [singleton_inter_eq_empty.2 hub, ncard_empty] at h'
    exact zero_ne_one h'
  · show ({u} ∩ b).ncard = 1
    rw [inter_eq_left.2 (singleton_subset_iff.2 hub), ncard_singleton]
  · obtain ⟨u, hu⟩ := ncard_eq_one.1 (show (w ∩ φ).ncard = 1 from hw)
    exact ⟨u, (hu ▸ mem_singleton u : u ∈ w ∩ φ).2, fun b hb hub ↦
      ncard_inter_eq_one hu (hφ b hb) hub⟩

/-- When every alternative entails the prejacent, innocent exclusion under *exactly one* entails
that exactly one point satisfies the innocently exclusive prejacent. -/
theorem exhIE_image_exactly_one_subset (hfin : ALT.Finite) (hφ : ∀ b ∈ ALT, b ⊆ φ) :
    exhᴵᴱ ((fun b ↦ {w | Det.exactly 1 w b}) '' ALT) {w | Det.exactly 1 w φ} ⊆
      {w | Det.exactly 1 w (exhᴵᴱ ALT φ)} := by
  intro w hw
  obtain ⟨hwφ, h⟩ := (mem_exhIE_iff _ _).1 hw
  obtain ⟨u, hu⟩ := ncard_eq_one.1 (show (w ∩ φ).ncard = 1 from hwφ)
  refine ncard_inter_eq_one hu (exhIE_subset _ _) ((mem_exhIE_iff _ _).2
    ⟨(hu ▸ mem_singleton u : u ∈ w ∩ φ).2, fun b hb hub ↦ ?_⟩)
  exact h _ ((mem_IE_image_exactly_one_iff hfin hφ hb.1).2 hb)
    (ncard_inter_eq_one hu (hφ b hb.1) hub)

end Exhaustification
