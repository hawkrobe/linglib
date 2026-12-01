module

public import Linglib.Semantics.Exhaustification.Environment.Basic
public import Linglib.Semantics.Quantifier.Counting

/-!
# Innocent exclusion and inclusion under *exactly one*

A prejacent `φ` about points is embedded under *exactly one* as the sets of points exactly one of
which lies in `φ`, and each alternative likewise. When every alternative entails the prejacent,
such a set verifies the embedded alternatives that its one point of `φ` verifies. The embedded
alternatives that are innocently excludable, and those that are innocently includable, are then
the images of those of `φ`, and exhaustification leaves only sets whose one point of `φ` survives
exhaustification.

## Main results

* `Exhaustification.mem_IE_image_exactly_one_iff`,
  `Exhaustification.mem_II_image_exactly_one_iff`: an alternative under *exactly one* is innocently
  excludable, or includable, iff the alternative is.
* `Exhaustification.exhIE_image_exactly_one_subset`,
  `Exhaustification.exhII_image_exactly_one_subset`: exhaustification of the embedded prejacent
  entails that exactly one point satisfies the exhaustified prejacent.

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

private theorem ncard_singleton_inter_eq_one_iff {b : Set World} {u : World} :
    ({u} ∩ b).ncard = 1 ↔ u ∈ b := by
  refine ⟨fun h ↦ by_contra fun hub ↦ ?_, fun hub ↦ ?_⟩
  · rw [singleton_inter_eq_empty.2 hub, ncard_empty] at h
    exact zero_ne_one h
  · rw [inter_eq_left.2 (singleton_subset_iff.2 hub), ncard_singleton]

private theorem ncard_inter_eq_one_iff {w b : Set World} {u : World} (hu : w ∩ φ = {u})
    (hb : b ⊆ φ) : (w ∩ b).ncard = 1 ↔ u ∈ b := by
  have huw : u ∈ w ∩ φ := hu ▸ mem_singleton u
  have hsub : ∀ x ∈ w ∩ b, x = u := fun x hx ↦ by
    have hx' : x ∈ w ∩ φ := ⟨hx.1, hb hx.2⟩
    rwa [hu] at hx'
  refine ⟨fun h ↦ ?_, fun hub ↦ ncard_eq_one.2 ⟨u, eq_singleton_iff_unique_mem.2
    ⟨⟨huw.1, hub⟩, hsub⟩⟩⟩
  obtain ⟨x, hx⟩ := ncard_eq_one.1 h
  have hxw : x ∈ w ∩ b := hx ▸ mem_singleton x
  exact hsub x hxw ▸ hxw.2

/-- When every alternative entails the prejacent, an alternative under *exactly one* is innocently
excludable iff the alternative is. -/
theorem mem_IE_image_exactly_one_iff (hfin : ALT.Finite) (hφ : ∀ b ∈ ALT, b ⊆ φ) (ha : a ∈ ALT) :
    {w | Det.exactly 1 w a} ∈
        IE ((fun b ↦ {w | Det.exactly 1 w b}) '' ALT) {w | Det.exactly 1 w φ} ↔ a ∈ IE ALT φ := by
  refine mem_IE_image_iff (ℓ := fun b ↦ {w | Det.exactly 1 w b}) hfin
    (fun u hu ↦ ⟨{u}, ncard_singleton_inter_eq_one_iff.2 hu, fun b _ ↦
      ncard_singleton_inter_eq_one_iff⟩) (fun w hw ↦ ?_) ha
  obtain ⟨u, hu⟩ := ncard_eq_one.1 (show (w ∩ φ).ncard = 1 from hw)
  exact ⟨u, (hu ▸ mem_singleton u : u ∈ w ∩ φ).2, fun b hb hub ↦
    (ncard_inter_eq_one_iff hu (hφ b hb)).2 hub⟩

private theorem exists_mem_exhIE (hfin : ALT.Finite) (hφ : ∀ b ∈ ALT, b ⊆ φ) {w : Set World}
    (hw : w ∈ exhᴵᴱ ((fun b ↦ {w | Det.exactly 1 w b}) '' ALT) {w | Det.exactly 1 w φ}) :
    ∃ u, w ∩ φ = {u} ∧ u ∈ exhᴵᴱ ALT φ := by
  obtain ⟨hwφ, h⟩ := (mem_exhIE_iff _ _).1 hw
  obtain ⟨u, hu⟩ := ncard_eq_one.1 (show (w ∩ φ).ncard = 1 from hwφ)
  refine ⟨u, hu, (mem_exhIE_iff _ _).2 ⟨(hu ▸ mem_singleton u : u ∈ w ∩ φ).2, fun b hb hub ↦ ?_⟩⟩
  exact h _ ((mem_IE_image_exactly_one_iff hfin hφ hb.1).2 hb)
    ((ncard_inter_eq_one_iff hu (hφ b hb.1)).2 hub)

/-- When every alternative entails the prejacent, innocent exclusion under *exactly one* entails
that exactly one point satisfies the innocently exclusive prejacent. -/
theorem exhIE_image_exactly_one_subset (hfin : ALT.Finite) (hφ : ∀ b ∈ ALT, b ⊆ φ) :
    exhᴵᴱ ((fun b ↦ {w | Det.exactly 1 w b}) '' ALT) {w | Det.exactly 1 w φ} ⊆
      {w | Det.exactly 1 w (exhᴵᴱ ALT φ)} := fun _ hw ↦
  let ⟨_, hu, hue⟩ := exists_mem_exhIE hfin hφ hw
  (ncard_inter_eq_one_iff hu (exhIE_subset _ _)).2 hue

/-- When every alternative entails the prejacent, an alternative under *exactly one* is innocently
includable iff the alternative is. -/
theorem mem_II_image_exactly_one_iff (hfin : ALT.Finite) (hφ : ∀ b ∈ ALT, b ⊆ φ) (ha : a ∈ ALT) :
    {w | Det.exactly 1 w a} ∈
        II ((fun b ↦ {w | Det.exactly 1 w b}) '' ALT) {w | Det.exactly 1 w φ} ↔ a ∈ II ALT φ := by
  refine mem_II_image_iff (ℓ := fun b ↦ {w | Det.exactly 1 w b}) hfin
    (fun u hu ↦ ⟨{u}, (mem_exhIE_iff _ _).2 ⟨ncard_singleton_inter_eq_one_iff.2 hu.1, ?_⟩,
      fun b _ ↦ ncard_singleton_inter_eq_one_iff⟩) (fun w hw ↦ ?_) ha
  · rintro _ hq hmem
    obtain ⟨b, hb, rfl⟩ := hq.1
    exact ((mem_exhIE_iff _ _).1 hu).2 b ((mem_IE_image_exactly_one_iff hfin hφ hb).1 hq)
      (ncard_singleton_inter_eq_one_iff.1 hmem)
  · obtain ⟨u, hu, hue⟩ := exists_mem_exhIE hfin hφ hw
    exact ⟨u, hue, fun b hb hwb ↦ (ncard_inter_eq_one_iff hu (hφ b hb)).1 hwb⟩

/-- When every alternative entails the prejacent, innocent exclusion and inclusion under
*exactly one* entail that exactly one point satisfies the exhaustified prejacent. -/
theorem exhII_image_exactly_one_subset (hfin : ALT.Finite) (hφ : ∀ b ∈ ALT, b ⊆ φ) :
    exhᴵᴱ⁺ᴵᴵ ((fun b ↦ {w | Det.exactly 1 w b}) '' ALT) {w | Det.exactly 1 w φ} ⊆
      {w | Det.exactly 1 w (exhᴵᴱ⁺ᴵᴵ ALT φ)} := by
  intro w hw
  obtain ⟨u, hu, hue⟩ := exists_mem_exhIE hfin hφ ((mem_exhIE_iff _ _).2 ⟨hw.1, hw.2.1⟩)
  have hsub : exhᴵᴱ⁺ᴵᴵ ALT φ ⊆ φ := fun _ h ↦ h.1
  refine (ncard_inter_eq_one_iff hu hsub).2 ⟨hue.1, ((mem_exhIE_iff _ _).1 hue).2, fun r hr ↦ ?_⟩
  exact (ncard_inter_eq_one_iff hu (hφ r hr.1)).1
    (hw.2.2 _ ((mem_II_image_exactly_one_iff hfin hφ hr.1).2 hr))

end Exhaustification
