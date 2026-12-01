module

public import Linglib.Semantics.Exhaustification.InnocentInclusion

/-!
# Innocent exclusion and inclusion under an environment

An environment `ℓ` sends a proposition to the proposition that a larger constituent expresses
when it contains the first. It embeds a prejacent `φ` as `ℓ φ` and each alternative `a` of `φ` as
`ℓ a`. Suppose that every world of `φ` has a counterpart in the embedded prejacent verifying the
images of exactly the alternatives it verifies, and that every world of the embedded prejacent
verifies the images of all the alternatives verified by some world of `φ`. Then, over finitely
many alternatives, an alternative is innocently excludable for `φ` exactly when its image is
innocently excludable for the embedded prejacent. The same holds of innocent includability when
the worlds of the two exhaustified prejacents match up, with the second condition reversed.

A monotone environment `ℓ` trivializes exclusion when some world verifies `ℓ φ` and only the
alternatives `ℓ a` with `φ ⊆ a`: exhaustification is then consistent, an alternative is innocently
excludable exactly when the prejacent does not entail it, and inclusion adds nothing.

## Main results

* `Exhaustification.mem_IE_image_iff`, `Exhaustification.mem_II_image_iff`: innocent excludability
  and innocent includability of an embedded alternative.
* `Exhaustification.mem_IE_image_iff_not_subset`, `Exhaustification.exhII_image_eq_exh`: under a
  monotone environment with a world verifying only the entailed alternatives, an alternative is
  innocently excludable iff the prejacent does not entail it, and inclusion adds nothing.

## Implementation notes

* A proposition is embedded with its alternatives: the alternatives of `ℓ φ` are the `ℓ a` for `a`
  an alternative of `φ`. Alternatives formed with a second environment, such as the possibility
  statements beside the necessity ones, are not covered.
* The statements take the embedded prejacent as an arbitrary proposition `φ'` and the environment
  as a bare function, with no hypothesis on its projectivity signature.

## References

* [fox-2007]
* [spector-2016]
* [bar-lev-fox-2020]
-/

@[expose] public section

namespace Exhaustification

open Set

variable {World World' : Type*} {ALT : Set (Set World)} {φ a : Set World}

/-! ### A map of alternatives -/

/-- Innocent excludability along a map of alternatives. If every world of `φ` has a counterpart in
`φ'` verifying the images of exactly its alternatives, and every world of `φ'` verifies the images
of the alternatives of some world of `φ`, then an alternative is innocently excludable for `φ` iff
its image is for `φ'`. -/
theorem mem_IE_image_iff {φ' : Set World'} {ℓ : Set World → Set World'} (hfin : ALT.Finite)
    (h₁ : ∀ u ∈ φ, ∃ w ∈ φ', ∀ b ∈ ALT, w ∈ ℓ b ↔ u ∈ b)
    (h₂ : ∀ w ∈ φ', ∃ u ∈ φ, ∀ b ∈ ALT, u ∈ b → w ∈ ℓ b) (ha : a ∈ ALT) :
    ℓ a ∈ IE (ℓ '' ALT) φ' ↔ a ∈ IE ALT φ := by
  rw [mem_IE_iff_exhMW_subset_compl _ _ _ (mem_image_of_mem ℓ ha),
    mem_IE_iff_exhMW_subset_compl _ _ _ ha]
  refine ⟨fun h u hu hua ↦ ?_, fun h w hw hwa ↦ ?_⟩
  · obtain ⟨hu, hmin⟩ := mem_exhMW_iff_forall_le.1 hu
    obtain ⟨w, hw, hwu⟩ := h₁ u hu
    refine h (mem_exhMW_iff_forall_le.2 ⟨hw, fun v hv hvw ↦ ?_⟩) ((hwu a ha).2 hua)
    obtain ⟨u', hu', hu'v⟩ := h₂ v hv
    have hle := hmin u' hu' <| altLE_iff.2 fun b hb hu'b ↦
      (hwu b hb).1 (altLE_iff.1 hvw _ (mem_image_of_mem ℓ hb) (hu'v b hb hu'b))
    refine altLE_iff.2 ?_
    rintro _ ⟨b, hb, rfl⟩ hwb
    exact hu'v b hb (altLE_iff.1 hle b hb ((hwu b hb).1 hwb))
  · obtain ⟨hw, hmin⟩ := mem_exhMW_iff_forall_le.1 hw
    obtain ⟨u, hu, huw⟩ := h₂ w hw
    obtain ⟨u₀, hu₀, hu₀u⟩ := exists_mem_exhMW_le hfin hu
    obtain ⟨w₀, hw₀, hw₀u₀⟩ := h₁ u₀ (exhMW_subset hu₀)
    have hle := hmin w₀ hw₀ <| altLE_iff.2 <| by
      rintro _ ⟨b, hb, rfl⟩ hw₀b
      exact huw b hb (altLE_iff.1 hu₀u b hb ((hw₀u₀ b hb).1 hw₀b))
    exact h hu₀ ((hw₀u₀ a ha).1 (altLE_iff.1 hle _ (mem_image_of_mem ℓ ha) hwa))

/-- Innocent includability along a map of alternatives. If every world of the exhaustified `φ`
has a counterpart in the exhaustified `φ'` verifying the images of exactly its alternatives, and
every world of the exhaustified `φ'` verifies only the images of the alternatives of some world of
the exhaustified `φ`, then an alternative is innocently includable for `φ` iff its image is for
`φ'`. -/
theorem mem_II_image_iff {φ' : Set World'} {ℓ : Set World → Set World'} (hfin : ALT.Finite)
    (h₁ : ∀ u ∈ exhᴵᴱ ALT φ, ∃ w ∈ exhᴵᴱ (ℓ '' ALT) φ', ∀ b ∈ ALT, w ∈ ℓ b ↔ u ∈ b)
    (h₂ : ∀ w ∈ exhᴵᴱ (ℓ '' ALT) φ', ∃ u ∈ exhᴵᴱ ALT φ, ∀ b ∈ ALT, w ∈ ℓ b → u ∈ b)
    (ha : a ∈ ALT) : ℓ a ∈ II (ℓ '' ALT) φ' ↔ a ∈ II ALT φ := by
  have key := mem_IE_image_iff (ALT := compl '' ALT) (φ := exhᴵᴱ ALT φ)
    (φ' := exhᴵᴱ (ℓ '' ALT) φ') (ℓ := fun c ↦ (ℓ cᶜ)ᶜ) (a := aᶜ) (hfin.image _) ?_ ?_
    (mem_image_of_mem _ ha)
  · rw [mem_II_iff_compl_mem_IE, mem_II_iff_compl_mem_IE, image_image]
    rw [image_image] at key
    simpa only [compl_compl] using key
  · intro u hu
    obtain ⟨w, hw, hwu⟩ := h₁ u hu
    refine ⟨w, hw, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    rw [compl_compl]
    exact not_congr (hwu b hb)
  · intro w hw
    obtain ⟨u, hu, huw⟩ := h₂ w hw
    refine ⟨u, hu, ?_⟩
    rintro _ ⟨b, hb, rfl⟩ hub
    rw [compl_compl]
    exact fun hwb ↦ hub (huw b hb hwb)

/-! ### A world verifying only the entailed alternatives -/

section Entailed

variable {ℓ : Set World → Set World'} {w : World'}

/-- A world of `ℓ φ` verifying only the images of the alternatives that `φ` entails survives
exhaustification, when `ℓ` is monotone. -/
theorem mem_exh_image_of_forall_subset (hℓ : Monotone ℓ) (hwφ : w ∈ ℓ φ)
    (hw : ∀ b ∈ ALT, w ∈ ℓ b → φ ⊆ b) : w ∈ exh (ℓ '' ALT) (ℓ φ) := by
  refine ⟨hwφ, ?_⟩
  rintro _ ⟨b, hb, rfl⟩ hwb
  exact hℓ (hw b hb hwb)

/-- Under a monotone map with a world verifying only the images of the entailed alternatives, an
alternative's image is innocently excludable iff the prejacent does not entail the alternative. -/
theorem mem_IE_image_iff_not_subset (hℓ : Monotone ℓ) (hwφ : w ∈ ℓ φ)
    (hw : ∀ b ∈ ALT, w ∈ ℓ b → φ ⊆ b) (ha : a ∈ ALT) :
    ℓ a ∈ IE (ℓ '' ALT) (ℓ φ) ↔ ¬ φ ⊆ a := by
  rw [mem_IE_iff_not_subset ⟨w, mem_exh_image_of_forall_subset hℓ hwφ hw⟩ (mem_image_of_mem _ ha)]
  exact not_congr ⟨fun h ↦ hw a ha (h hwφ), fun h ↦ hℓ h⟩

/-- Under a monotone map with a world verifying only the images of the entailed alternatives,
innocent exclusion and inclusion are plain exhaustification. -/
theorem exhII_image_eq_exh (hℓ : Monotone ℓ) (hwφ : w ∈ ℓ φ) (hw : ∀ b ∈ ALT, w ∈ ℓ b → φ ⊆ b) :
    exhᴵᴱ⁺ᴵᴵ (ℓ '' ALT) (ℓ φ) = exh (ℓ '' ALT) (ℓ φ) :=
  exhII_eq_exh_of_nonempty _ _ ⟨w, mem_exh_image_of_forall_subset hℓ hwφ hw⟩

end Entailed

end Exhaustification
