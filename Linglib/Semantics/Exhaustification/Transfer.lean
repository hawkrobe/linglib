module

public import Linglib.Semantics.Exhaustification.InnocentExclusion
public import Mathlib.Basic.Rel

/-!
# Innocent exclusion along a map of alternatives

Let `ℓ` send the alternatives of a prejacent `φ` to propositions about a second kind of world, and
let `φ'` be a prejacent there. Suppose that every world of `φ` has a counterpart in `φ'` verifying
the images of exactly the alternatives it verifies, and that every world of `φ'` verifies the
images of all the alternatives verified by some world of `φ`. Then, over finitely many
alternatives, an alternative is innocently excludable for `φ` exactly when its image is innocently
excludable for `φ'`.

Possibility along an accessibility relation `R` is such a map when every point is the only point
some world accesses: the alternatives of `R.preimage φ` are the `R.preimage a`, and the innocently
excludable ones are the images of those of `φ`. Necessity is not. When some world accesses exactly
the points of `φ`, that world verifies only the alternatives `R.core a` that `R.core φ` entails, so
exhaustification is consistent and every other alternative is innocently excludable.

## Main results

* `Exhaustification.mem_IE_image_iff`: innocent excludability along a map of alternatives.
* `Exhaustification.mem_IE_image_preimage_iff`: a possibility alternative is innocently excludable
  iff the alternative is.
* `Exhaustification.mem_exhIE_image_preimage_iff`: innocent exclusion of a possibility statement
  denies the possibility of each innocently excludable alternative.
* `Exhaustification.mem_IE_image_core_iff`: a necessity alternative is innocently excludable iff
  the prejacent does not entail the alternative.

## Implementation notes

* A proposition is embedded with its alternatives: the alternatives of `ℓ φ` are the `ℓ a` for `a`
  an alternative of `φ`. Alternatives formed with a second operator, such as the possibility
  statements beside the necessity ones, are not covered.
* The hypothesis on `R` in the possibility case says that the frame has, for each point, a world
  accessing that point alone. It holds when worlds are sets of points and a world accesses its
  members.

## References

* [fox-2007]
* [spector-2016]
-/

@[expose] public section

namespace Exhaustification

open Set
open scoped SetRel

variable {World World' W : Type*} {ALT : Set (Set World)} {φ a : Set World}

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

/-! ### Possibility -/

section Preimage

variable (R : SetRel W World)

/-- Where every point is the only point some world accesses, a possibility alternative is
innocently excludable iff the alternative is. -/
theorem mem_IE_image_preimage_iff (hR : ∀ u, ∃ w, ∀ v, w ~[R] v ↔ v = u) (hfin : ALT.Finite)
    (ha : a ∈ ALT) : R.preimage a ∈ IE (R.preimage '' ALT) (R.preimage φ) ↔ a ∈ IE ALT φ := by
  refine mem_IE_image_iff hfin (fun u hu ↦ ?_)
    (fun w ⟨u, hu, hwu⟩ ↦ ⟨u, hu, fun b _ hub ↦ ⟨u, hub, hwu⟩⟩) ha
  obtain ⟨w, hw⟩ := hR u
  exact ⟨w, ⟨u, hu, (hw u).2 rfl⟩, fun b _ ↦
    ⟨fun ⟨v, hv, hwv⟩ ↦ (hw v).1 hwv ▸ hv, fun hub ↦ ⟨u, hub, (hw u).2 rfl⟩⟩⟩

/-- Innocent exclusion of a possibility statement denies the possibility of each innocently
excludable alternative of its prejacent. -/
theorem mem_exhIE_image_preimage_iff (hR : ∀ u, ∃ w, ∀ v, w ~[R] v ↔ v = u) (hfin : ALT.Finite)
    {w : W} : w ∈ exhᴵᴱ (R.preimage '' ALT) (R.preimage φ) ↔
      w ∈ R.preimage φ ∧ ∀ a ∈ IE ALT φ, w ∉ R.preimage a := by
  rw [mem_exhIE_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h a ha ↦ h _ ((mem_IE_image_preimage_iff R hR hfin ha.1).2 ha), fun h b hb ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := hb.1
  exact h a ((mem_IE_image_preimage_iff R hR hfin ha).1 hb)

end Preimage

/-! ### Necessity -/

section Core

variable (R : SetRel W World) {w : W}

/-- A world accessing exactly the points of the prejacent verifies only the necessity alternatives
that the necessity of the prejacent entails. -/
theorem mem_exh_image_core (hw : ∀ v, w ~[R] v ↔ v ∈ φ) : w ∈ exh (R.core '' ALT) (R.core φ) := by
  refine ⟨fun v hv ↦ (hw v).1 hv, ?_⟩
  rintro _ ⟨a, -, rfl⟩ hwa
  exact R.core_mono fun v hv ↦ hwa ((hw v).2 hv)

/-- Where some world accesses exactly the points of the prejacent, a necessity alternative is
innocently excludable iff the prejacent does not entail the alternative. -/
theorem mem_IE_image_core_iff (hw : ∀ v, w ~[R] v ↔ v ∈ φ) (ha : a ∈ ALT) :
    R.core a ∈ IE (R.core '' ALT) (R.core φ) ↔ ¬ φ ⊆ a := by
  rw [mem_IE_iff_not_subset ⟨w, mem_exh_image_core R hw⟩ (mem_image_of_mem _ ha)]
  exact not_congr ⟨fun h v hv ↦ h (fun v' hv' ↦ (hw v').1 hv') ((hw v).2 hv),
    fun h ↦ R.core_mono h⟩

theorem exhIE_image_core (hw : ∀ v, w ~[R] v ↔ v ∈ φ) :
    exhᴵᴱ (R.core '' ALT) (R.core φ) = exh (R.core '' ALT) (R.core φ) :=
  exhIE_eq_exh_of_nonempty _ _ ⟨w, mem_exh_image_core R hw⟩

end Core

end Exhaustification
