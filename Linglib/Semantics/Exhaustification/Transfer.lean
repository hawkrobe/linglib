module

public import Linglib.Semantics.Exhaustification.InnocentInclusion
public import Mathlib.Basic.Rel

/-!
# Innocent exclusion along a map of alternatives

Let `ℓ` send the alternatives of a prejacent `φ` to propositions about a second kind of world, and
let `φ'` be a prejacent there. Suppose that every world of `φ` has a counterpart in `φ'` verifying
the images of exactly the alternatives it verifies, and that every world of `φ'` verifies the
images of all the alternatives verified by some world of `φ`. Then, over finitely many
alternatives, an alternative is innocently excludable for `φ` exactly when its image is innocently
excludable for `φ'`. The same holds of innocent includability when the worlds of the two
exhaustified prejacents match up, with the second condition reversed.

A monotone map `ℓ` trivializes exclusion when some world verifies `ℓ φ` and only the alternatives
`ℓ a` with `φ ⊆ a`: exhaustification is then consistent, and an alternative is innocently
excludable exactly when the prejacent does not entail it.

Possibility along an accessibility relation `R` is a map of the first kind when every point is the
only point some world accesses: the alternatives of `R.preimage φ` are the `R.preimage a`, and the
innocently excludable ones are the images of those of `φ`. Relations with this property are closed
under composition, so the same holds of iterated possibility. Necessity is a map of the second
kind when some world accesses exactly the points of `φ`, and so are possibility over necessity and
necessity over possibility on frames with the corresponding worlds.

## Main results

* `Exhaustification.mem_IE_image_iff`, `Exhaustification.mem_II_image_iff`: innocent excludability
  and innocent includability along a map of alternatives.
* `Exhaustification.mem_IE_image_iff_not_subset`, `Exhaustification.exhII_image_eq_exh`: under a
  monotone map with a world verifying only the entailed alternatives, an alternative is innocently
  excludable iff the prejacent does not entail it, and inclusion adds nothing.
* `Exhaustification.mem_IE_image_preimage_iff`: a possibility alternative is innocently excludable
  iff the alternative is.
* `Exhaustification.mem_exhIE_image_preimage_iff`: innocent exclusion of a possibility statement
  denies the possibility of each innocently excludable alternative.
* `Exhaustification.exhIE_image_preimage_subset`: that exclusion entails the possibility of the
  innocently exclusive prejacent.
* `Exhaustification.exists_forall_comp_iff_eq`: the frame condition of the possibility case is
  closed under composition of relations.
* `Exhaustification.mem_IE_image_core_iff`, `Exhaustification.mem_IE_image_preimage_core_iff`,
  `Exhaustification.mem_IE_image_core_preimage_iff`: a necessity alternative, a possibly-necessary
  one and a necessarily-possible one are innocently excludable iff the prejacent does not entail
  the alternative.

## Implementation notes

* A proposition is embedded with its alternatives: the alternatives of `ℓ φ` are the `ℓ a` for `a`
  an alternative of `φ`. Alternatives formed with a second operator, such as the possibility
  statements beside the necessity ones, are not covered.
* The hypothesis on `R` in the possibility case says that the frame has, for each point, a world
  accessing that point alone. It holds when worlds are sets of points and a world accesses its
  members.
* Iterated possibility and iterated necessity are possibility and necessity along the composite
  relation, by `SetRel.preimage_comp` and `SetRel.core_comp`.

## References

* [fox-2007]
* [spector-2016]
* [bar-lev-fox-2020]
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

/-- Innocent exclusion of a possibility statement entails the possibility of the innocently
exclusive prejacent. -/
theorem exhIE_image_preimage_subset (hR : ∀ u, ∃ w, ∀ v, w ~[R] v ↔ v = u) (hfin : ALT.Finite) :
    exhᴵᴱ (R.preimage '' ALT) (R.preimage φ) ⊆ R.preimage (exhᴵᴱ ALT φ) := by
  intro w hw
  obtain ⟨⟨u, hu, hwu⟩, h⟩ := (mem_exhIE_image_preimage_iff R hR hfin).1 hw
  exact ⟨u, (mem_exhIE_iff _ _).2 ⟨hu, fun a ha hua ↦ h a ha ⟨u, hua, hwu⟩⟩, hwu⟩

end Preimage

/-- If every point is the only point some world accesses along each of two relations, the same
holds along their composite. -/
theorem exists_forall_comp_iff_eq {R : SetRel W World'} {S : SetRel World' World}
    (hR : ∀ u, ∃ w, ∀ v, w ~[R] v ↔ v = u) (hS : ∀ u, ∃ w, ∀ v, w ~[S] v ↔ v = u) (u : World) :
    ∃ w, ∀ v, w ~[R ○ S] v ↔ v = u := by
  obtain ⟨w', hw'⟩ := hS u
  obtain ⟨w, hw⟩ := hR w'
  exact ⟨w, fun v ↦ ⟨fun ⟨b, hb, hbv⟩ ↦ (hw' v).1 ((hw b).1 hb ▸ hbv),
    fun h ↦ ⟨w', (hw w').2 rfl, (hw' v).2 h⟩⟩⟩

/-! ### Necessity -/

section Core

variable (R : SetRel W World) {w : W}

/-- A world accessing exactly the points of the prejacent verifies only the necessity alternatives
that the necessity of the prejacent entails. -/
theorem mem_exh_image_core (hw : ∀ v, w ~[R] v ↔ v ∈ φ) : w ∈ exh (R.core '' ALT) (R.core φ) :=
  mem_exh_image_of_forall_subset R.core_mono (fun v hv ↦ (hw v).1 hv)
    fun _ _ hwb v hv ↦ hwb ((hw v).2 hv)

/-- Where some world accesses exactly the points of the prejacent, a necessity alternative is
innocently excludable iff the prejacent does not entail the alternative. -/
theorem mem_IE_image_core_iff (hw : ∀ v, w ~[R] v ↔ v ∈ φ) (ha : a ∈ ALT) :
    R.core a ∈ IE (R.core '' ALT) (R.core φ) ↔ ¬ φ ⊆ a :=
  mem_IE_image_iff_not_subset R.core_mono (fun v hv ↦ (hw v).1 hv)
    (fun _ _ hwb v hv ↦ hwb ((hw v).2 hv)) ha

theorem exhIE_image_core (hw : ∀ v, w ~[R] v ↔ v ∈ φ) :
    exhᴵᴱ (R.core '' ALT) (R.core φ) = exh (R.core '' ALT) (R.core φ) :=
  exhIE_eq_exh_of_nonempty _ _ ⟨w, mem_exh_image_core R hw⟩

end Core

/-! ### Possibility over necessity and necessity over possibility -/

section Mixed

variable {R : SetRel W World'} {S : SetRel World' World} {w : W}

/-- Where some world accesses a single world, which accesses exactly the points of the prejacent,
a possibly-necessary alternative is innocently excludable iff the prejacent does not entail the
alternative. -/
theorem mem_IE_image_preimage_core_iff {w' : World'} (hw : ∀ v, w ~[R] v ↔ v = w')
    (hw' : ∀ u, w' ~[S] u ↔ u ∈ φ) (ha : a ∈ ALT) :
    R.preimage (S.core a) ∈ IE ((fun b ↦ R.preimage (S.core b)) '' ALT) (R.preimage (S.core φ)) ↔
      ¬ φ ⊆ a := by
  refine mem_IE_image_iff_not_subset (ℓ := fun b ↦ R.preimage (S.core b))
    (fun _ _ h ↦ R.preimage_mono (S.core_mono h))
    ⟨w', fun u hu ↦ (hw' u).1 hu, (hw w').2 rfl⟩ ?_ ha
  rintro b - ⟨v, hv, hwv⟩ u hu
  exact hv ((hw v).1 hwv ▸ (hw' u).2 hu)

/-- Where some world accesses only worlds that access a point of the prejacent, and for each point
of the prejacent accesses a world accessing that point alone, a necessarily-possible alternative
is innocently excludable iff the prejacent does not entail the alternative. -/
theorem mem_IE_image_core_preimage_iff (hw : ∀ v, w ~[R] v → ∃ u ∈ φ, v ~[S] u)
    (hw' : ∀ u ∈ φ, ∃ v, w ~[R] v ∧ ∀ u', v ~[S] u' → u' = u) (ha : a ∈ ALT) :
    R.core (S.preimage a) ∈ IE ((fun b ↦ R.core (S.preimage b)) '' ALT) (R.core (S.preimage φ)) ↔
      ¬ φ ⊆ a := by
  refine mem_IE_image_iff_not_subset (ℓ := fun b ↦ R.core (S.preimage b))
    (fun _ _ h ↦ R.core_mono (S.preimage_mono h)) (fun v hv ↦ hw v hv) ?_ ha
  intro b _ hwb u hu
  obtain ⟨v, hwv, hv⟩ := hw' u hu
  obtain ⟨u', hu', hvu'⟩ := hwb hwv
  exact hv u' hvu' ▸ hu'

end Mixed

end Exhaustification
