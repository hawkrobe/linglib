module

public import Linglib.Semantics.Exhaustification.Environment.Basic
public import Mathlib.Basic.Rel

/-!
# Innocent exclusion under possibility and necessity

Possibility along an accessibility relation `R` embeds a prejacent `φ` as `R.preimage φ` and each
alternative `a` as `R.preimage a`. When every point is the only point some world accesses, the
innocently excludable alternatives of the possibility statement are the images of those of `φ`.
Relations with this property are closed under composition, so the same holds of iterated
possibility. Necessity embeds `φ` as `R.core φ`. When some world accesses exactly the points of
`φ`, that world verifies only the necessity alternatives that the necessity of `φ` entails, so
exhaustification is consistent and every other alternative is innocently excludable. The same
holds of possibility over necessity and of necessity over possibility on frames with the
corresponding worlds.

## Main results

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

* The hypothesis on `R` in the possibility case says that the frame has, for each point, a world
  accessing that point alone. It holds when worlds are sets of points and a world accesses its
  members.
* Iterated possibility and iterated necessity are possibility and necessity along the composite
  relation, by `SetRel.preimage_comp` and `SetRel.core_comp`.

## References

* [fox-2007]
-/

@[expose] public section

namespace Exhaustification

open Set
open scoped SetRel

variable {World World' W : Type*} {ALT : Set (Set World)} {φ a : Set World}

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
