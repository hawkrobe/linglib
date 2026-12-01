module

public import Linglib.Semantics.Exhaustification.Environment.Basic
public import Linglib.Logic.Natural.Environment
public import Mathlib.Data.Set.Finite.Basic

/-!
# Innocent exclusion by the signature of an environment

An environment between propositions carries a projectivity signature. When the signature is
additive, the environment has a world for each point that verifies the images of exactly the
propositions true at the point, and there are finitely many points, the innocently excludable
alternatives of the embedded prejacent are the images of those of the prejacent. When the sign of
the signature is positive and some world verifies the embedded prejacent and only the images of
the alternatives the prejacent entails, an alternative is innocently excludable exactly when the
prejacent does not entail it.

## Main results

* `Exhaustification.mem_IE_image_iff_of_le_additive`: under an additive environment with a world
  for each point, an embedded alternative is innocently excludable iff the alternative is.
* `Exhaustification.mem_IE_image_iff_not_subset_of_sign_eq_one`: under an environment of positive
  sign with a world verifying only the entailed alternatives, an embedded alternative is
  innocently excludable iff the prejacent does not entail the alternative.

## Implementation notes

* An additive map preserves binary joins. It sends a finite nonempty set to the join of the images
  of its points, which is where the finiteness of the points and the consistency of the prejacent
  are used.
* The signature of a composite environment is the product of the signatures, so both results
  apply to a composite whose product is additive or of positive sign.

## References

* [icard-2012]
* [fox-2007]
-/

@[expose] public section

namespace Exhaustification

open Set NaturalLogic

variable {World World' : Type*} {ALT : Set (Set World)} {φ a : Set World}

/-- A map of sets that preserves binary unions sends a finite nonempty set into the union of the
images of its points. -/
theorem exists_mem_image_singleton {f : Set World → Set World'}
    (hf : ∀ p q, f (p ∪ q) = f p ∪ f q) {s : Set World} (hs : s.Finite) (hne : s.Nonempty)
    {w : World'} (hw : w ∈ f s) : ∃ u ∈ s, w ∈ f {u} := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact (not_nonempty_empty hne).elim
  | @insert u s _ _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨u, mem_insert u _, by simpa using hw⟩
    · rw [insert_eq, hf] at hw
      rcases hw with h | h
      · exact ⟨u, mem_insert u s, h⟩
      · obtain ⟨v, hv, hwv⟩ := ih hs' h
        exact ⟨v, mem_insert_of_mem u hv, hwv⟩

/-- Under an additive environment with a world for each point, over finitely many points, an
embedded alternative is innocently excludable iff the alternative is. -/
theorem mem_IE_image_iff_of_le_additive [Finite World] (e : Environment (Set World) (Set World'))
    (he : e.signature ≤ .additive) (hatom : ∀ u, ∃ w, ∀ b, w ∈ e b ↔ u ∈ b) (hfin : ALT.Finite)
    (hφ : φ.Nonempty) (ha : a ∈ ALT) : e a ∈ IE (e '' ALT) (e φ) ↔ a ∈ IE ALT φ := by
  obtain ⟨hadd, -⟩ := ProjectivitySignature.holdsFor_additive_iff.1 (e.holdsFor.of_le he)
  refine mem_IE_image_iff hfin (fun u hu ↦ ?_) (fun w hw ↦ ?_) ha
  · obtain ⟨w, hw⟩ := hatom u
    exact ⟨w, (hw φ).2 hu, fun b _ ↦ hw b⟩
  · obtain ⟨u, hu, hwu⟩ := exists_mem_image_singleton hadd φ.toFinite hφ hw
    exact ⟨u, hu, fun b _ hub ↦ Monotone.of_map_sup hadd (singleton_subset_iff.2 hub) hwu⟩

/-- Under an environment of positive sign with a world verifying only the images of the entailed
alternatives, an embedded alternative is innocently excludable iff the prejacent does not entail
the alternative. -/
theorem mem_IE_image_iff_not_subset_of_sign_eq_one (e : Environment (Set World) (Set World'))
    (he : e.signature.sign = 1) {w : World'} (hwφ : w ∈ e φ) (hw : ∀ b ∈ ALT, w ∈ e b → φ ⊆ b)
    (ha : a ∈ ALT) : e a ∈ IE (e '' ALT) (e φ) ↔ ¬ φ ⊆ a :=
  mem_IE_image_iff_not_subset (e.monotone_of_sign_eq_one he) hwφ hw ha

end Exhaustification
