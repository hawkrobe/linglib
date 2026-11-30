module

public import Mathlib.Order.Concept

/-!
# Restrictions of the alternatives

The reading of a sentence depends on the set of alternatives its exhaustivity operator ranges
over, and a restriction replaces that set by a subset. With the reading given as a function `m`
of the set kept, three constraints on a restriction `A` of the alternatives `F` are in use. It
weakens when `m F ⊆ m A`. It is irredundant when `m A ⊆ m B` for no larger `B`. It strictly
weakens when `m B ⊂ m A` for every larger `B`, which is irredundancy together with weakening
against every larger restriction, and is irredundancy alone for an antitone reading. For a reading
that conjoins one condition per alternative kept, the irredundant restrictions are the closed sets
of the polarity between worlds and alternatives.

## Main definitions

* `Exhaustification.IsWeakeningRestriction`: the reading over all the alternatives entails the
  reading over the restriction.
* `Exhaustification.IsIrredundantRestriction`: the reading over the restriction entails the
  reading over no larger one.
* `Exhaustification.IsStrictlyWeakeningRestriction`: the reading over every larger restriction
  asymmetrically entails the reading over the restriction.

## Main results

* `Exhaustification.isStrictlyWeakeningRestriction_iff`: strict weakening is irredundancy together
  with weakening against every larger restriction.
* `Exhaustification.isIrredundantRestriction_iff_of_forall_eq`: for a conjunctive reading, a
  restriction is irredundant exactly when it contains every alternative whose condition its
  reading entails.

## References

* [crnic-chemla-fox-2015]
* [bar-lev-2021]
* [crnic-2026b]
-/

@[expose] public section

namespace Exhaustification

variable {ι W : Type*} {m : Set ι → Set W} {F A : Set ι}

/-- A restriction `A` of the alternatives `F` weakens when the reading over `F` entails the
reading over `A` ([bar-lev-2021]). -/
def IsWeakeningRestriction (m : Set ι → Set W) (F A : Set ι) : Prop :=
  A ⊆ F ∧ m F ⊆ m A

/-- A restriction `A` of the alternatives `F` is irredundant when its reading entails the reading
over no larger restriction ([crnic-2026b]). -/
def IsIrredundantRestriction (m : Set ι → Set W) (F A : Set ι) : Prop :=
  A ⊆ F ∧ ∀ B, A ⊂ B → B ⊆ F → ¬ m A ⊆ m B

/-- A restriction `A` of the alternatives `F` strictly weakens when the reading over every larger
restriction asymmetrically entails its reading ([crnic-chemla-fox-2015]). -/
def IsStrictlyWeakeningRestriction (m : Set ι → Set W) (F A : Set ι) : Prop :=
  A ⊆ F ∧ ∀ B, A ⊂ B → B ⊆ F → m B ⊂ m A

/-- Strict weakening is irredundancy together with weakening against every larger restriction. -/
theorem isStrictlyWeakeningRestriction_iff :
    IsStrictlyWeakeningRestriction m F A ↔
      (∀ B, A ⊂ B → B ⊆ F → m B ⊆ m A) ∧ IsIrredundantRestriction m F A :=
  ⟨fun h ↦ ⟨fun B hAB hB ↦ (h.2 B hAB hB).subset, h.1, fun B hAB hB ↦ (h.2 B hAB hB).not_subset⟩,
    fun h ↦ ⟨h.2.1, fun B hAB hB ↦ ⟨h.1 B hAB hB, h.2.2 B hAB hB⟩⟩⟩

theorem IsStrictlyWeakeningRestriction.isWeakeningRestriction
    (h : IsStrictlyWeakeningRestriction m F A) : IsWeakeningRestriction m F A :=
  ⟨h.1, (eq_or_ssubset_of_subset h.1).elim (fun e ↦ e ▸ subset_rfl)
    fun hlt ↦ (h.2 F hlt subset_rfl).subset⟩

theorem isStrictlyWeakeningRestriction_iff_of_antitone (hm : Antitone m) :
    IsStrictlyWeakeningRestriction m F A ↔ IsIrredundantRestriction m F A :=
  isStrictlyWeakeningRestriction_iff.trans (and_iff_right fun _ hAB _ ↦ hm hAB.subset)

/-- For a reading that conjoins a condition per alternative kept, a restriction is irredundant
exactly when it contains every alternative whose condition its reading entails. -/
theorem isIrredundantRestriction_iff_of_forall_eq {r : W → ι → Prop} {p : Set W}
    (hm : ∀ B ⊆ F, m B = p ∩ lowerPolar r B) :
    IsIrredundantRestriction m F A ↔ A ⊆ F ∧ F ∩ upperPolar r (m A) ⊆ A := by
  refine and_congr_right fun hA ↦ ⟨fun h i ⟨hi, hpol⟩ ↦ by_contra fun hiA ↦
    h _ (Set.ssubset_insert hiA) (Set.insert_subset hi hA) fun w hw ↦ ?_, fun h B hlt hB hsub ↦ ?_⟩
  · have hw' : w ∈ p ∩ lowerPolar r A := hm A hA ▸ hw
    rw [hm _ (Set.insert_subset hi hA)]
    exact ⟨hw'.1, fun j hj ↦ hj.elim (fun e ↦ e ▸ hpol hw) fun hj ↦ hw'.2 hj⟩
  · obtain ⟨i, hiB, hiA⟩ := Set.exists_of_ssubset hlt
    exact hiA (h ⟨hB hiB, fun w hw ↦ (hm B hB ▸ hsub hw : w ∈ p ∩ lowerPolar r B).2 hiB⟩)

end Exhaustification
