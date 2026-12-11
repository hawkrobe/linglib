module

public import Linglib.Semantics.Modality.DomainSemantics
public import Linglib.Semantics.Dynamic.Consequence

/-!
# Updates of domain semantics

A sentence of domain semantics updates an information state by keeping the worlds at which it is
true relative to that state. The states that accept the sentence are the fixed points of this
update, so informational consequence is the third notion of validity of update semantics, and the
updates of *might* and *must* are the tests of that semantics.

The update of a proposition is monotone, and *might*, meets and joins keep an update monotone.
Conversely a sentence with a monotone update has the update of a sentence built from propositions
by these operations, with joins and meets of any size.

## Main definitions

* `DomainSemantics.Sentence.update`: the update of a state with a sentence.

## Main results

* `DomainSemantics.Sentence.isFixedPt_update_iff`: a state accepts a sentence exactly when the
  update leaves it unchanged.
* `DomainSemantics.Sentence.update_might`, `DomainSemantics.Sentence.update_must`: the updates of
  the modals are the tests of update semantics.
* `DomainSemantics.Sentence.monotone_update_ofProp`,
  `DomainSemantics.Sentence.monotone_update_might`: the updates of propositions and of *might*
  are monotone.
* `DomainSemantics.Sentence.update_eq_update_iSup`: a monotone update is the update of a join of
  meets of propositions and *might* claims.
* `DomainSemantics.informationalConsequence_iff_preservesAcceptance`: informational consequence
  is preservation of acceptance by the updates.

## References

* [yalcin-2007]
* [veltman-1996]
-/

@[expose] public section

namespace DomainSemantics

open DynamicSemantics

variable {W : Type*}

namespace Sentence

variable (φ : Sentence W) {s : Set W}

/-- The update of a state with a sentence keeps the worlds at which the sentence is true relative
to the state. -/
def update : CCP W := fun s ↦ {w ∈ s | φ s w}

@[simp] theorem mem_update {w : W} : w ∈ φ.update s ↔ w ∈ s ∧ φ s w := .rfl

/-- A state accepts a sentence exactly when updating with the sentence leaves it unchanged. -/
theorem isFixedPt_update_iff : Function.IsFixedPt φ.update s ↔ φ.AcceptedIn s :=
  Set.sep_eq_self_iff_mem_true

theorem update_ofProp (p : Set W) : (ofProp p).update = CCP.up p := rfl

theorem update_might : φ.might.update = CCP.might φ.update := rfl

theorem update_must : φ.must.update = CCP.must φ.update := by
  ext s w
  simp [update, must, CCP.must, Set.sep_eq_self_iff_mem_true]

theorem fixedPoints_update : Function.fixedPoints φ.update = {s | φ.AcceptedIn s} :=
  Set.ext fun _ ↦ φ.isFixedPt_update_iff

theorem update_le : φ.update ≤ id := fun _ ↦ Set.sep_subset _ _

theorem update_inf (φ ψ : Sentence W) : (φ ⊓ ψ).update = φ.update ⊓ ψ.update := by
  ext s w; exact and_and_left

theorem update_sup (φ ψ : Sentence W) : (φ ⊔ ψ).update = φ.update ⊔ ψ.update := by
  ext s w; exact and_or_left

/-! ### Monotone updates -/

theorem monotone_update_ofProp (p : Set W) : Monotone (ofProp p).update :=
  (CCP.isAdditive_up p).monotone

variable {φ} in
theorem monotone_update_might (h : Monotone φ.update) : Monotone φ.might.update :=
  fun _ _ hst _ ⟨hw, v, hv, hφ⟩ ↦ ⟨hst hw, v, h hst ⟨hv, hφ⟩⟩

variable {φ} in
/-- A sentence with a monotone update has the update of a join of meets of propositions and
*might* claims: one disjunct for each state `t` and world `w` that survives the update of `t`,
true at `w` in the states that include `t`. -/
theorem update_eq_update_iSup (h : Monotone φ.update) :
    φ.update =
      (⨆ t : Set W, ⨆ w ∈ φ.update t, ofProp {w} ⊓ ⨅ v ∈ t, (ofProp {v}).might).update := by
  ext s w
  simp only [mem_update, iSup_apply, iSup_Prop_eq, Pi.inf_apply, inf_Prop_eq, iInf_apply,
    iInf_Prop_eq, ofProp, might, Set.mem_singleton_iff, exists_eq_right, exists_prop]
  constructor
  · exact fun hw ↦ ⟨hw.1, s, w, hw, rfl, fun _ hv ↦ hv⟩
  · rintro ⟨-, t, _, hw, rfl, ht⟩
    exact h (fun _ hv ↦ ht _ hv) hw

end Sentence

variable {φ : Sentence W}

/-- Informational consequence is preservation of acceptance by the updates of the sentences. -/
theorem informationalConsequence_iff_preservesAcceptance {ψs : List (Sentence W)} :
    InformationalConsequence {ψ | ψ ∈ ψs} φ ↔
      PreservesAcceptance (ψs.map Sentence.update) φ.update := by
  simp [InformationalConsequence, Consequence.Entails, PreservesAcceptance,
    Sentence.isFixedPt_update_iff]

end DomainSemantics
