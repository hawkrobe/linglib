module

public import Linglib.Semantics.Modality.DomainSemantics
public import Linglib.Semantics.Dynamic.Consequence

/-!
# Updates of domain semantics

A sentence of domain semantics updates an information state by keeping the worlds at which it is
true relative to that state. The states that accept the sentence are the fixed points of this
update, so informational consequence is the third notion of validity of update semantics, and the
updates of *might* and *must* are the tests of that semantics.

## Main definitions

* `DomainSemantics.Sentence.update`: the update of a state with a sentence.

## Main results

* `DomainSemantics.Sentence.isFixedPt_update_iff`: a state accepts a sentence exactly when the
  update leaves it unchanged.
* `DomainSemantics.Sentence.update_might`, `DomainSemantics.Sentence.update_must`: the updates of
  the modals are the tests of update semantics.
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

end Sentence

variable {φ : Sentence W}

/-- Informational consequence is preservation of acceptance by the updates of the sentences. -/
theorem informationalConsequence_iff_preservesAcceptance {ψs : List (Sentence W)} :
    InformationalConsequence {ψ | ψ ∈ ψs} φ ↔
      PreservesAcceptance (ψs.map Sentence.update) φ.update := by
  simp [InformationalConsequence, Consequence.Entails, PreservesAcceptance,
    Sentence.isFixedPt_update_iff]

end DomainSemantics
