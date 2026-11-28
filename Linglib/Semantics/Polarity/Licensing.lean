/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Negation.Strength.Basic
public import Linglib.Semantics.Presupposition.Strawson

/-!
# Licensing conditions

A polarity item is licensed by the context it stands in, and the context is a function: the
meaning of the sentence as a function of what stands in the position of the item. A construction
leaves things open, such as the model and the restrictor of a quantifier, so it gives a family of
such functions.

A context *licenses the weak items* if it reverses entailment and is not upward entailing as
well. A presupposing context is judged with its presupposition granted, on Strawson entailment.
A context *licenses the strong items* if it licenses the weak ones and its meaning still reverses
entailment once its presupposition and its direct implicature are counted. The implicature is
given as a second family, the enriched meaning.

## Main definitions

* `PolarityItem.LicensesWeak`, `PolarityItem.StrawsonLicensesWeak`: the conditions on the weak
  items, for a family of maps between Boolean algebras and for a family of maps into trivalent
  propositions.
* `PolarityItem.LicensesOfStrength`, `PolarityItem.StrawsonLicensesOfStrength`: the conditions on
  the items of a strength of negation.
* `PolarityItem.LicensesStrong`, `PolarityItem.StrawsonLicensesStrong`: the conditions on the
  strong items, on a meaning enriched by its implicature.

## Implementation notes

* The conditions are predicates on families of functions, with no type of contexts between. A
  study names the functions of the constructions its data has and states its predictions on them.
* A family is upward entailing when all its members are, so a family that reverses entailment
  licenses the weak items unless every member is constant.

## References

* [ladusaw-1979]
* [von-fintel-1999]
* [gajewski-2011]
-/

@[expose] public section

namespace PolarityItem

variable {P : Type*} {α β W : P → Type*} [∀ p, BooleanAlgebra (α p)] [∀ p, BooleanAlgebra (β p)]

/-- A family of contexts licenses the weak items if each reverses entailment and they are not
all upward entailing as well. -/
def LicensesWeak (f : ∀ p, α p → β p) : Prop := (∀ p, Antitone (f p)) ∧ ¬ ∀ p, Monotone (f p)

/-- A family of presupposing contexts licenses the weak items if each reverses entailment and
they are not all upward entailing as well, with the presupposition granted. -/
def StrawsonLicensesWeak (g : ∀ p, α p → W p → Trivalent) : Prop :=
  (∀ p, Presupposition.IsStrawsonDE (g p)) ∧ ¬ ∀ p, Presupposition.IsStrawsonUE (g p)

/-- A family of contexts licenses the items of a strength of negation if it licenses the weak
ones and each context has the strength. These are Zwarts's classes, the weak, strong and
superstrong items, with the condition of the weak items added. -/
def LicensesOfStrength (f : ∀ p, α p → β p) (s : Negation.Strength) : Prop :=
  LicensesWeak f ∧ ∀ p, Negation.HasStrength (f p) s

/-- A family of presupposing contexts licenses the items of a strength if it licenses the weak
ones and each context has the strength with its presupposition counted. -/
def StrawsonLicensesOfStrength (g : ∀ p, α p → W p → Trivalent) (s : Negation.Strength) : Prop :=
  StrawsonLicensesWeak g ∧ ∀ p, Negation.HasStrength (fun x ↦ Trivalent.posExt (g p x)) s

/-- A family of contexts with enriched meaning `f'` licenses the strong items if it licenses the
weak ones and the enriched meaning reverses entailment. -/
def LicensesStrong (f f' : ∀ p, α p → β p) : Prop := LicensesWeak f ∧ ∀ p, Antitone (f' p)

/-- A family of presupposing contexts licenses the strong items if it licenses the weak ones and
still reverses entailment with the presupposition counted. -/
def StrawsonLicensesStrong (g : ∀ p, α p → W p → Trivalent) : Prop :=
  StrawsonLicensesWeak g ∧ ∀ p, Antitone fun x ↦ Trivalent.posExt (g p x)

/-- A single context, as a family with one member, licenses the weak items exactly when it
reverses entailment and is not upward entailing as well. -/
theorem licensesWeak_const {ι : Type*} [Nonempty ι] {A B : Type*} [BooleanAlgebra A]
    [BooleanAlgebra B] {f : A → B} :
    LicensesWeak (fun _ : ι ↦ f) ↔ Antitone f ∧ ¬ Monotone f := by
  simp [LicensesWeak]

theorem LicensesOfStrength.of_le {f : ∀ p, α p → β p} {s t : Negation.Strength}
    (h : LicensesOfStrength f t) (hst : s ≤ t) : LicensesOfStrength f s :=
  ⟨h.1, fun p ↦ (h.2 p).of_le hst⟩

/-- A family each of whose contexts has a strength of negation licenses the items of that
strength unless the contexts are all upward entailing as well. -/
theorem licensesOfStrength_iff {f : ∀ p, α p → β p} {s : Negation.Strength}
    (hn : ¬ ∀ p, Monotone (f p)) :
    LicensesOfStrength f s ↔ ∀ p, Negation.HasStrength (f p) s :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun p ↦ (h p).of_le (Negation.Strength.monotoneDecreasing_le s), hn⟩, h⟩⟩

theorem LicensesStrong.licensesWeak {f f' : ∀ p, α p → β p} (h : LicensesStrong f f') :
    LicensesWeak f := h.1

/-- A family without an implicature licenses the strong items exactly when it licenses the weak
ones. -/
theorem licensesStrong_self_iff {f : ∀ p, α p → β p} : LicensesStrong f f ↔ LicensesWeak f :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩

end PolarityItem
