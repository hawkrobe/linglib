/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.ArgumentStructure.Relation.Control
public import Linglib.Semantics.Quantifier.Defs

/-!
# Dowty (1985): On Recent Analyses of the Semantics of Control

The infinitive complement of an Equi or Raising verb may be taken to denote a proposition or a
property. On the first analysis an Equi verb is a relation `r` between a proposition and a
noun-phrase meaning and a Raising verb is a property `S` of propositions; on the second both are
relations `δ` between a property and a noun-phrase meaning. The first kind of meaning is carried to
the second by one of

* `fR S V Q = S (V Q)`,
* `fE r V Q`, which holds at `w` when `Q` holds of the individuals `x` with
  `w ∈ r (V x) x`,
* `fE' r V Q = r (V Q) Q`,

and `fE` and `fE'` agree at individuals. The relations of the form `fE' r` are those controlled at
their subject, and the relations of the form `fR S` are those raising at it and reading nothing
else of it: `δ V Q = δ V' Q'` whenever `V Q = V' Q'`. A relation that is raising at individuals
entails of an individual subject only what it entails of every individual. `fE` of a relation that ignores its subject is raising at
individuals and need not be raising.

## Implementation notes

A noun-phrase meaning is a quantifier over entities, the same at every world. Propositions are
sets of worlds, so the necessary equivalence of two propositions is their equality. The paper's
arguments from dummy subjects and from mixed Raising-Equi verbs are not formalized.

## References

* [dowty-1985]
* [klein-sag-1985]
-/

@[expose] public section

namespace Dowty1985

open ArgumentStructure Quantifier

variable {E W : Type*} {δ : (Quantifier E → Set W) → Quantifier E → Set W}

/-- (21): the relation to a property given by a property `S` of propositions, the composition of
`S` with the complement. -/
def fR (S : Set W → Set W) : (Quantifier E → Set W) → Quantifier E → Set W :=
  fun V Q ↦ S (V Q)

/-- (21): the relation to a property given by a relation `r` to a proposition, with the subject
quantifying over the individuals that `r` relates to the proposition the complement forms with
them. -/
def fE (r : Set W → Quantifier E → Set W) : (Quantifier E → Set W) → Quantifier E → Set W :=
  fun V Q ↦ {w | Q {x | w ∈ r (V (individual x)) (individual x)}}

/-- (8), (27): the relation to a property given by a relation `r` to a proposition, taken at the
proposition the complement forms with the subject. -/
def fE' (r : Set W → Quantifier E → Set W) : (Quantifier E → Set W) → Quantifier E → Set W :=
  fun V Q ↦ r (V Q) Q

-- p. 306
theorem fE_individual (r : Set W → Quantifier E → Set W) (V : Quantifier E → Set W) (x : E) :
    fE r V (individual x) = fE' r V (individual x) :=
  rfl

-- p. 299
/-- A relation between a property and a noun-phrase meaning comes from a relation to a proposition
exactly when it reads the property only at that noun-phrase meaning, so the latter describes a
function of two things. -/
theorem exists_eq_fE'_iff : (∃ r, δ = fE' r) ↔ IsControlledAt δ (id : Quantifier E → _) :=
  isControlledAt_coe_iff.trans
    (exists_congr fun _ ↦ ⟨fun h ↦ funext₂ h, fun h P Q ↦ congrFun₂ h P Q⟩) |>.symm

/-- (13), (15): a relation comes from a property of propositions exactly when it forms the same
proposition with any two complements and subjects that form the same proposition. -/
theorem exists_eq_fR_iff : (∃ S, δ = fR S) ↔ IsRaisingAt δ id fun _ ↦ () :=
  isRaisingAt_iff.trans ⟨fun ⟨S, h⟩ ↦ ⟨(S · ()), funext₂ h⟩,
    fun ⟨S, h⟩ ↦ ⟨fun φ _ ↦ S φ, fun P Q ↦ congrFun₂ h P Q⟩⟩ |>.symm

/-- (19): a Raising relation is raising at individuals. -/
theorem isRaisingAt_individual (h : IsRaisingAt δ id fun _ ↦ ()) :
    IsRaisingAt (comapArgs individual δ) individual fun _ ↦ () :=
  h.comapArgs individual

/-- (18), (19): `fE` of a relation to a proposition that ignores its subject is raising at
individuals. -/
theorem isRaisingAt_individual_fE (S : Set W → Set W) :
    IsRaisingAt (comapArgs individual (fE fun φ (_ : Quantifier E) ↦ S φ)) individual
      fun _ ↦ () :=
  fun _ _ _ _ hPQ _ ↦ congrArg S hPQ

/-- Such a relation need not be raising, since it reads its complement only at individuals. -/
example : ¬ IsRaisingAt (fE fun φ (_ : Quantifier Bool) ↦ (φ : Set Unit)) id fun _ ↦ () :=
    fun h ↦ by
  have h₁ := congrArg (() ∈ ·) <| @h (fun Q ↦ {_w | Q = Set.Nonempty}) (fun _ ↦ Set.univ)
    Set.Nonempty (· = Set.univ) (by simp) rfl
  obtain ⟨x, hx⟩ := (iff_of_eq h₁).2 (Set.eq_univ_of_forall fun _ ↦ trivial)
  have h₂ := congrFun (show individual x = _ from hx) {!x}
  cases x <;> simp [individual] at h₂

-- (9), (19)
/-- What a relation that is raising at individuals entails of an individual subject, it entails
of every individual. -/
theorem subset_of_isRaisingAt_individual
    (h : IsRaisingAt (comapArgs individual δ) individual fun _ ↦ ()) {α : Quantifier E → Set W}
    (hα : ∀ P x, δ P (individual x) ⊆ α (individual x))
    (P : Quantifier E → Set W) (x y : E) : δ P (individual x) ⊆ α (individual y) :=
  h.le_of_le hα P rfl

-- p. 304
/-- The Raising relations are a proper subclass of the relations between a property and a
noun-phrase meaning: a relation that holds when the subject has the property and is `true` reads
its subject as such. -/
example : ¬ IsRaisingAt
    (fE' fun (φ : Set Unit) (Q : Quantifier Bool) ↦ {w | w ∈ φ ∧ Q {true}}) id fun _ ↦ () :=
    fun h ↦ by
  have := congrArg (() ∈ ·) <| @h (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) (individual true)
    (individual false) rfl rfl
  simp [fE', individual] at this

end Dowty1985
