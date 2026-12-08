/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Modal.Basic
public import Linglib.Logic.Trivalent.Quantifier

/-!
# Trivalent modal operators

A modal operator over a trivalent proposition is a trivalent quantifier over the accessible
worlds, so each family of trivalent quantifiers gives a necessity and a possibility. The Strong
Kleene necessity is true where the proposition is true at every accessible world and false where
it is false at some accessible world: its truth set is the classical necessity of the truth set
and its falsity set is the classical possibility of the falsity set. The Weak Kleene necessity has
the same truth set and is undefined as soon as the proposition is undefined at some accessible
world, which is universal projection of a presupposition through the modal, Heim's rule for
attitude verbs. The two agree unless the proposition is false at one accessible world and
undefined at another, where the Strong Kleene necessity is false and the Weak Kleene one
undefined. Haug's quantifiers skip undefined instances, and their necessity is false where the
proposition is false at some accessible world, undefined where it is undefined at every accessible
world, and true otherwise; these are the epistemic *must* and *might* of
[egre-rossi-sprenger-2026b], taken over the worlds of an information state.

## Main definitions

* `Trivalent.boxStrong`, `Trivalent.diamondStrong`: the Strong Kleene necessity and possibility
  along a relation.
* `Trivalent.boxWeak`: the Weak Kleene necessity along a relation.
* `Trivalent.boxHaug`, `Trivalent.diamondHaug`: the necessity and possibility along a relation
  that skip undefined instances.

## Main results

* `Trivalent.posExt_boxStrong`, `Trivalent.negExt_boxStrong`: the extensions of the Strong Kleene
  necessity are the core of the truth set and the preimage of the falsity set.
* `Trivalent.boxWeak_ne_boxStrong_iff`: the two necessities differ exactly where the proposition
  is false at an accessible world and undefined at another.
* `Trivalent.boxWeak_kLE_boxStrong`: the Weak Kleene necessity has at most the information of the
  Strong Kleene one.
* `Trivalent.boxStrong_ofProp_eq_true`: Bochvar's assertion operator commutes with the Strong
  Kleene necessity.
* `Trivalent.negExt_boxHaug`: Haug's necessity is false exactly where the Strong Kleene one is.
* `Trivalent.compl_boxHaug`: Haug's modal operators are dual under Kleene's negation.

## References

* [kleene-1952]
* [heim-1992]
* [fox-2013]
* [george-2014]
* [haug-2014]
* [egre-rossi-sprenger-2026b]
-/

@[expose] public section

namespace Trivalent

open ModalLogic Bilattice
open scoped SetRel

variable {W W' : Type*} (R : SetRel W' W) (φ ψ : W → Trivalent)

/-- The Strong Kleene necessity of `φ` along `R` is the Strong Kleene universal quantifier over
the worlds `R` makes accessible. -/
noncomputable def boxStrong : W' → Trivalent :=
  fun w ↦ forallStrong fun u : {u // w ~[R] u} ↦ φ u

/-- The Strong Kleene possibility of `φ` along `R` is the Strong Kleene existential quantifier
over the worlds `R` makes accessible. -/
noncomputable def diamondStrong : W' → Trivalent :=
  fun w ↦ existsStrong fun u : {u // w ~[R] u} ↦ φ u

/-- The Weak Kleene necessity of `φ` along `R` is the Weak Kleene universal quantifier over the
worlds `R` makes accessible. -/
noncomputable def boxWeak : W' → Trivalent :=
  fun w ↦ forallWeak fun u : {u // w ~[R] u} ↦ φ u

/-- Haug's necessity of `φ` along `R` is Haug's universal quantifier over the worlds `R` makes
accessible. -/
noncomputable def boxHaug : W' → Trivalent :=
  fun w ↦ forallHaug fun u : {u // w ~[R] u} ↦ φ u

/-- Haug's possibility of `φ` along `R` is Haug's existential quantifier over the worlds `R` makes
accessible. -/
noncomputable def diamondHaug : W' → Trivalent :=
  fun w ↦ existsHaug fun u : {u // w ~[R] u} ↦ φ u

variable {R φ ψ} {w : W'}

/-! ### Strong Kleene -/

@[simp] theorem boxStrong_eq_true_iff : boxStrong R φ w = .true ↔ □[R] (φ · = .true) w := by
  simp [boxStrong, Box]

@[simp] theorem boxStrong_eq_false_iff : boxStrong R φ w = .false ↔ ◇[R] (φ · = .false) w := by
  simp [boxStrong, Diamond]

@[simp] theorem boxStrong_eq_undefined_iff :
    boxStrong R φ w = .undefined ↔ □[R] (φ · ≠ .false) w ∧ ◇[R] (φ · = .undefined) w := by
  simp [boxStrong, Box, Diamond]

@[simp] theorem diamondStrong_eq_true_iff :
    diamondStrong R φ w = .true ↔ ◇[R] (φ · = .true) w := by
  simp [diamondStrong, Diamond]

@[simp] theorem diamondStrong_eq_false_iff :
    diamondStrong R φ w = .false ↔ □[R] (φ · = .false) w := by
  simp [diamondStrong, Box]

variable (R φ ψ)

/-- The Strong Kleene necessity is true exactly where the proposition is true throughout the
accessible worlds. -/
theorem posExt_boxStrong : posExt (boxStrong R φ) = R.core (posExt φ) := by
  ext w
  simp [SetRel.core, Box]

/-- The Strong Kleene necessity is false exactly where the proposition is false at an accessible
world. -/
theorem negExt_boxStrong : negExt (boxStrong R φ) = R.preimage (negExt φ) := by
  ext w
  simp [SetRel.preimage, Diamond, and_comm]

/-- The Strong Kleene modal operators are dual under Kleene's negation. -/
theorem compl_boxStrong : (boxStrong R φ)ᶜ = diamondStrong R φᶜ :=
  funext fun _ ↦ compl_forallStrong

/-- The Strong Kleene necessity distributes over conjunction. -/
theorem boxStrong_inf : boxStrong R (φ ⊓ ψ) = boxStrong R φ ⊓ boxStrong R ψ :=
  funext fun w ↦ eq_of_eq_true_iff_of_eq_false_iff
    (by simp only [Pi.inf_apply, boxStrong_eq_true_iff, inf_eq_true_iff, Box]
        exact ⟨fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩,
          fun h v hv ↦ ⟨h.1 v hv, h.2 v hv⟩⟩)
    (by simp only [Pi.inf_apply, boxStrong_eq_false_iff, inf_eq_false_iff, Diamond]
        exact ⟨fun ⟨v, hv, h⟩ ↦ h.imp (⟨v, hv, ·⟩) (⟨v, hv, ·⟩),
          fun h ↦ h.elim (fun ⟨v, hv, h⟩ ↦ ⟨v, hv, .inl h⟩) fun ⟨v, hv, h⟩ ↦ ⟨v, hv, .inr h⟩⟩)

open Classical in
/-- On a classical proposition the Strong Kleene necessity is the classical one. -/
theorem boxStrong_ofProp (p : W → Prop) :
    boxStrong R (fun u ↦ ofProp (p u)) = fun w ↦ ofProp (□[R] p w) :=
  funext fun _ ↦ eq_of_eq_true_iff_of_eq_false_iff (by simp [Box]) (by simp [Box, Diamond])

open Classical in
/-- Bochvar's assertion operator, which turns undefined into false, commutes with the Strong Kleene
necessity. -/
theorem boxStrong_ofProp_eq_true :
    boxStrong R (fun u ↦ ofProp (φ u = .true)) = fun w ↦ ofProp (boxStrong R φ w = .true) :=
  funext fun _ ↦ eq_of_eq_true_iff_of_eq_false_iff (by simp [Box]) (by simp [Box, Diamond])

variable {R φ ψ}

/-! ### Conditional events

A complement that asserts `a` and presupposes `π` is the conditional event of `a` on `π`. -/

section CondEvent

variable {π a : W → Prop}

open Classical in
theorem boxStrong_condEvent_eq_true_iff :
    boxStrong R (condEvent π a) w = .true ↔ □[R] (fun u ↦ π u ∧ a u) w := by
  simp [Box]

open Classical in
/-- Under the Strong Kleene necessity a conditional event is false as soon as its condition holds
and its assertion fails at some accessible world. -/
theorem boxStrong_condEvent_eq_false_iff :
    boxStrong R (condEvent π a) w = .false ↔ ◇[R] (fun u ↦ π u ∧ ¬ a u) w := by
  simp [Diamond]

open Classical in
theorem boxStrong_condEvent_eq_undefined_iff :
    boxStrong R (condEvent π a) w = .undefined ↔
      ◇[R] (fun u ↦ ¬ π u) w ∧ □[R] (fun u ↦ π u → a u) w := by
  rw [boxStrong_eq_undefined_iff, and_comm]
  refine and_congr (by simp [Diamond]) (forall₂_congr fun u _ ↦ ?_)
  simp only [ne_eq, condEvent_eq_false_iff, not_and, not_not]

end CondEvent

/-! ### Weak Kleene -/

@[simp] theorem boxWeak_eq_true_iff : boxWeak R φ w = .true ↔ □[R] (φ · = .true) w := by
  simp [boxWeak, Box]

@[simp] theorem boxWeak_eq_undefined_iff :
    boxWeak R φ w = .undefined ↔ ◇[R] (φ · = .undefined) w := by
  simp [boxWeak, Diamond]

@[simp] theorem boxWeak_eq_false_iff :
    boxWeak R φ w = .false ↔ □[R] (φ · ≠ .undefined) w ∧ ◇[R] (φ · = .false) w := by
  simp [boxWeak, Box, Diamond]

/-- The Weak Kleene necessity presupposes that the proposition is defined throughout the
accessible worlds. -/
theorem boxWeak_ne_undefined_iff : boxWeak R φ w ≠ .undefined ↔ □[R] (φ · ≠ .undefined) w := by
  simp [Box, Diamond]

/-- The two necessities differ exactly where the proposition is false at an accessible world and
undefined at another; there the Strong Kleene necessity is false and the Weak Kleene one
undefined. -/
theorem boxWeak_ne_boxStrong_iff :
    boxWeak R φ w ≠ boxStrong R φ w ↔ ◇[R] (φ · = .false) w ∧ ◇[R] (φ · = .undefined) w := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, hu⟩ h ↦ ?_⟩
  · by_contra hc
    refine h (eq_of_eq_true_iff_of_eq_false_iff (by simp) ?_)
    rw [boxWeak_eq_false_iff, boxStrong_eq_false_iff]
    exact ⟨And.right, fun hf ↦ ⟨fun v hv hu ↦ hc ⟨hf, v, hv, hu⟩, hf⟩⟩
  · rw [boxStrong_eq_false_iff.2 hf, boxWeak_eq_undefined_iff.2 hu] at h
    cases h

/-- The Weak Kleene necessity has at most the information of the Strong Kleene one. -/
theorem boxWeak_kLE_boxStrong : boxWeak R φ w ≤ₖ boxStrong R φ w := by
  rw [kLE_iff]
  by_cases h : boxWeak R φ w = boxStrong R φ w
  · exact .inr h
  · exact .inl (boxWeak_eq_undefined_iff.2 (boxWeak_ne_boxStrong_iff.1 h).2)

/-- Where the proposition is defined throughout the accessible worlds, the two necessities
agree. -/
theorem boxWeak_eq_boxStrong (h : □[R] (φ · ≠ .undefined) w) : boxWeak R φ w = boxStrong R φ w :=
  of_not_not fun hne ↦
    let ⟨v, hv, hu⟩ := (boxWeak_ne_boxStrong_iff.1 hne).2
    h v hv hu

section CondEvent

variable {π a : W → Prop}

open Classical in
/-- Under the Weak Kleene necessity a conditional event is undefined as soon as its condition
fails at some accessible world. -/
theorem boxWeak_condEvent_eq_undefined_iff :
    boxWeak R (condEvent π a) w = .undefined ↔ ◇[R] (fun u ↦ ¬ π u) w := by
  simp [Diamond]

open Classical in
theorem boxWeak_condEvent_eq_false_iff :
    boxWeak R (condEvent π a) w = .false ↔
      □[R] π w ∧ ◇[R] (fun u ↦ π u ∧ ¬ a u) w := by
  simp [Box, Diamond]

end CondEvent

/-! ### Haug -/

@[simp] theorem boxHaug_eq_false_iff : boxHaug R φ w = .false ↔ ◇[R] (φ · = .false) w := by
  simp [boxHaug, Diamond]

@[simp] theorem boxHaug_eq_undefined_iff :
    boxHaug R φ w = .undefined ↔ □[R] (φ · = .undefined) w := by
  simp [boxHaug, Box]

@[simp] theorem boxHaug_eq_true_iff :
    boxHaug R φ w = .true ↔ ◇[R] (φ · ≠ .undefined) w ∧ □[R] (φ · ≠ .false) w := by
  simp [boxHaug, Box, Diamond]

@[simp] theorem diamondHaug_eq_true_iff :
    diamondHaug R φ w = .true ↔ ◇[R] (φ · = .true) w := by
  simp [diamondHaug, Diamond]

@[simp] theorem diamondHaug_eq_undefined_iff :
    diamondHaug R φ w = .undefined ↔ □[R] (φ · = .undefined) w := by
  simp [diamondHaug, Box]

@[simp] theorem diamondHaug_eq_false_iff :
    diamondHaug R φ w = .false ↔ ◇[R] (φ · ≠ .undefined) w ∧ □[R] (φ · ≠ .true) w := by
  simp [diamondHaug, Box, Diamond]

variable (R φ)

/-- Haug's necessity is false exactly where the proposition is false at an accessible world, as
the Strong Kleene necessity is. -/
theorem negExt_boxHaug : negExt (boxHaug R φ) = R.preimage (negExt φ) := by
  ext w
  simp [SetRel.preimage, Diamond, and_comm]

/-- Haug's modal operators are dual under Kleene's negation. -/
theorem compl_boxHaug : (boxHaug R φ)ᶜ = diamondHaug R φᶜ :=
  funext fun _ ↦ eq_of_eq_true_iff_of_eq_false_iff (by simp [Diamond])
    (by simp [Box, Diamond])

end Trivalent
