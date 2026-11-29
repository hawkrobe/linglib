/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Exhaustification.Basic
public import Linglib.Semantics.Quantifier.Basic

/-!
# Determiners exhaustified against their scale-mates

A determiner on a scale is strengthened by denying its stronger scale-mates. At a restrictor, the
exhaustified determiner holds of the scopes at which the determiner holds and at which every
scale-mate that holds is one the determiner entails.

## Main definitions

* `Quantifier.Det.exhaustified`: a determiner with its scale-mates denied where it does not entail
  them.

## Main results

* `Quantifier.Det.exhaustified_iff`: the exhaustified determiner holds where the determiner holds
  and entails every scale-mate that holds.
* `Quantifier.Det.exhaustified_eq_of_forall_le`: a determiner that entails each scale-mate
  wherever one holds is unchanged.

## References

* [gajewski-2011]
* [chierchia-2006]
-/

@[expose] public section

namespace Quantifier.Det

variable {α : Type*} {Q Q' : Det α} {C : Set (Det α)} {A P : Set α}

/-- The determiner `Q` exhaustified against its scale-mates `C`. At each restrictor, it holds of
the scopes at which `Q` holds and every scale-mate that holds there is entailed by `Q`. Entailment
is evaluated with the restrictor fixed and quantifies over scopes ([gajewski-2011]'s `O` with
`ALT-1`). -/
def exhaustified (Q : Det α) (C : Set (Det α)) : Det α :=
  fun A P ↦ P ∈ Exhaustification.exh ((fun Q' : Det α ↦ {P | Q' A P}) '' C) {P | Q A P}

theorem exhaustified_iff : exhaustified Q C A P ↔ Q A P ∧ ∀ Q' ∈ C, Q' A P → Q A ≤ Q' A :=
  ⟨fun ⟨h, h'⟩ ↦ ⟨h, fun Q' hQ' hP ↦ h' _ ⟨Q', hQ', rfl⟩ hP⟩,
    fun ⟨h, h'⟩ ↦ ⟨h, by rintro _ ⟨Q', hQ', rfl⟩ hP; exact h' Q' hQ' hP⟩⟩

theorem not_exhaustified_of_not_le (hQ' : Q' ∈ C) (hP : Q' A P) (h : ¬ Q A ≤ Q' A) :
    ¬ exhaustified Q C A P :=
  fun he ↦ h ((exhaustified_iff.1 he).2 Q' hQ' hP)

theorem exhaustified_eq_of_forall_le (h : ∀ Q' ∈ C, ∀ P, Q' A P → Q A ≤ Q' A) :
    exhaustified Q C A = Q A :=
  funext fun P ↦ congrArg (P ∈ ·) (Exhaustification.exh_eq_self_iff.2
    (by rintro _ ⟨Q', hQ', rfl⟩ ⟨P, _, hP⟩; exact h Q' hQ' P hP))

theorem exhaustified_no : exhaustified (no : Det α) {everyᶜ} = no := by
  funext A
  refine exhaustified_eq_of_forall_le fun Q' hQ' P hP ↦ ?_
  rw [Set.mem_singleton_iff] at hQ'
  subst hQ'
  obtain ⟨x, hx, -⟩ := Set.not_subset.1 hP
  exact fun _ hno hev ↦ hno hx (hev hx)

end Quantifier.Det
