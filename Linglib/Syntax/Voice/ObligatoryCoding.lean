/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Clause.ParticipantCoding
public import Linglib.Syntax.Voice.Alternation

/-!
# Voice alternations and obligatory coding

The derived construction of an I-passivization keeps a P and has neither an A nor an S, so it has
no term with the coding of the sole argument of a monovalent verb where that is the coding of A.
Where it is the coding of P, a P without an A is an S, and no alternation is an I-passivization.

## Main results

* `TransitiveCoding.not_isImpersonalPassivization`: under P-alignment no alternation is an
  I-passivization.
* `TransitiveCoding.exists_eq_term_agent_of_isAntipassivization`: under A-alignment the derived
  construction of an antipassivization has a term with the agent coding.

## References

* [creissels-2024]
-/

@[expose] public section

open CodingFrame (Status)

namespace TransitiveCoding

variable {κ ι : Type*} [Fintype ι] [DecidableEq κ] {t : TransitiveCoding κ} {c d : ι → Status κ}

/-- Under P-alignment no alternation is an I-passivization: a P kept in the derived construction
has an A beside it. -/
theorem not_isImpersonalPassivization (ht : t.sole = t.patient) :
    ¬ (t.roles c).IsImpersonalPassivization (t.roles d) := fun h ↦
  let ⟨_, _, hp⟩ := h.transitive
  let ⟨j, hj⟩ := exists_term_A_of_term_P ht (h.eq_term_P hp)
  (h.impersonal j).1 hj

/-- Under A-alignment the derived construction of an antipassivization has a term with the agent
coding. -/
theorem exists_eq_term_agent_of_isAntipassivization (ht : t.sole = t.agent)
    (h : (t.roles c).IsAntipassivization (t.roles d)) : ∃ i, d i = .term t.agent :=
  let ⟨⟨a, ha⟩, _⟩ := h.transitive
  (h.A_to_S_or_A a ha).elim (fun hS ↦ ⟨a, ht ▸ (roles_eq_term_S_iff.mp hS).1⟩)
    fun hA ↦ ⟨a, (roles_eq_term_A_iff.mp hA).1⟩

end TransitiveCoding
