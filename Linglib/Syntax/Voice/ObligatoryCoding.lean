/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Clause.Alignment
public import Linglib.Syntax.Voice.Construction

/-!
# Obligatory coding

A coding of the transitivity-related roles is a function `k : TermRole → κ` giving the coding
characteristics, flagging, indexation and constituent order, of the terms with each role. Read
through the comparative roles it is a marking, and its alignment is that marking's: under
A-alignment S is coded like A and unlike P, which is accusative alignment, and under P-alignment
S is coded like P and unlike A, which is ergative alignment.

Creissels's Obligatory Coding Principle says that every construction of a language has a term
with one particular coding, that of A in a language with A-alignment and that of P in a language
with P-alignment. A construction without such a term is impersonal in the first kind of language
and anti-impersonal in the second.

We define when a construction has a term with a given coding. Under A-alignment the constructions
with no term coded like A are those with neither an A nor an S, and under P-alignment the
constructions with no term coded like P are those with neither a P nor an S. The derived
construction of an I-passivization keeps a term coded like P, so it lacks the obligatory coding
only where S is not coded like P. The derived construction of an antipassivization has a term
coded like A wherever S is coded like A.

## Main definitions

* `Voice.Construction.Codes`: the construction has a nominal term with a given coding.

## Main results

* `Voice.Construction.impersonal_iff_not_codes`: under A-alignment a construction is impersonal
  exactly when no term is coded like A.
* `Voice.Construction.not_codes_iff_of_isErgative`: under P-alignment no term is coded like P
  exactly when the construction has neither a P nor an S.
* `Voice.Construction.IsImpersonalPassivization.codes`: an I-passivization keeps a term coded
  like P.
* `Voice.Construction.IsAntipassivization.codes`: where S is coded like A, an antipassivization
  keeps a term coded like A.

## References

* [creissels-2024]
-/

@[expose] public section

namespace Voice

theorem Status.role_eq_some_iff {s : Status} {r : TermRole} :
    s.role = some r ↔ s = .term r ∨ s = .dative ∧ r = .X := by
  cases s <;> simp [role, eq_comm]

namespace Construction

variable {κ ι : Type*} {k : TermRole → κ} {c d : Construction ι}

variable (k c) in
/-- The construction has a nominal term with coding `x`. -/
def Codes (x : κ) : Prop := ∃ i, ∃ r ∈ (c i).role, k r = x

instance [Fintype ι] [DecidableEq κ] (x : κ) : Decidable (c.Codes k x) :=
  inferInstanceAs (Decidable (∃ i, ∃ r ∈ (c i).role, k r = x))

theorem codes_of_eq_term {i : ι} {r : TermRole} (h : c i = .term r) : c.Codes k (k r) :=
  ⟨i, r, by simp [h, Status.role], rfl⟩

/-- Under A-alignment, where obliques are not coded like A, a construction is impersonal exactly
when it has no term coded like A. -/
theorem impersonal_iff_not_codes (hk : Alignment.IsAccusative (k ∘ .ofArgumentRole))
    (hX : k .X ≠ k .A) : c.Impersonal ↔ ¬ c.Codes k (k .A) := by
  obtain ⟨hSA, hSP⟩ : k .S = k .A ∧ k .S ≠ k .P := hk
  refine ⟨fun h ⟨i, r, hr, hkr⟩ ↦ ?_, fun h i ↦
    ⟨fun hi ↦ h (codes_of_eq_term hi), fun hi ↦ h (hSA ▸ codes_of_eq_term hi)⟩⟩
  rcases Status.role_eq_some_iff.mp hr with hi | ⟨-, rfl⟩
  · cases r
    exacts [(h i).2 hi, (h i).1 hi, hSP (hSA.trans hkr.symm), hX hkr]
  · exact hX hkr

/-- Under P-alignment, where obliques are not coded like P, a construction has no term coded
like P exactly when it has neither a P nor an S, the anti-impersonal constructions. -/
theorem not_codes_iff_of_isErgative (hk : Alignment.IsErgative (k ∘ .ofArgumentRole))
    (hX : k .X ≠ k .P) : ¬ c.Codes k (k .P) ↔ ∀ i, c i ≠ .term .P ∧ c i ≠ .term .S := by
  obtain ⟨hSP, hSA⟩ : k .S = k .P ∧ k .S ≠ k .A := hk
  refine ⟨fun h i ↦ ⟨fun hi ↦ h (codes_of_eq_term hi), fun hi ↦ h (hSP ▸ codes_of_eq_term hi)⟩,
    fun h ⟨i, r, hr, hkr⟩ ↦ ?_⟩
  rcases Status.role_eq_some_iff.mp hr with hi | ⟨-, rfl⟩
  · cases r
    exacts [(h i).2 hi, hSA (hSP.trans hkr.symm), (h i).1 hi, hX hkr]
  · exact hX hkr

/-- In an I-passivization the initial P is a P of the derived construction. -/
theorem IsImpersonalPassivization.eq_term_P (h : c.IsImpersonalPassivization d) {i : ι}
    (hi : c i = .term .P) : d i = .term .P := by
  have hn := h.nuclear_P i hi
  have hd := h.impersonal i
  cases hdi : d i with
  | term r => cases r <;> simp_all [Status.Nuclear]
  | _ => simp [hdi, Status.Nuclear] at hn

/-- The derived construction of an I-passivization has a term coded like P, so it has the
obligatory coding wherever S is coded like P. -/
theorem IsImpersonalPassivization.codes (h : c.IsImpersonalPassivization d) :
    d.Codes k (k .P) :=
  let ⟨_, _, hp⟩ := h.transitive
  codes_of_eq_term (h.eq_term_P hp)

/-- Under A-alignment the derived construction of an I-passivization has no term coded like
A. -/
theorem IsImpersonalPassivization.not_codes (h : c.IsImpersonalPassivization d)
    (hk : Alignment.IsAccusative (k ∘ .ofArgumentRole)) (hX : k .X ≠ k .A) :
    ¬ d.Codes k (k .A) :=
  (impersonal_iff_not_codes hk hX).mp h.impersonal

/-- Where S is coded like A, the derived construction of an antipassivization has a term coded
like A. -/
theorem IsAntipassivization.codes (h : c.IsAntipassivization d) (hk : k .S = k .A) :
    d.Codes k (k .A) :=
  let ⟨⟨a, ha⟩, _⟩ := h.transitive
  (h.A_to_S_or_A a ha).elim (fun hd ↦ hk ▸ codes_of_eq_term hd) codes_of_eq_term

end Construction

end Voice
