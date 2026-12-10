/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Option.NAry

/-!
# Landau (2004): The Scale of Finiteness and the Calculus of Control

Landau's calculus of control. Each clausal head, I and C, may carry slots for `[T]` and `[Agr]`,
and a head that has both is assigned a feature `[R]`: `[+R]` when both are positive and `[−R]`
otherwise. A head lacking a slot, as the I of raising and ECM complements and of small clauses
does, is assigned nothing. `[R]` on a head is uninterpretable and must be erased by a matching
`[R]`. The subject carries an interpretable one, `[+R]` on a lexical noun phrase or *pro* and
`[−R]` on PRO.

A clause licenses a subject when the `[R]` of its heads can be erased with that subject in place.
The `[R]` of I is erased by a matching subject, or by a matching `[R]` on C, the two checking
each other. The `[R]` of C is erased by I or from the matrix clause, except where I has none: the
subject then agrees with C, as after English *for*, and must match it.

Every clause licenses some subject, and it licenses both PRO and a referential subject exactly
when I and C carry the same `[R]` or neither carries one. The free subjunctives of the Balkan
languages and the subjunctives of Hebrew are `[+R]` on both heads, and a null subject there is PRO
or *pro* as the language has *pro* to put there, which Hebrew has not in the third person. A clause
whose I is `[−R]` and whose C does not match licenses PRO alone, which is obligatory control.

The tense a complement's verb selects fixes `[T]` on both heads: anaphoric tense is `[−T]` on I
and C, dependent tense `[+T]` on both, and independent tense `[+T]` on I with nothing on C.
Agreement on I is overt, abstract or absent, and C agrees only positively and only under `[+T]`.
Within these limits a complement shows obligatory control exactly when I has agreement and either
the tense is anaphoric or the agreement is abstract, and it licenses both subjects exactly when
neither head has agreement or both agree overtly.

## Implementation notes

Licensing is the convergence of `[R]`-checking on the two heads of the complement. The control
relation itself, agreement between the matrix head and PRO or the embedded C, is not modelled, nor
is partial control. A complement with no `[R]` on either head licenses both subjects here; the
paper excludes PRO from raising and ECM complements by an interaction of agreement relations
outside the calculus. The `[R]` of C beside an `[R]` on I that does not match it counts as erased
from the matrix clause whatever its value, as `[+R]` on C over `[−R]` on I is in partial control.
A small clause, whose I has `[Agr]` and no `[T]`, is not the clause of any of the three tenses.

The calculus is superseded in its author's later work, which replaces the `[±T]` split by attitude
and nonattitude contexts.

## References

* [landau-2004]
* [landau-2015]
* [landau-2024a]
-/

@[expose] public section

namespace Landau2004

/-- A clausal head as the calculus sees it: its `[T]` and `[Agr]` values, `none` where the head
has no slot for the feature. -/
structure Finiteness.Head where
  /-- Semantic tense, `[±T]`, `none` without a `[T]` slot. -/
  tense : Option Bool
  /-- Agreement, `[±Agr]`, `none` without an `[Agr]` slot. -/
  agr : Option Bool
  deriving DecidableEq, Repr

/-- (39): the R-assignment rule. A head with both slots is assigned `[+R]` when both features are
positive and `[−R]` otherwise, and a head lacking a slot is assigned nothing. -/
def Finiteness.Head.r (h : Finiteness.Head) : Option Bool :=
  Option.map₂ (· && ·) h.tense h.agr

theorem Finiteness.Head.r_eq_some_true_iff {h : Finiteness.Head} :
    h.r = some true ↔ h.tense = some true ∧ h.agr = some true := by
  simp [r, Option.map₂_eq_some_iff]

theorem Finiteness.Head.r_eq_none_iff {h : Finiteness.Head} :
    h.r = none ↔ h.tense = none ∨ h.agr = none :=
  Option.map₂_eq_none_iff

/-- The finiteness of a clause as the calculus sees it: the features of its inflectional and
complementizer heads. -/
structure Finiteness where
  /-- The inflectional head. -/
  i : Finiteness.Head
  /-- The complementizer head. -/
  c : Finiteness.Head
  deriving DecidableEq, Repr

namespace Finiteness

variable {cl : Finiteness} {s : Bool}

/-- A clause licenses a subject of referential value `s`, `[+R]` for a lexical noun phrase or
*pro* and `[−R]` for PRO, when the `[R]` of each head can be erased. That of I is erased by a
matching subject or by a matching `[R]` on C. That of C needs a matching subject where I has none,
the subject then agreeing with C. -/
def Licenses (cl : Finiteness) (s : Bool) : Prop :=
  (∀ r, cl.i.r = some r → r = s ∨ cl.c.r = some r) ∧
    (cl.i.r = none → ∀ r, cl.c.r = some r → r = s)

instance (cl : Finiteness) (s : Bool) : Decidable (cl.Licenses s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A clause licenses a subject exactly when I and C carry the same `[R]`, or none, or the subject
matches the first head that carries one. -/
theorem licenses_iff : cl.Licenses s ↔ cl.i.r = cl.c.r ∨ cl.i.r.or cl.c.r = some s := by
  simp only [Licenses]
  rcases cl.i.r with _ | _ | _ <;> rcases cl.c.r with _ | _ | _ <;> cases s <;> decide

/-- A clause licenses both PRO and a referential subject exactly when its I and its C carry the
same `[R]` or neither carries one. -/
theorem licenses_false_and_licenses_true_iff :
    cl.Licenses false ∧ cl.Licenses true ↔ cl.i.r = cl.c.r := by
  simp only [licenses_iff]
  rcases cl.i.r with _ | _ | _ <;> rcases cl.c.r with _ | _ | _ <;> decide

theorem licenses_false_and_not_licenses_true_iff :
    cl.Licenses false ∧ ¬ cl.Licenses true ↔ cl.i.r.or cl.c.r = some false ∧ cl.i.r ≠ cl.c.r := by
  simp only [licenses_iff]
  rcases cl.i.r with _ | _ | _ <;> rcases cl.c.r with _ | _ | _ <;> decide

/-- Every clause licenses some subject. -/
theorem exists_licenses (cl : Finiteness) : ∃ s, cl.Licenses s := by
  simp only [licenses_iff]
  rcases cl.i.r with _ | _ | _ <;> rcases cl.c.r with _ | _ | _ <;> decide

theorem licenses_of_r_eq_none (hi : cl.i.r = none) (hc : cl.c.r = none) : cl.Licenses s :=
  licenses_iff.2 (.inl (hi.trans hc.symm))

end Finiteness

/-! ### The tense of a complement -/

/-- (35): the tense of a complement clause. Anaphoric tense is identical to the matrix tense,
`[−T]` on I and C; dependent tense is selected by the matrix verb, `[+T]` on I and C; independent
tense is free, `[+T]` on I and nothing on C. The criterion is semantic: a clause may be untensed
despite its tense morphology, as the controlled subjunctives of the Balkan languages are, which
have anaphoric tense, where the free subjunctives have dependent tense. -/
inductive EmbeddedTense where
  /-- `[−T]` on I and C. -/
  | anaphoric
  /-- `[+T]` on I and C. -/
  | dependent
  /-- `[+T]` on I, no `[T]` on C. -/
  | independent
  deriving DecidableEq, Repr

/-- (35), (37): the clause of a tense, at the agreement values `agr` of I and `cAgr` of C, `none`
for a head with no agreement. -/
def EmbeddedTense.toFiniteness (t : EmbeddedTense) (agr cAgr : Option Bool) : Finiteness :=
  match t with
  | .anaphoric => ⟨⟨some false, agr⟩, ⟨some false, cAgr⟩⟩
  | .dependent => ⟨⟨some true, agr⟩, ⟨some true, cAgr⟩⟩
  | .independent => ⟨⟨some true, agr⟩, ⟨none, cAgr⟩⟩

/-- A complement of a tense shows obligatory control when its clause licenses PRO and no
referential subject. -/
def EmbeddedTense.HasOC (t : EmbeddedTense) (agr cAgr : Option Bool) : Prop :=
  (t.toFiniteness agr cAgr).Licenses false ∧ ¬ (t.toFiniteness agr cAgr).Licenses true

instance (t : EmbeddedTense) (agr cAgr : Option Bool) : Decidable (t.HasOC agr cAgr) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {t : EmbeddedTense} {agr cAgr : Option Bool}

/-- Where C agrees only positively and only under `[+T]`, a complement shows obligatory control
exactly when I has agreement and either the tense is anaphoric or the agreement is abstract:
tense and overt agreement together are what cancel control. -/
theorem EmbeddedTense.hasOC_iff (h : cAgr = none ∨ cAgr = some true ∧ t = .dependent) :
    t.HasOC agr cAgr ↔ ∃ a, agr = some a ∧ (t = .anaphoric ∨ a = false) := by
  cases t <;> rcases agr with _ | _ | _ <;> rcases cAgr with _ | _ | _ <;> revert h <;> decide

/-- Where C agrees only positively and only under `[+T]`, a complement licenses both PRO and a
referential subject exactly when neither head has agreement or both agree overtly. -/
theorem EmbeddedTense.licenses_false_and_licenses_true_iff
    (h : cAgr = none ∨ cAgr = some true ∧ t = .dependent) :
    (t.toFiniteness agr cAgr).Licenses false ∧ (t.toFiniteness agr cAgr).Licenses true ↔
      agr = none ∧ cAgr = none ∨ agr = some true ∧ cAgr = some true := by
  cases t <;> rcases agr with _ | _ | _ <;> rcases cAgr with _ | _ | _ <;> revert h <;> decide

/-! ### Clause types -/

-- (40): an indicative licenses a referential subject and not PRO.
example : (EmbeddedTense.independent.toFiniteness (some true) none).Licenses true ∧
    ¬ (EmbeddedTense.independent.toFiniteness (some true) none).Licenses false := by decide

-- (57): an obviative subjunctive, with no agreement on C, licenses no PRO.
example : ¬ (EmbeddedTense.dependent.toFiniteness (some true) none).Licenses false := by decide

-- (64): after *for*, which agrees over an I with no agreement, the subject is referential.
example : (EmbeddedTense.dependent.toFiniteness none (some true)).Licenses true ∧
    ¬ (EmbeddedTense.dependent.toFiniteness none (some true)).Licenses false := by decide

-- An untensed inflected infinitive whose C agrees too licenses a lexical subject, so that the
-- restriction on the agreement of C is needed for `hasOC_iff`.
example : ¬ EmbeddedTense.anaphoric.HasOC (some true) (some true) := by decide

end Landau2004
