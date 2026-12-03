module

public import Linglib.Data.Examples.Kiparsky1998
public import Linglib.Data.Examples.Readers
public import Linglib.Languages.Finnish.Case
public import Linglib.Semantics.Mereology.Unbounded

/-!
# Kiparsky (1998): Partitive Case and Aspect

The partitive object of Finnish licenses unboundedness of the verb phrase. A predicate is
*unbounded* if it is divisive and cumulative and not diverse. A verb phrase is unbounded if its
verb or its object is, and the object of an unbounded verb phrase is partitive.

The case rule derives the acceptability of the paradigm of *shoot*, *get*, *seek* and *own* from
the verbs' readings exactly when the singular and the numeral object are bounded on both their
readings and the plural object is unbounded on one and bounded on the other. The denotations of
the objects among any number of individuals have this pattern under Kiparsky's boundedness exactly
on the inclusive reading of the bare plural, where there are at least two individuals. Under the
failure of quantization they have it on the exclusive reading as well. The rule gives a partitive
plural object a definite and an indefinite reading under an unbounded verb and only the indefinite
one under a bounded verb. Classing the verbs by resultativity does not fit the paradigm, whichever
objects are unbounded.

## Implementation notes

* The verbs' boundedness is the paper's lexical classification, a function of the typed verb of
  a row.
* A definite object denotes its referent alone, whatever the referent, so it is bounded by
  diversity.
* Example numbers are the paper's.

## TODO

* The partitive subjects of presentational verbs, and the coercion of bounded predicates.
* The four verbs are levels of a typed feature of the data; there is no Finnish verb fragment
  for them to be entries of.

## References

* [kiparsky-1998]
-/

@[expose] public section

namespace Kiparsky1998

open Mereology

/-! ### The case of the object -/

open Finset Examples

/-- A reading of a verb, bounded or unbounded ([+B] and [−B]). -/
inductive Reading
  | bounded | unbounded
  deriving DecidableEq, Repr, Fintype

/-- A reading of an object noun phrase, which Finnish does not mark for definiteness. -/
inductive Definiteness
  | definite | indefinite
  deriving DecidableEq, Repr, Fintype

/-- The verbs of (1)-(4) by their readings: *ampua* 'shoot (dead), shoot at' has both, *saada*
'get' and *omistaa* 'own' only a bounded one and *etsiä* 'seek' only an unbounded one. -/
def readings : Verb → Finset Reading
  | .ampua => univ
  | .saada | .omistaa => {.bounded}
  | .etsia => {.unbounded}

/-- The case of the object as a Finnish case. -/
def _root_.Kiparsky1998.Examples.ObjectCase.toCase : ObjectCase → Finnish.Case
  | .part => .part
  | .acc => .acc

/-- (38) and (41): the object case `c` is licensed under the verb reading `r` if it is the
partitive exactly when the verb phrase is unbounded, that is, when the verb or the object is. -/
def Licenses (objectUnbounded : Prop) (r : Reading) (c : Finnish.Case) : Prop :=
  c = .part ↔ r = .unbounded ∨ objectUnbounded

instance (objectUnbounded : Prop) [Decidable objectUnbounded] (r : Reading) (c : Finnish.Case) :
    Decidable (Licenses objectUnbounded r c) :=
  inferInstanceAs (Decidable (_ ↔ _))

/-- The rows of (1)-(4), all 24 read, are acceptable exactly when a reading of the verb and a
reading of the object license the case, where `unbounded` says which readings of which objects
are unbounded. -/
def Fits (readings : Verb → Finset Reading) (unbounded : Object → Definiteness → Prop)
    [∀ o δ, Decidable (unbounded o δ)] : Prop :=
  Datum.Checks (fun e ↦ do pure (← verb e, ← object e, ← objectCase e))
    (fun (v, o, c) ↦ .ofProp (∃ r ∈ readings v, ∃ δ, Licenses (unbounded o δ) r c.toCase))
    Examples.all 24

instance (readings : Verb → Finset Reading) (unbounded : Object → Definiteness → Prop)
    [∀ o δ, Decidable (unbounded o δ)] : Decidable (Fits readings unbounded) :=
  inferInstanceAs (Decidable (Datum.Checks _ _ _ _))

private theorem fits_congr {readings : Verb → Finset Reading} {U V : Object → Definiteness → Prop}
    [iU : ∀ o δ, Decidable (U o δ)] [iV : ∀ o δ, Decidable (V o δ)] (h : ∀ o δ, U o δ ↔ V o δ) :
    Fits readings U ↔ Fits readings V := by
  obtain rfl : U = V := funext₂ fun o δ ↦ propext (h o δ)
  obtain rfl : iU = iV := Subsingleton.elim _ _
  rfl

/-- The case rule derives the acceptability of the paradigm of *shoot*, *get*, *seek* and *own*
from the verbs' readings exactly when the singular and the numeral object are bounded on both
readings and the plural object is unbounded on one reading and bounded on the other. -/
theorem fits_iff (unbounded : Object → Definiteness → Prop) [∀ o δ, Decidable (unbounded o δ)] :
    Fits readings unbounded ↔ (∀ δ, ¬ unbounded .singular δ) ∧ (∀ δ, ¬ unbounded .numeral δ) ∧
      (∃ δ, unbounded .plural δ) ∧ ∃ δ, ¬ unbounded .plural δ := by
  have key : ∀ b : Object → Definiteness → Bool, Fits readings (fun o δ ↦ b o δ = true) ↔
      (∀ δ, ¬ b .singular δ = true) ∧ (∀ δ, ¬ b .numeral δ = true) ∧
        (∃ δ, b .plural δ = true) ∧ ∃ δ, ¬ b .plural δ = true := by
    decide +kernel
  simpa using (fits_congr (by simp)).trans (key fun o δ ↦ decide (unbounded o δ))

/-- Resultativity is not the criterion: classing *omistaa* 'own', which is irresultative, with
*etsiä* 'seek' rather than with *saada* 'get' fails the paradigm, whichever objects are
unbounded. -/
theorem not_fits_resultativity (unbounded : Object → Definiteness → Prop)
    [∀ o δ, Decidable (unbounded o δ)] :
    ¬ Fits (fun v ↦ if v = .omistaa then {.unbounded} else readings v) unbounded := by
  have key : ∀ b : Object → Definiteness → Bool,
      ¬ Fits (fun v ↦ if v = .omistaa then {.unbounded} else readings v)
        (fun o δ ↦ b o δ = true) := by
    decide +kernel
  exact fun h ↦ key (fun o δ ↦ decide (unbounded o δ)) ((fits_congr (by simp)).1 h)

/-! ### The denotations of the objects -/

section Denote

variable {ι : Type*} [Fintype ι] (k : ℕ) (ref : Object → Finset ι)

/-- The denotation of an object on a reading. A definite object denotes its referent alone. An
indefinite one denotes the single individuals, 'a bear', the pairs, 'two bears', or the
pluralities of at least `k`, 'bears', where `k` is one on the inclusive reading of the bare plural
and two on the exclusive one. -/
def denote : Object → Definiteness → Set (Finset ι)
  | o, .definite => {ref o}
  | .singular, .indefinite => Finset.card ⁻¹' {1}
  | .numeral, .indefinite => Finset.card ⁻¹' {2}
  | .plural, .indefinite => Finset.card ⁻¹' Set.Ici k

variable {k ref}

theorem isUnbounded_denote_iff {o : Object} {δ : Definiteness} :
    IsUnbounded (denote k ref o δ) ↔
      o = .plural ∧ δ = .indefinite ∧ k = 1 ∧ 2 ≤ Fintype.card ι := by
  cases o <;> cases δ <;>
    simp [denote, isUnbounded_card_preimage_iff, not_isUnbounded_singleton] <;> omega

-- The objects are unbounded exactly where they are not quantized, save that the exclusive bare
-- plural is not quantized either.
theorem not_qua_denote_iff {o : Object} {δ : Definiteness} :
    ¬ QUA (denote k ref o δ) ↔ o = .plural ∧ δ = .indefinite ∧ k < Fintype.card ι := by
  cases o <;> cases δ <;> simp [denote, qua_card_preimage_Ici_iff] <;>
    simp [qua_card_preimage_iff]

/-- A partitive plural object is read as definite or indefinite under an unbounded verb and as
indefinite only under a bounded one, so that with *ampua* 'shoot' it has three readings. -/
theorem licenses_plural_part_iff (h : 2 ≤ Fintype.card ι) (r : Reading) (δ : Definiteness) :
    Licenses (IsUnbounded (denote 1 ref .plural δ)) r .part ↔
      r = .unbounded ∨ δ = .indefinite := by
  simp [Licenses, isUnbounded_denote_iff, h]

/-- The case rule derives the paradigm from Kiparsky's boundedness of the objects' denotations
exactly on the inclusive reading of the bare plural and among at least two individuals. -/
theorem fits_isUnbounded_iff [∀ o δ, Decidable (IsUnbounded (denote k ref o δ))] :
    Fits readings (fun o δ ↦ IsUnbounded (denote k ref o δ)) ↔
      k = 1 ∧ 2 ≤ Fintype.card ι := by
  simp only [fits_iff, isUnbounded_denote_iff]
  exact ⟨fun ⟨_, _, ⟨_, _, _, h⟩, _⟩ ↦ h,
    fun h ↦ ⟨by simp, by simp, ⟨.indefinite, trivial, rfl, h⟩, .definite, by simp⟩⟩

/-- With the failure of quantization for unboundedness the case rule derives the paradigm on
either reading of the bare plural, wherever more than `k` individuals exist. -/
theorem fits_not_qua_iff [∀ o δ, Decidable (QUA (denote k ref o δ))] :
    Fits readings (fun o δ ↦ ¬ QUA (denote k ref o δ)) ↔ k < Fintype.card ι := by
  simp only [fits_iff, not_qua_denote_iff]
  exact ⟨fun ⟨_, _, ⟨_, _, _, h⟩, _⟩ ↦ h,
    fun h ↦ ⟨by simp, by simp, ⟨.indefinite, trivial, rfl, h⟩, .definite, by simp⟩⟩

end Denote

end Kiparsky1998
