module

public import Linglib.Data.Examples.Kiparsky1998
public import Linglib.Data.Examples.Readers
public import Linglib.Languages.Finnish.Case
public import Linglib.Semantics.Mereology.Unbounded

/-!
# Kiparsky (1998): Partitive Case and Aspect

The partitive object of Finnish licenses unboundedness of the verb phrase. A predicate is
*unbounded* if it is divisive and cumulative and not diverse: each member that is not an atom has a
proper part in the predicate, each member that is not its supremum is a proper part of a member,
and some member is a proper part of another. A verb phrase is unbounded if its verb or its object
is, and the object of an unbounded verb phrase is partitive.

For a quantity of individuals, the pluralities whose number lies in a set of numbers, the three
conditions are conditions on that set and on how many individuals there are. A bare plural on its
inclusive reading is unbounded as soon as there are two individuals. The pluralities of at least
`k`, for `k` at least two, are bounded however many there are. *Few*, the pluralities of at most
`k`, is bounded except where there are between two and `k` individuals. In general a quantity is
unbounded exactly when it holds of one individual and of all of them and not of none, and there
are two individuals, whatever numbers lie in between.

The case rule derives the acceptability of the paradigm of *shoot*, *get*, *seek* and *own* from
the verbs' readings and the boundedness of the objects' denotations. It gives a partitive plural
object a definite and an indefinite reading under an unbounded verb and only the indefinite one
under a bounded verb. Classing the verbs by resultativity does not fit the paradigm, and neither
does the exclusive reading of the bare plural. The failure of quantization fits it as unboundedness
does.

## Implementation notes

* A predicate of atoms is divisive and a predicate of one member cumulative, so the cardinal and
  the definite quantities are bounded by diversity alone.
* The verbs' boundedness is the paper's lexical classification, a function of the typed verb of
  a row. The objects' boundedness is computed in a model of four individuals, where the definite
  quantities are singletons.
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

section Model

open Finset Examples

/-- The pluralities of four individuals whose number satisfies `p`. -/
def ofCard (p : ℕ → Prop) [DecidablePred p] : Finset (Finset (Fin 4)) :=
  univ.filter fun s ↦ p s.card

theorem coe_ofCard (p : ℕ → Prop) [DecidablePred p] :
    (ofCard p : Set (Finset (Fin 4))) = Finset.card ⁻¹' {k | p k} := by
  ext; simp [ofCard]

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

/-- The denotation of an object on a reading, among four individuals: 'a bear' and 'the bear',
'two bears' and 'the two bears', and 'bears', any plurality with the atoms included, and 'the
bears'. -/
def denote : Object → Definiteness → Finset (Finset (Fin 4))
  | .singular, .indefinite => ofCard (· = 1)
  | .singular, .definite => {{0}}
  | .numeral, .indefinite => ofCard (· = 2)
  | .numeral, .definite => {{0, 1}}
  | .plural, .indefinite => ofCard (1 ≤ ·)
  | .plural, .definite => {univ}

/-- The case of the object as a Finnish case. -/
def _root_.Kiparsky1998.Examples.ObjectCase.toCase : ObjectCase → Finnish.Case
  | .part => .part
  | .acc => .acc

variable (unbounded : Finset (Finset (Fin 4)) → Prop)

/-- (38) and (41): the object case `c` is licensed under the verb reading `r` and the object
denotation `d` if it is the partitive exactly when the verb phrase is unbounded, that is, when
the verb or the object is. -/
def Licenses (r : Reading) (d : Finset (Finset (Fin 4))) (c : Finnish.Case) : Prop :=
  c = .part ↔ r = .unbounded ∨ unbounded d

instance [DecidablePred unbounded] (r : Reading) (d : Finset (Finset (Fin 4)))
    (c : Finnish.Case) : Decidable (Licenses unbounded r d c) :=
  inferInstanceAs (Decidable (_ ↔ _))

/-- The rows of (1)-(4), all 24 read, are acceptable exactly when a reading of the verb and a
reading of the object license the case. -/
def Fits [DecidablePred unbounded] (readings : Verb → Finset Reading)
    (denote : Object → Definiteness → Finset (Finset (Fin 4))) : Prop :=
  Datum.Checks (fun e ↦ do pure (← verb e, ← object e, ← objectCase e))
    (fun x ↦ Judgment.Band.ofProp
      (∃ r ∈ readings x.1, ∃ δ, Licenses unbounded r (denote x.2.1 δ) x.2.2.toCase))
    Examples.all 24

instance [DecidablePred unbounded] (readings : Verb → Finset Reading)
    (denote : Object → Definiteness → Finset (Finset (Fin 4))) :
    Decidable (Fits unbounded readings denote) :=
  inferInstanceAs (Decidable (Datum.Checks _ _ _ _))

end Model

/-- Kiparsky's unboundedness of a quantity among four individuals. -/
abbrev Unbounded (d : Finset (Finset (Fin 4))) : Prop := IsUnbounded (d : Set (Finset (Fin 4)))

open Examples in
theorem unbounded_denote_plural_indefinite : Unbounded (denote .plural .indefinite) := by
  rw [Unbounded, denote, coe_ofCard]
  exact isUnbounded_card_preimage_Ici_one_iff.2 (by simp)

open Examples in
/-- A partitive plural object is read as definite or indefinite under an unbounded verb and as
indefinite only under a bounded one, so that with *ampua* 'shoot' it has three readings. -/
theorem licenses_plural_part_iff (r : Reading) (δ : Definiteness) :
    Licenses Unbounded r (denote .plural δ) .part ↔ r = .unbounded ∨ δ = .indefinite := by
  revert r δ; decide +kernel

/-- The case rule derives the acceptability of the paradigm of *shoot*, *get*, *seek* and *own*
from the verbs' readings and the boundedness of the objects' denotations. -/
theorem paradigm_checks : Fits Unbounded readings denote := by
  decide +kernel

open Examples in
/-- Resultativity is not the criterion: classing *omistaa* 'own', which is irresultative, with
*etsiä* 'seek' rather than with *saada* 'get' fails the paradigm. -/
theorem not_fits_resultativity :
    ¬ Fits Unbounded (fun v ↦ if v = .omistaa then {.unbounded} else readings v) denote := by
  decide +kernel

open Examples in
-- The paradigm needs the inclusive bare plural: on the exclusive reading *saa-n karhu-j-a* 'I'll
-- get bears' is predicted unacceptable.
theorem not_fits_exclusive :
    ¬ Fits Unbounded readings (fun o δ ↦
      if o = .plural ∧ δ = .indefinite then ofCard (2 ≤ ·) else denote o δ) := by
  decide +kernel

-- The paradigm does not separate unboundedness from the failure of quantization: its six object
-- denotations are unbounded exactly when they are not quantized.
theorem fits_not_qua :
    Fits (fun d ↦ ¬ QUA (d : Set (Finset (Fin 4)))) readings denote := by
  decide +kernel

end Kiparsky1998
