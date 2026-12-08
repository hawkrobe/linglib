module

public import Linglib.Semantics.Possession.Quantifier

/-!
# Vikner and Jensen (2002): A semantic analysis of the English genitive

The genitive *'s* takes a possessor noun phrase and a relational noun: *a girl's teacher* holds
of `P` if some girl has exactly one teacher, who is `P`, so the genitive carries an implicit
definite inside the scope of the possessor. Placing the definite outside that scope gives the same
truth conditions for every relation exactly when the possessor is an individual or holds of no
set.

A sortal head noun is first made relational by a meaning shift, which conjoins it with a
relation: one of its qualia, for the part-whole and agentive interpretations and for *favourite*;
a relation of control; or a relation of the context, for a pragmatic interpretation. Each shift
is the relationalizer at that relation. A possessor that fails the selectional restriction of the
relation has no such interpretation. Because of the definite, weakening the relation can lose the
referent: a shifted genitive keeps its referent under a weaker relation iff the possessor stands
in the weaker relation to no further item of the head noun.

*Favourite* maps a relation to a relation, and under an asymmetric preference at most one thing
is someone's favourite.

## Implementation notes

A relation `R y x` takes the possessor first, so that `sister' y x` reads *x is a sister of y*.
The paper writes the agentive and telic qualia with the arguments in the other order and
considers the uniform order in a footnote; with it every shift is `Possession.π`, and the shifts
have no definitions of their own here. Relations are indexed by a state `S` so that *favourite*
can compare the states of affairs `R y z` and `R y x`.

## TODO

* That a lexical interpretation is available without a supporting context and a pragmatic one
  is not has no counterpart here: the control shift and the pragmatic shift are the
  relationalizer at two relations.
* The lexical entries with their qualia, the choice of shifts open to the genitive and to
  *favourite*, and the table of lexical interpretations by head noun and possessor are not
  formalized.
* The shifts on a noun with a complement, *a girl's report on Clinton*, are not formalized.
* The examples are recorded in `Data/Examples/ViknerJensen2002.json` and not yet read here.

## References

* [vikner-jensen-2002]
* [barker-1995]
* [partee-1997]
-/

@[expose] public section

namespace ViknerJensen2002

open Possession Quantifier Quantifier.Det

variable {E S : Type*}

/-! ### The genitive clitic -/

/-- (16): the genitive *'s* is the possessive quantifier of the possessor `Q` over the relational
noun `R`, with the definite as the quantifier over the possessed. -/
def clitic (Q : Quantifier E) (R : E → E → S → Prop) (s : S) : Quantifier E :=
  PossNP Q the (fun u x ↦ R u x s) Set.univ

-- (16)
theorem clitic_apply (Q : Quantifier E) (R : E → E → S → Prop) (s : S) (P : Set E) :
    clitic Q R s P ↔ Q {u | ∃ x, (∀ y, R u y s ↔ y = x) ∧ x ∈ P} :=
  possNP_the_univ

theorem clitic_π (Q : Quantifier E) (W : E → S → Prop) (R : E → E → S → Prop) (s : S) :
    clitic Q (π W R) s = PossNP Q the (fun u x ↦ R u x s) {x | W x s} :=
  funext fun _ ↦ congrArg Q <| Set.ext fun _ ↦ and_congr
    ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, trivial, hy⟩⟩
    (exists_congr fun _ ↦ and_congr_left' <| forall_congr' fun _ ↦
      iff_congr (and_iff_right trivial) .rfl)

/-- (13): the definite applied outside the genitive phrase, with scope over the possessor. -/
def wideDefinite (Q : Quantifier E) (R : E → E → S → Prop) (s : S) : Quantifier E :=
  the {y | Q {u | R u y s}}

/-- The definite inside the scope of the possessor and the definite outside it agree for every
relation iff the possessor is an individual or holds of no set. -/
theorem clitic_iff_wideDefinite_iff {Q : Quantifier E} (s : S) :
    (∀ (R : E → E → S → Prop) P, clitic Q R s P ↔ wideDefinite Q R s P) ↔
      (∀ P, ¬ Q P) ∨ ∃ a, Q = individual a := by
  rw [← possNP_the_univ_iff_the_iff]
  exact ⟨fun h R P ↦ h (fun u x _ ↦ R u x) P, fun h R P ↦ h (fun u x ↦ R u x s) P⟩

/-! ### Meaning shifts -/

/-- A possessor that fails the selectional restriction of a relation has no interpretation by it,
as an inanimate possessor has no control interpretation in *the car's cake*. -/
theorem not_clitic_individual {R : E → E → S → Prop} {sel : E → S → Prop}
    (hR : ∀ y x s, R y x s → sel y s) {a : E} {s : S} (ha : ¬ sel a s) (P : Set E) :
    ¬ clitic (individual a) R s P := by
  rw [clitic_apply]
  rintro ⟨x, hx, -⟩
  exact ha (hR _ _ _ ((hx x).2 rfl))

/-- A shifted genitive keeps its referent under a weaker relation iff the possessor stands in the
weaker relation to no further item of the head noun. With a relation of the context for `R` and
the relation *related-to* of (36) for `R'`, this is when the two treatments of pragmatic
interpretations agree. -/
theorem clitic_individual_π_iff_of_imp {W : E → S → Prop} {R R' : E → E → S → Prop} {a : E}
    {s : S} {P : Set E} (hR : ∀ x, R a x s → R' a x s)
    (h : clitic (individual a) (π W R) s P) :
    clitic (individual a) (π W R') s P ↔ ∀ x, W x s → R' a x s → R a x s := by
  rw [clitic_π] at h ⊢
  exact possNP_individual_the_iff_of_imp hR h

/-! ### *Favourite* -/

/-- (43): `x` is `y`'s favourite `R` if `x` is an `R` of `y` and `y` prefers this to any other `R`
of theirs being so, where `prefer T T' y` says that `y` prefers `T'` to `T`. -/
def favourite (prefer : (S → Prop) → (S → Prop) → E → S → Prop) (R : E → E → S → Prop) :
    E → E → S → Prop :=
  fun y x s ↦ R y x s ∧ ∀ z, R y z s ∧ z ≠ x → prefer (R y z) (R y x) y s

variable {prefer : (S → Prop) → (S → Prop) → E → S → Prop}

-- (49)
theorem favourite_π (W : E → S → Prop) (T : E → E → S → Prop) (y x : E) (s : S) :
    favourite prefer (π W T) y x s ↔ (W x s ∧ T y x s) ∧
      ∀ z, (W z s ∧ T y z s) ∧ z ≠ x → prefer (π W T y z) (π W T y x) y s :=
  Iff.rfl

/-- Under an asymmetric preference at most one thing is someone's favourite. -/
theorem favourite_subsingleton {R : E → E → S → Prop} {y : E} {s : S}
    (h : ∀ T T', prefer T T' y s → ¬ prefer T' T y s) :
    {x | favourite prefer R y x s}.Subsingleton :=
  fun x hx x' hx' ↦ by_contra fun hne ↦ h _ _ (hx.2 x' ⟨hx'.1, Ne.symm hne⟩) (hx'.2 x ⟨hx.1, hne⟩)

end ViknerJensen2002
