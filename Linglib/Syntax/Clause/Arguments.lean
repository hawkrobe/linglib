/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.DeriveFintype
public import Linglib.Syntax.Clause.Alignment
public import Mathlib.Logic.Function.DependsOn

/-!
# Core arguments of a clause

A verbal clause has two core-argument positions, the internal argument, complement of the lexical
core, and the external argument, specifier of Voice. A valency is the set of positions a clause
fills, or that a root, a functional head or a derivation contributes, so valencies form the Boolean
algebra `Finset ArgPosition` and contributions compose by `∪`.

The comparative role of an argument is read off its rank among the core arguments of its clause,
`ArgumentRole.ofRank`. For a position that is its rank in the valency of the clause: the position filled
alone, internal or external, bears S, and in a clause filling both the external position bears A
and the internal one P. The internal position therefore bears S or P and the external one S or A.
The role and the position of an argument are independent classifications: a marking of the roles
that agrees with a marking of the positions on every argument of every clause is neutral. A
marking that reads the position alone, as a split-S system does when its split follows the
position, is then the marking of no assignment to S, A and P.

A clause token assigns an `α`, such as a DP, its φ-features or its number, to each position, with
`none` at an unfilled one, and its filled positions are its valency. A property of clause tokens
is a function out of `Clause.Arguments α`; that it is local to some positions is mathlib's
`DependsOn`, and a role conditions it when replacing the argument bearing that role can change it.
A property local to one position is conditioned by the roles that position bears, so one local to
the internal position is conditioned by S and P, an ergative pattern.

## Main definitions

* `ArgumentRole.ofRank`: the role of the argument of a given rank among a given number.
* `ArgumentStructure.ArgPosition`: the internal and external positions.
* `ArgumentStructure.Valency`: a set of positions.
* `ArgumentStructure.Valency.role`: the comparative role of a position in a clause.
* `Clause.Arguments`, with the shapes `unaccusative`, `unergative`, `transitive` and `empty`.
* `Clause.Arguments.valency`: the filled positions.
* `Clause.Arguments.Conditions`: the roles whose argument conditions a property of clauses.

## Main results

* `ArgumentStructure.Valency.role_eq_some_S_iff`: a position bears S exactly when it alone is
  filled.
* `ArgumentStructure.Valency.exists_role_internal_eq_some_iff`,
  `ArgumentStructure.Valency.exists_role_external_eq_some_iff`: the roles each position bears.
* `ArgumentStructure.Valency.isNeutral_of_role`: a marking of roles that is also a marking of
  positions is neutral.
* `Clause.Arguments.mem_of_dependsOn`: a local property is conditioned only at its positions.
* `Clause.Arguments.conditions_iff_of_dependsOn`: a property local to one position is conditioned
  by the roles that position bears.
* `Clause.Arguments.isErgative_conditions`: a property local to the internal position is
  conditioned ergatively.

## Implementation notes

`Valency.role` is total with value `none` at an unfilled position, not a function on the filled
positions of a valency, since its callers hold a valency and a position separately: a clause token
whose argument is being replaced, and a list of positions filtered through the role.

## References

* [dixon-1994]
* [harley-2014]
* [kratzer-1996]
-/

@[expose] public section

/-- The comparative role of the argument of rank `k`, counted from the highest, among `n` core
arguments: the one argument of an intransitive clause is S, the two of a transitive clause A and
P, and the three of a ditransitive clause A, R and T. -/
def ArgumentRole.ofRank : ℕ → ℕ → Option ArgumentRole
  | 1, 0 => some .S
  | _ + 2, 0 => some .A
  | 2, 1 => some .P
  | 3, 1 => some .R
  | 3, 2 => some .T
  | _, _ => none

namespace ArgumentStructure

/-- A core-argument position of the verbal clause: the internal argument, complement of the
lexical core, or the external argument, specifier of Voice ([kratzer-1996]). -/
inductive ArgPosition where
  | internal
  | external
  deriving DecidableEq, Fintype, Repr

/-- A valency is a set of core-argument positions. -/
abbrev Valency := Finset ArgPosition

namespace Valency

variable {v : Valency} {p : ArgPosition} {r : ArgumentRole}

/-- The comparative role of position `p` in a clause filling the positions `v`: S when `p` alone
is filled, and otherwise P for the internal position and A for the external one. An unfilled
position has no role. -/
def role (v : Valency) (p : ArgPosition) : Option ArgumentRole :=
  if p ∈ v then
    some (if v = Finset.univ then (match p with | .internal => .P | .external => .A) else .S)
  else none

@[simp] theorem role_eq_none_iff : v.role p = none ↔ p ∉ v := by simp [role]

@[simp] theorem isSome_role : (v.role p).isSome ↔ p ∈ v := by simp [role]

theorem mem_of_role_eq_some (h : v.role p = some r) : p ∈ v :=
  isSome_role.1 (h ▸ rfl)

/-- A position bears S exactly when it alone is filled. -/
theorem role_eq_some_S_iff : v.role p = some .S ↔ v = {p} := by decide +revert

theorem role_eq_some_A_iff : v.role p = some .A ↔ p = .external ∧ v = Finset.univ := by
  decide +revert

theorem role_eq_some_P_iff : v.role p = some .P ↔ p = .internal ∧ v = Finset.univ := by
  decide +revert

/-- The role of a position is the role of its rank among the filled positions, the external
position ranking above the internal one. -/
theorem role_eq_ofRank : v.role p =
    if p ∈ v then ArgumentRole.ofRank v.card (if p = .internal ∧ .external ∈ v then 1 else 0)
    else none := by
  decide +revert

@[simp] theorem role_singleton_self : role {p} p = some .S := role_eq_some_S_iff.2 rfl

@[simp] theorem role_univ_internal : role Finset.univ .internal = some .P := rfl

@[simp] theorem role_univ_external : role Finset.univ .external = some .A := rfl

/-- The internal position bears S or P. -/
theorem exists_role_internal_eq_some_iff :
    (∃ v, role v .internal = some r) ↔ r = .S ∨ r = .P := by
  decide +revert

/-- The external position bears S or A. -/
theorem exists_role_external_eq_some_iff :
    (∃ v, role v .external = some r) ↔ r = .S ∨ r = .A := by
  decide +revert

/-! ### Markings of roles and of positions -/

section Marking

variable {κ : Type*} {m : ArgumentRole → κ} {g : ArgPosition → κ}

/-- A marking of roles that agrees with a marking of positions on every argument of every clause
is neutral. -/
theorem isNeutral_of_role
    (h : ∀ (v : Valency) (p : ArgPosition) (r : ArgumentRole), v.role p = some r → m r = g p) :
    Alignment.IsNeutral m :=
  ⟨(h {.external} _ _ role_singleton_self).trans (h _ _ _ role_univ_external).symm,
    (h {.internal} _ _ role_singleton_self).trans (h _ _ _ role_univ_internal).symm⟩

end Marking

end Valency

end ArgumentStructure

namespace Clause

open ArgumentStructure Function

/-- What each core-argument position of a clause token bears, `none` where the
position is unfilled. -/
abbrev Arguments (α : Type*) := ArgPosition → Option α

namespace Arguments

variable {α β : Type*} (x obj subj : α)

/-- An intransitive clause whose sole argument is internal. -/
def unaccusative : Arguments α
  | .internal => some x
  | .external => none

/-- An intransitive clause whose sole argument is external. -/
def unergative : Arguments α
  | .internal => none
  | .external => some x

/-- A transitive clause: an internal argument `obj` and an external one
`subj`. -/
def transitive : Arguments α
  | .internal => some obj
  | .external => some subj

/-- A clause with no core argument filled. -/
def empty : Arguments α := fun _ ↦ none

/-- The filled positions. -/
def valency (c : Arguments α) : Valency := ({p | (c p).isSome} : Finset ArgPosition)

@[simp] theorem mem_valency {c : Arguments α} {p : ArgPosition} :
    p ∈ c.valency ↔ (c p).isSome := by
  simp [valency]

@[simp] theorem valency_unaccusative : (unaccusative x).valency = {.internal} := by
  ext p; cases p <;> simp [unaccusative]

@[simp] theorem valency_unergative : (unergative x).valency = {.external} := by
  ext p; cases p <;> simp [unergative]

@[simp] theorem valency_transitive : (transitive obj subj).valency = {.internal, .external} := by
  ext p; cases p <;> simp [transitive]

@[simp] theorem valency_empty : (empty : Arguments α).valency = ∅ := by
  ext p; simp [empty]

/-! ### Conditioning -/

/-- The argument bearing role `r` conditions the property `F` of clause tokens: in some clause,
replacing that argument alone changes `F`. -/
def Conditions (F : Arguments α → β) (r : ArgumentRole) : Prop :=
  ∃ (c : Arguments α) (p : ArgPosition), c.valency.role p = some r ∧
    ∃ x y : α, F (update c p (some x)) ≠ F (update c p (some y))

/-- A property depending on the positions `s` alone is conditioned only at them: in a clause
where replacing the argument at `p` changes it, `p ∈ s`. -/
theorem mem_of_dependsOn {F : Arguments α → β} {s : Set ArgPosition} (hF : DependsOn F s)
    {c : Arguments α} {p : ArgPosition} {x y : α}
    (h : F (update c p (some x)) ≠ F (update c p (some y))) : p ∈ s := by
  by_contra hp
  refine h (hF fun i hi ↦ ?_)
  rw [update_of_ne (ne_of_mem_of_not_mem hi hp), update_of_ne (ne_of_mem_of_not_mem hi hp)]

section Local

variable {F : Arguments α → β} {p : ArgPosition} {r : ArgumentRole} {x y : α}

private theorem apply_eq_of_dependsOn (hF : DependsOn F {p}) {c c' : Arguments α}
    (h : c p = c' p) : F c = F c' :=
  hF fun _ hi ↦ hi ▸ h

/-- A property local to one position that the argument there can change is conditioned by exactly
the roles that position bears. -/
theorem conditions_iff_of_dependsOn (hF : DependsOn F {p})
    (h : F (update empty p (some x)) ≠ F (update empty p (some y))) :
    Conditions F r ↔ ∃ v : Valency, v.role p = some r := by
  refine ⟨fun ⟨c, q, hr, _, _, hne⟩ ↦ ?_, fun ⟨v, hr⟩ ↦ ?_⟩
  · obtain rfl : q = p := mem_of_dependsOn hF hne
    exact ⟨_, hr⟩
  · refine ⟨fun q ↦ if q ∈ v then some x else none, p, ?_, x, y, fun h' ↦ h ?_⟩
    · rwa [show valency (fun q ↦ if q ∈ v then some x else none) = v by ext q; simp]
    · rw [apply_eq_of_dependsOn hF (c' := update _ p (some x)) (by simp), h']
      exact apply_eq_of_dependsOn hF (by simp)

/-- A property local to the internal position is conditioned ergatively, by S and P and not
by A. -/
theorem isErgative_conditions (hF : DependsOn F {.internal})
    (h : F (unaccusative x) ≠ F (unaccusative y)) : Alignment.IsErgative (Conditions F) := by
  have h' : F (update empty .internal (some x)) ≠ F (update empty .internal (some y)) := fun h' ↦
    h <| (apply_eq_of_dependsOn hF (by simp [unaccusative])).trans <|
      h'.trans (apply_eq_of_dependsOn hF (by simp [unaccusative]))
  simp [Alignment.IsErgative, conditions_iff_of_dependsOn hF h',
    Valency.exists_role_internal_eq_some_iff]

end Local

end Arguments

end Clause
