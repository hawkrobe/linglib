module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.DeriveFintype
public import Linglib.Syntax.Clause.Alignment

/-!
# Valency

A verbal clause has two core-argument positions, the internal argument, complement of the lexical
core, and the external argument, specifier of Voice. A valency is the set of positions a clause
fills, or that a root, a functional head or a derivation contributes, so valencies form the Boolean
algebra `Finset ArgPosition` and contributions compose by `∪`.

The comparative role of a position is read off the valency of its clause: the position filled
alone, internal or external, bears S, and in a clause filling both the external position bears A
and the internal one P. The internal position therefore bears S or P and the external one S or A.
The role and the position of an argument are independent classifications: a marking of the roles
and a marking of the positions that agree on every argument of every clause are both constant. A
marking that reads the position alone, as a split-S system does when its split follows the
position, is then the marking of no assignment to S, A and P.

## Main definitions

* `ArgumentStructure.ArgPosition`: the internal and external positions.
* `ArgumentStructure.Valency`: a set of positions.
* `ArgumentStructure.Valency.role`: the comparative role of a position in a clause.

## Main results

* `ArgumentStructure.Valency.role_eq_some_S_iff`: a position bears S exactly when it alone is
  filled.
* `ArgumentStructure.Valency.exists_role_internal_eq_some_iff`,
  `ArgumentStructure.Valency.exists_role_external_eq_some_iff`: the roles each position bears.
* `ArgumentStructure.Valency.isNeutral_of_role`: a marking of roles that is also a marking of
  positions is neutral.

## Implementation notes

`Valency.role` is total with value `none` at an unfilled position, not a function on the filled
positions of a valency, since its callers hold a valency and a position separately: a clause token
whose argument is being replaced, and a list of positions filtered through the role.

## References

* [dixon-1994]
* [kratzer-1996]
-/

@[expose] public section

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

/-- A marking of positions that agrees with a marking of roles on every argument of every clause
marks the two positions alike. -/
theorem apply_internal_eq_apply_external
    (h : ∀ (v : Valency) (p : ArgPosition) (r : ArgumentRole), v.role p = some r → m r = g p) :
    g .internal = g .external :=
  (h {.internal} _ _ role_singleton_self).symm.trans (h {.external} _ _ role_singleton_self)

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
