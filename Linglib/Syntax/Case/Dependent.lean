/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Case.Assignment
public import Linglib.Syntax.Clause.Alignment

/-!
# Dependent case

Structural case read off the arrangement of NPs in a domain, under a disjunctive hierarchy: case a
lexical head has valued is kept; otherwise an NP above a distinct caseless NP in the domain takes
the domain's high case and one below such an NP its low case, the two rules reading the same
configuration, so a domain with both marks the higher NP and the lower NP at once; whatever remains
takes the domain's elsewhere case. The hierarchy is
one case rule, since a rule followed by a rule that offers the same thing everywhere is one rule.
Which of the two dependent rules a clause has is its alignment: accusative, ergative, tripartite
or neutral, and the rules of an alignment mark the core roles with it. Among NPs listed from the
highest down, one without lexical case takes what the hierarchy says of the NPs without lexical
case before it and after it.

## Implementation notes

Height is the study's relation (`CaseRule.pass`), c-command in the accounts that state these rules.
The rules are generic in what an NP is, so a cyclic grammar can run them domain by domain.

## References

* [marantz-1991]
* [baker-2015]
-/

@[expose] public section

namespace DependentCase

open Case CaseRule FeatureSlot

variable {ι : Type*}

/-! ### Rules -/

/-- The rules of one domain: the case of an NP above a distinct caseless NP in it, the case of one
    below such an NP, and the elsewhere case. -/
structure Rules where
  /-- The case of an NP above a distinct caseless NP in the domain. -/
  high : Option Case := none
  /-- The case of an NP below such an NP. -/
  low : Option Case := none
  /-- The elsewhere case. -/
  unmarked : Option Case := none
  deriving DecidableEq, Repr

/-- The clausal rules of an alignment: accusative on the lower NP, ergative on the higher,
    both, or neither, with the elsewhere case absolutive where the higher NP is marked and
    nominative otherwise. A split-S system is not a dependent-case setting and gets the
    neutral rules. -/
def Rules.ofAlignment : Alignment.AlignmentType → Rules
  | .accusative => { low := some .acc, unmarked := some .nom }
  | .ergative => { high := some .erg, unmarked := some .abs }
  | .tripartite => { high := some .erg, low := some .acc, unmarked := some .abs }
  | .neutral | .active => { unmarked := some .nom }

/-! ### The passes -/

/-- The dependent rules: the high case for an NP with a caseless NP below it, otherwise the low
    case for one with a caseless NP above it; an NP in both positions takes the high case. -/
def Rules.dependent (r : Rules) : CaseRule (Case × Mechanism) := fun a b ↦
  ((upward r.high a b).or (downward r.low a b)).map (·, .dependent)

/-- The elsewhere case, whatever surrounds the NP. -/
def Rules.elsewhere (r : Rules) : CaseRule (Case × Mechanism) :=
  fun _ _ ↦ r.unmarked.map (·, .unmarked)

/-- The disjunctive hierarchy as one rule: the dependent rules where they apply, and otherwise the
elsewhere case. -/
def Rules.toCaseRule (r : Rules) : CaseRule (Case × Mechanism) :=
  fun a b ↦ (r.dependent a b).or (r.elsewhere a b)

section Pass

variable [DecidableEq ι] (lt : ι → ι → Prop) [DecidableRel lt]

variable {lt} {r : Rules} {D : Finset ι} {s : ι → FeatureSlot (Case × Mechanism)} {x y : ι}
  {c : Case}

/-! ### What the passes assign -/

/-- The hierarchy as one pass is the dependent rules, then the elsewhere case. -/
theorem Rules.elsewhere_pass_dependent_pass :
    r.elsewhere.pass lt D (r.dependent.pass lt D s) = r.toCaseRule.pass lt D s :=
  pass_const_pass r.dependent _ D s

/-! ### What the dependent rules do -/

omit [DecidableEq ι] in
private theorem card_filter_pos (hy : y ∈ caseless D s) {P : ι → Prop} [DecidablePred P]
    (hP : P y) : 0 < ((caseless D s).filter P).card :=
  Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, hP⟩⟩

/-- A caseless NP with a caseless NP below it in the domain takes the high case. -/
theorem Rules.dependent_pass_high (hx : x ∈ D) (hs : s x = .unvalued) (hy : y ∈ caseless D s)
    (hxy : lt x y) (hc : r.high = some c) :
    r.dependent.pass lt D s x = .valued (c, .dependent) := by
  rw [pass_of_mem hx hs]
  simp [Rules.dependent, card_filter_pos hy hxy, hc]

/-- A caseless NP with a caseless NP above it in the domain, and none below it that the high
    rule could mark it for, takes the low case. -/
theorem Rules.dependent_pass_low (hx : x ∈ D) (hs : s x = .unvalued) (hy : y ∈ caseless D s)
    (hyx : lt y x) (hhigh : r.high = none ∨ ∀ z ∈ caseless D s, ¬ lt x z) (hc : r.low = some c) :
    r.dependent.pass lt D s x = .valued (c, .dependent) := by
  have hn : (if 0 < ((caseless D s).filter (lt x ·)).card then r.high else none) = none := by
    rcases hhigh with h | h
    · simp [h]
    · have : (caseless D s).filter (lt x ·) = ∅ := Finset.filter_eq_empty_iff.2 fun z hz ↦ h z hz
      simp [this]
  have ha := card_filter_pos (P := (lt · x)) hy hyx
  rw [pass_of_mem hx hs, Rules.dependent]
  simp only [upward_apply, downward_apply, hn, Option.none_or, ite_eq_left ha, hc]
  rfl

/-- A caseless NP alone in its domain is untouched by the dependent rules. -/
theorem Rules.dependent_pass_alone (hx : x ∈ D) (hs : s x = .unvalued)
    (halone : ∀ z ∈ caseless D s, ¬ lt x z ∧ ¬ lt z x) : r.dependent.pass lt D s x = .unvalued := by
  have ha : (caseless D s).filter (lt · x) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun z hz ↦ (halone z hz).2
  have hb : (caseless D s).filter (lt x ·) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun z hz ↦ (halone z hz).1
  rw [pass_of_mem hx hs, ha, hb]
  simp [Rules.dependent]

/-- Rules with no dependent case leave the state as it is. -/
theorem Rules.dependent_pass_of_eq_none (hh : r.high = none) (hl : r.low = none)
    (s : ι → FeatureSlot (Case × Mechanism)) : r.dependent.pass lt D s = s :=
  CaseRule.pass_of_forall_eq_none fun _ _ ↦ by simp [Rules.dependent, hh, hl]

/-- Rules with no elsewhere case leave the state as it is. -/
theorem Rules.elsewhere_pass_of_eq_none (hu : r.unmarked = none)
    (s : ι → FeatureSlot (Case × Mechanism)) : r.elsewhere.pass lt D s = s :=
  CaseRule.pass_of_forall_eq_none fun _ _ ↦ by simp [Rules.elsewhere, hu]

end Pass

/-! ### The one-domain algorithm -/

section Assign

variable [DecidableEq ι]

/-- Case for the distinct NPs `xs`, listed from the highest down, `lex` giving the case a lexical
    head has valued: the dependent rules, then the elsewhere case. -/
def Rules.assign (r : Rules) (lex : ι → Option Case) (xs : List ι) :
    ι → FeatureSlot (Case × Mechanism) :=
  r.toCaseRule.pass (xs.idxOf ⁻¹'o (· < ·)) xs.toFinset (lexical fun x ↦ .offer (lex x))

/-- An NP a lexical head has valued keeps its case. -/
theorem Rules.assign_of_lexical (r : Rules) {lex : ι → Option Case} (xs : List ι) {x : ι}
    {c : Case} (hl : lex x = some c) : r.assign lex xs x = .valued (c, .lexical) :=
  CaseRule.pass_of_valued (by simp [lexical, hl])

/-- An NP no lexical head has valued takes what the hierarchy says of the NPs without lexical
case before it and after it. -/
theorem Rules.assign_getElem (r : Rules) {lex : ι → Option Case} {xs : List ι} (hxs : xs.Nodup)
    {i : ℕ} (hi : i < xs.length) (hl : lex xs[i] = none) : r.assign lex xs xs[i] =
      .offer (r.toCaseRule ((xs.take i).countP fun y ↦ lex y = none)
        ((xs.drop (i + 1)).countP fun y ↦ lex y = none)) := by
  rw [Rules.assign, pass_getElem _ hxs.pairwise_idxOf_lt hi (by simp [lexical, hl])]
  simp [lexical]

/-- The valuation of an NP no dependent rule reaches: its lexical case, or the elsewhere case. -/
def Rules.alone (r : Rules) (l : Option Case) : Option (Case × Mechanism) :=
  (l.map (·, Mechanism.lexical)).or (r.unmarked.map (·, .unmarked))

/-- A sole NP is never reached by a dependent rule. -/
theorem Rules.assign_singleton (r : Rules) (lex : ι → Option Case) (x : ι) :
    r.assign lex [x] x = .offer (r.alone (lex x)) := by
  cases hx : lex x with
  | some c => simp [r.assign_of_lexical [x] hx, Rules.alone]
  | none =>
    simpa [Rules.toCaseRule, Rules.dependent, Rules.elsewhere, Rules.alone] using
      r.assign_getElem (xs := [x]) (List.nodup_singleton x) (i := 0) (by simp) hx

/-- Of two NPs the dependent rules reach both or neither: when neither has lexical case, the
    higher takes the high case and the lower the low case, where the rules have one. -/
theorem Rules.assign_pair (r : Rules) (lex : ι → Option Case) {x y : ι} (hxy : x ≠ y) :
    r.assign lex [x, y] x =
        .offer (if lex x = none ∧ lex y = none
          then (r.high.map (·, .dependent)).or (r.alone (lex x)) else r.alone (lex x)) ∧
      r.assign lex [x, y] y =
        .offer (if lex x = none ∧ lex y = none
          then (r.low.map (·, .dependent)).or (r.alone (lex y)) else r.alone (lex y)) := by
  have hnd : [x, y].Nodup := by simp [hxy]
  refine ⟨?_, ?_⟩
  · cases hx : lex x with
    | some c => simp [r.assign_of_lexical [x, y] hx, Rules.alone]
    | none =>
      have h := r.assign_getElem hnd (i := 0) (by simp) hx
      cases hy : lex y <;>
        simpa [Rules.toCaseRule, Rules.dependent, Rules.elsewhere, Rules.alone, hy] using h
  · cases hy : lex y with
    | some c => simp [r.assign_of_lexical [x, y] hy, Rules.alone]
    | none =>
      have h := r.assign_getElem hnd (i := 1) (by simp) hy
      cases hx : lex x <;>
        simpa [Rules.toCaseRule, Rules.dependent, Rules.elsewhere, Rules.alone, hx] using h

end Assign

/-! ### Alignment -/

/-- The marking the rules give the core roles. -/
def Rules.marking (r : Rules) (x : ArgumentRole) : Option Case :=
  (r.toCaseRule.marking x).map (·.1)

/-- The marking is what the algorithm assigns the core roles: S alone in its domain, and A above P
in theirs. -/
theorem Rules.marking_eq_assign (r : Rules) (x : ArgumentRole) : r.marking x =
    (r.assign (fun _ ↦ none) (if x = .S then [ArgumentRole.S] else [.A, .P]) x).value?.map
      (·.1) := by
  obtain ⟨hi, lo, un⟩ := r
  cases x <;> cases hi <;> cases lo <;> cases un <;> rfl

/-- An intransitive subject takes the elsewhere case. -/
theorem Rules.marking_S (r : Rules) : r.marking .S = r.unmarked := by
  obtain ⟨hi, lo, un⟩ := r
  cases hi <;> cases lo <;> cases un <;> rfl

/-- A transitive subject takes the high case, if the rules have one, and else the elsewhere
    case. -/
theorem Rules.marking_A (r : Rules) : r.marking .A = r.high.or r.unmarked := by
  obtain ⟨hi, lo, un⟩ := r
  cases hi <;> cases lo <;> cases un <;> rfl

/-- A transitive object takes the low case, if the rules have one, and else the elsewhere
    case. -/
theorem Rules.marking_P (r : Rules) : r.marking .P = r.low.or r.unmarked := by
  obtain ⟨hi, lo, un⟩ := r
  cases hi <;> cases lo <;> cases un <;> rfl

/-- The rules mark a transitive subject as they mark an intransitive one unless they have a high
    case distinct from the elsewhere case: the two subjects differ only in the NP the transitive
    one stands above, which only the high rule reads. -/
theorem Rules.marking_S_eq_marking_A_iff (r : Rules) :
    r.marking .S = r.marking .A ↔ r.high = none ∨ r.high = r.unmarked := by
  rw [r.marking_S, r.marking_A]
  cases r.high with
  | none => simp
  | some c =>
    simp only [Option.some_or, reduceCtorEq, false_or]
    exact eq_comm

/-- Rules without a high case are not ergative. -/
theorem Rules.not_isErgative_marking_of_high_eq_none {r : Rules} (h : r.high = none) :
    ¬ Alignment.IsErgative r.marking :=
  fun he ↦ he.2 (r.marking_S_eq_marking_A_iff.2 (.inl h))

/-- The rules of an alignment mark the core roles with that alignment. -/
theorem Rules.classifies_marking_ofAlignment {a : Alignment.AlignmentType} (ha : a ≠ .active) :
    a.Classifies (Rules.ofAlignment a).marking := by
  cases a <;> first | exact absurd rfl ha | decide

end DependentCase
