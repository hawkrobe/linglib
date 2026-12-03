/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.List.Pairwise
public import Linglib.Syntax.Feature.Case.Basic
public import Linglib.Syntax.Clause.ArgumentRole
public import Linglib.Syntax.Feature.Slot
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.List.FinRange

/-!
# Case assignment

This file defines the assignment of case to the nominals of a domain. The state of a derivation
is a function `s : ι → FeatureSlot κ` giving each nominal the slot of its case: unvalued until a
value is assigned, valued once one is, and absent for a nominal that bears no case. A nominal is
*caseless* when its slot has no value.

A case rule `r : CaseRule κ` says what an unvalued nominal takes, as a function of the number of
caseless nominals of its domain above it and the number below it. A pass `r.pass lt D s` applies
the rule to every unvalued nominal of the domain `D` at once, where `lt y x` says that `y` stands
above `x`.

A pass never changes a slot that is valued or absent, so it is inflationary. It is not monotone:
valuing one nominal removes it from the caseless nominals another is counted against. A rule
followed by a rule that offers the same thing everywhere is one rule, the first where it offers a
value and the second elsewhere, which is how a disjunctive hierarchy of case realization ends in an
elsewhere case. A rule of dependent case assigned downward gives the same state in one pass over a
domain as when a lower part of the domain is passed over first, and dually for a rule assigned
upward and an upper part. On a list ordered by `lt` the two numbers a nominal is counted against are
counts over the list before it and after it.

## Main definitions

* `Case.Mechanism`: what valued a case, ordered as the disjunctive hierarchy of [marantz-1991].
* `FeatureSlot.caseless`, `FeatureSlot.unvaluedIn`: the caseless and the unvalued nominals of a
  domain.
* `CaseRule`: a case rule.
* `CaseRule.pass`: a pass of a rule over a domain.
* `CaseRule.passUnvalued`: a pass in which a nominal bearing no case is not counted.
* `CaseRule.inOrder`: the rule valuing by rank, as default case marking does in
  [zaenen-maling-thrainsson-1985].
* `CaseRule.downward`, `CaseRule.upward`: the rules of dependent case assigned downward and
  upward.
* `CaseRule.caseFrame`: the cases a rule gives a chain of `n` unvalued nominals.

## Main results

* `CaseRule.le_pass`: a pass is inflationary.
* `CaseRule.not_monotone_pass`: a pass is not monotone.
* `CaseRule.pass_const_pass`: a rule and then a constant rule are one rule.
* `CaseRule.pass_swap`: reversing the relation is exchanging the two numbers a rule reads, so
  the downward and the upward rule are dual.
* `CaseRule.downward_pass_downward_pass`, `CaseRule.upward_pass_upward_pass`: a downward rule
  absorbs an earlier pass over a part of the domain closed under standing below, and an upward
  rule one over a part closed under standing above.
* `CaseRule.pass_getElem`: a pass on a list ordered by `lt` counts before and after a nominal.
* `CaseRule.pass_fin`: the same for positions `Fin n`, as counts over the list of their slots.
* `CaseRule.map_value?_pass`: the values of a pass on a chain of unvalued nominals are the rule's
  case frame.

## Implementation notes

The nominals are a type `ι`, whatever identifies them in a study: positions `Fin n`, labels, or the
tokens of a tree. What stands above what is a relation the study supplies: c-command in a tree, the
hierarchy of functions in a lexical account. It is not an `LT` instance because a grammar may vary
it domain by domain. A domain is a `Finset`, so restricting a pass to what a rule sees is
restricting the domain. The values are of any type, since a language's cases are its own
categories.

A rule reads two numbers and not the caseless nominals themselves, so it cannot tell its
competitors apart. A rule that asks only whether there is a competitor and a rule that values by
rank are both of this form.

## References

* [marantz-1991]
* [zaenen-maling-thrainsson-1985]
* [kalin-2018]
-/

@[expose] public section

open Finset

/-! ### What valued a case -/

namespace Case

/-- What valued a case: a lexical head, a dependent rule, or the elsewhere case of its domain. -/
inductive Mechanism
  /-- A lexical head. -/
  | lexical
  /-- A dependent rule. -/
  | dependent
  /-- The elsewhere case of a domain. -/
  | unmarked
  deriving DecidableEq, Repr, Fintype

/-- The order of the disjunctive hierarchy: a lexical head values before a dependent rule, and a
dependent rule before the elsewhere case. -/
instance : LinearOrder Mechanism := LinearOrder.lift' (·.ctorIdx) (by decide)

variable {ι : Type*}

/-- The slots of nominals entering a domain, `case` giving each the slot of its case: valued by a
lexical head, absent for a nominal that bears no case, and unvalued otherwise. -/
def lexical (case : ι → FeatureSlot Case) (x : ι) : FeatureSlot (Case × Mechanism) :=
  (case x).map (·, .lexical)

@[simp] theorem value?_lexical (case : ι → FeatureSlot Case) (x : ι) :
    (lexical case x).value? = (case x).value?.map (·, .lexical) :=
  FeatureSlot.value?_map _ _

end Case

/-! ### The state -/

namespace FeatureSlot

variable {ι κ : Type*} {D : Finset ι} {s : ι → FeatureSlot κ} {x : ι}

/-- The caseless nominals of `D`: those without a value, whether unvalued or bearing no case. -/
def caseless (D : Finset ι) (s : ι → FeatureSlot κ) : Finset ι :=
  D.filter fun x ↦ (s x).value? = none

/-- The unvalued nominals of `D`. A nominal bearing no case is caseless but not among them. -/
def unvaluedIn (D : Finset ι) (s : ι → FeatureSlot κ) : Finset ι :=
  D.filter fun x ↦ s x = .unvalued

@[simp] theorem mem_caseless : x ∈ caseless D s ↔ x ∈ D ∧ (s x).value? = none := mem_filter

@[simp] theorem mem_unvaluedIn : x ∈ unvaluedIn D s ↔ x ∈ D ∧ s x = .unvalued := mem_filter

@[simp] theorem caseless_unvaluedIn : caseless (unvaluedIn D s) s = unvaluedIn D s :=
  filter_true_of_mem fun x hx ↦ by simp [(mem_unvaluedIn.1 hx).2]

@[simp] theorem caseless_map {κ' : Type*} (g : κ → κ') :
    caseless D (fun x ↦ (s x).map g) = caseless D s := by
  ext; simp [Option.map_eq_none_iff]

@[simp] theorem unvaluedIn_map {κ' : Type*} (g : κ → κ') :
    unvaluedIn D (fun x ↦ (s x).map g) = unvaluedIn D s := by
  ext; simp

end FeatureSlot

/-! ### Case rules -/

/-- A case rule: what an unvalued nominal takes, given how many caseless nominals of its domain
stand above it and how many below. -/
abbrev CaseRule (κ : Type*) := ℕ → ℕ → Option κ

namespace CaseRule

open FeatureSlot

variable {ι κ : Type*} {D : Finset ι} {s : ι → FeatureSlot κ} {x : ι} {v : κ}

/-- The rule valuing with `vs` by rank: a nominal with `i` nominals above it takes the `i`th, so on
a chain the highest takes the first and the next the second. -/
def inOrder (vs : List κ) : CaseRule κ := fun a _ ↦ vs[a]?

/-- The rule offering `o` to a nominal with a caseless nominal above it, the dependent case
assigned downward of [marantz-1991]. -/
def downward (o : Option κ) : CaseRule κ := fun a _ ↦ if 0 < a then o else none

/-- The rule offering `o` to a nominal with a caseless nominal below it, the dependent case
assigned upward of [marantz-1991]. -/
def upward (o : Option κ) : CaseRule κ := fun _ b ↦ if 0 < b then o else none

@[simp] theorem downward_apply (o : Option κ) (a b : ℕ) :
    downward o a b = if 0 < a then o else none := rfl

@[simp] theorem upward_apply (o : Option κ) (a b : ℕ) :
    upward o a b = if 0 < b then o else none := rfl

/-- The marking a rule gives the core roles, three of its cells: S alone in its domain, and A above
P in theirs. -/
def marking (r : CaseRule κ) : ArgumentRole → Option κ
  | .S => r 0 0
  | .A => r 0 1
  | .P => r 1 0
  | .R | .T => none

/-- The case frame a rule gives a chain of `n` unvalued nominals, highest first: each takes what
the rule says of those before it and those after it. -/
def caseFrame (r : CaseRule κ) (n : ℕ) : List (Option κ) :=
  List.ofFn fun i : Fin n ↦ r i (n - 1 - i)

@[simp] theorem length_caseFrame (r : CaseRule κ) (n : ℕ) : (r.caseFrame n).length = n :=
  List.length_ofFn

section Pass

variable [DecidableEq ι] (lt : ι → ι → Prop) [DecidableRel lt]

/-- A pass of the rule `r` over the domain `D`, `lt y x` saying that `y` stands above `x`: each
unvalued nominal of `D` takes what `r` says of the caseless nominals of `D` above and below it, all
of them at once. -/
def pass (r : CaseRule κ) (D : Finset ι) (s : ι → FeatureSlot κ) :
    ι → FeatureSlot κ := fun x ↦
  if x ∈ D ∧ s x = .unvalued then
    .offer (r ((caseless D s).filter (lt · x)).card ((caseless D s).filter (lt x ·)).card)
  else s x

/-- A pass over the unvalued nominals of `D` alone: a nominal bearing no case neither counts nor
receives. -/
def passUnvalued (r : CaseRule κ) (D : Finset ι) (s : ι → FeatureSlot κ) :
    ι → FeatureSlot κ :=
  r.pass lt (unvaluedIn D s) s

variable {lt} {r : CaseRule κ}

theorem pass_of_mem (hx : x ∈ D) (hs : s x = .unvalued) : r.pass lt D s x =
    .offer (r ((caseless D s).filter (lt · x)).card ((caseless D s).filter (lt x ·)).card) :=
  ite_eq_left ⟨hx, hs⟩

theorem pass_of_notMem (hx : x ∉ D) : r.pass lt D s x = s x :=
  ite_eq_right fun h ↦ hx h.1

theorem pass_of_ne_unvalued (hs : s x ≠ .unvalued) : r.pass lt D s x = s x :=
  ite_eq_right fun h ↦ hs h.2

/-- A value, once assigned, persists. -/
theorem pass_of_valued (hs : s x = .valued v) : r.pass lt D s x = .valued v := by
  rw [pass_of_ne_unvalued (by simp [hs]), hs]

/-- A nominal bears no case after a pass exactly when it bore none before. -/
@[simp] theorem pass_eq_absent_iff : r.pass lt D s x = .absent ↔ s x = .absent := by
  by_cases h : x ∈ D ∧ s x = .unvalued
  · simp [pass_of_mem h.1 h.2, h.2]
  · rw [show r.pass lt D s x = s x from ite_eq_right h]

/-- A pass is inflationary. -/
theorem le_pass (r : CaseRule κ) (D : Finset ι) (s : ι → FeatureSlot κ) :
    s ≤ r.pass lt D s := fun x ↦ by
  by_cases h : x ∈ D ∧ s x = .unvalued
  · rw [pass_of_mem h.1 h.2, h.2]
    exact FeatureSlot.unvalued_le_offer _
  · exact (ite_eq_right h).ge

theorem passUnvalued_of_mem (hx : x ∈ unvaluedIn D s) : r.passUnvalued lt D s x =
    .offer (r ((unvaluedIn D s).filter (lt · x)).card ((unvaluedIn D s).filter (lt x ·)).card) := by
  rw [passUnvalued, pass_of_mem hx (FeatureSlot.mem_unvaluedIn.1 hx).2,
    FeatureSlot.caseless_unvaluedIn]

theorem passUnvalued_of_notMem (hx : x ∉ unvaluedIn D s) : r.passUnvalued lt D s x = s x :=
  pass_of_notMem hx

theorem passUnvalued_of_valued (hs : s x = .valued v) : r.passUnvalued lt D s x = .valued v :=
  pass_of_valued hs

/-- A rule that offers nothing leaves the state as it is. -/
theorem pass_of_forall_eq_none (hr : ∀ a b, r a b = none) : r.pass lt D s = s := by
  funext x
  by_cases h : x ∈ D ∧ s x = .unvalued
  · rw [pass_of_mem h.1 h.2, hr, FeatureSlot.offer_none, h.2]
  · exact ite_eq_right h

/-- A rule and then a rule offering `o` everywhere are one rule: the first where it offers a
value, and `o` elsewhere. -/
theorem pass_const_pass (r : CaseRule κ) (o : Option κ) (D : Finset ι) (s : ι → FeatureSlot κ) :
    pass lt (fun _ _ ↦ o) D (r.pass lt D s) = pass lt (fun a b ↦ (r a b).or o) D s := by
  funext x
  by_cases h : x ∈ D ∧ s x = .unvalued
  · have hx := pass_of_mem (lt := lt) (r := r) h.1 h.2
    rw [pass_of_mem (r := fun a b ↦ (r a b).or o) h.1 h.2]
    cases hr : r ((caseless D s).filter (lt · x)).card ((caseless D s).filter (lt x ·)).card with
    | some v =>
      rw [hr] at hx
      rw [pass_of_valued hx]
      rfl
    | none =>
      rw [hr] at hx
      rw [pass_of_mem h.1 hx]
      rfl
  · have hx : r.pass lt D s x = s x := ite_eq_right h
    rw [show pass lt (fun a b ↦ (r a b).or o) D s x = s x from ite_eq_right h]
    by_cases hD : x ∈ D
    · rw [pass_of_ne_unvalued (by rw [hx]; exact fun e ↦ h ⟨hD, e⟩), hx]
    · rw [pass_of_notMem hD, hx]

/-- A pass commutes with renaming the values. -/
theorem map_pass {κ' : Type*} (g : κ → κ') (r : CaseRule κ) (D : Finset ι)
    (s : ι → FeatureSlot κ) (x : ι) : (r.pass lt D s x).map g =
      pass lt (fun a b ↦ (r a b).map g) D (fun x ↦ (s x).map g) x := by
  by_cases h : x ∈ D ∧ s x = .unvalued <;> simp [pass, h]

/-! ### Duality and domains -/

section Domains

variable {D' : Finset ι} {o : Option κ}

/-- Reversing what stands above what is exchanging the two numbers a rule reads. -/
theorem pass_swap (r : CaseRule κ) (D : Finset ι) (s : ι → FeatureSlot κ) :
    r.pass (fun x y ↦ lt y x) D s = pass lt (fun a b ↦ r b a) D s := rfl

theorem value?_eq_none_of_pass (h : (r.pass lt D s x).value? = none) : (s x).value? = none := by
  cases hs : s x with
  | valued v => simp [pass_of_valued hs] at h
  | _ => rfl

theorem downward_pass_of_mem (hx : x ∈ D) (hs : s x = .unvalued) :
    (downward o).pass lt D s x =
      if ∃ y ∈ caseless D s, lt y x then .offer o else .unvalued := by
  rw [pass_of_mem hx hs, downward]
  simp only [card_pos, filter_nonempty_iff]
  split_ifs <;> rfl

/-- A downward rule absorbs an earlier pass of itself over a part of the domain closed under
standing below: a derivation may run it domain by domain from the bottom. -/
theorem downward_pass_downward_pass [IsTrans ι lt] (o : Option κ) (hD : D' ⊆ D)
    (hlow : ∀ y ∈ D', ∀ x ∈ D, lt y x → x ∈ D') (s : ι → FeatureSlot κ) :
    (downward o).pass lt D ((downward o).pass lt D' s) = (downward o).pass lt D s := by
  rcases o with _ | c
  · rw [pass_of_forall_eq_none (D := D') fun a b ↦ by simp [downward]]
  funext x
  by_cases hx : x ∈ D
  swap
  · rw [pass_of_notMem hx, pass_of_notMem hx, pass_of_notMem fun h ↦ hx (hD h)]
  by_cases hs : s x = .unvalued
  swap
  · rw [pass_of_ne_unvalued (by rwa [pass_of_ne_unvalued hs]), pass_of_ne_unvalued hs,
      pass_of_ne_unvalued hs]
  by_cases hA : x ∈ D' ∧ ∃ y ∈ caseless D' s, lt y x
  · obtain ⟨hx', y, hy, hyx⟩ := hA
    have ht : (downward (some c)).pass lt D' s x = .valued c := by
      rw [downward_pass_of_mem hx' hs, ite_eq_left ⟨y, hy, hyx⟩]
      rfl
    rw [pass_of_valued ht, downward_pass_of_mem hx hs,
      ite_eq_left ⟨y, mem_caseless.2 ⟨hD (mem_caseless.1 hy).1, (mem_caseless.1 hy).2⟩, hyx⟩]
    rfl
  · have ht : (downward (some c)).pass lt D' s x = .unvalued := by
      by_cases hx' : x ∈ D'
      · rw [downward_pass_of_mem hx' hs, ite_eq_right fun h ↦ hA ⟨hx', h⟩]
      · rw [pass_of_notMem hx', hs]
    rw [downward_pass_of_mem hx ht, downward_pass_of_mem hx hs]
    refine if_congr ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, mem_caseless.2 ⟨(mem_caseless.1 hy).1,
      value?_eq_none_of_pass (mem_caseless.1 hy).2⟩, hyx⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩ rfl rfl
    obtain ⟨hyD, hys⟩ := mem_caseless.1 hy
    by_cases hty : ((downward (some c)).pass lt D' s y).value? = none
    · exact ⟨y, mem_caseless.2 ⟨hyD, hty⟩, hyx⟩
    · have hy' : y ∈ D' ∧ s y = .unvalued := by
        by_contra h
        exact hty ((show (downward (some c)).pass lt D' s y = s y from ite_eq_right h) ▸ hys)
      rw [downward_pass_of_mem hy'.1 hy'.2] at hty
      split_ifs at hty with hz
      · obtain ⟨z, hz, hzy⟩ := hz
        exact absurd ⟨hlow y hy'.1 x hx hyx, z, hz, _root_.trans hzy hyx⟩ hA
      · exact absurd rfl hty

/-- An upward rule absorbs an earlier pass of itself over a part of the domain closed under
standing above: a derivation may run it domain by domain from the top. -/
theorem upward_pass_upward_pass [IsTrans ι lt] (o : Option κ) (hD : D' ⊆ D)
    (hup : ∀ y ∈ D', ∀ x ∈ D, lt x y → x ∈ D') (s : ι → FeatureSlot κ) :
    (upward o).pass lt D ((upward o).pass lt D' s) = (upward o).pass lt D s :=
  haveI : IsTrans ι fun x y ↦ lt y x := ⟨fun _ _ _ h₁ h₂ ↦ _root_.trans h₂ h₁⟩
  downward_pass_downward_pass (lt := fun x y ↦ lt y x) o hD hup s
end Domains

/-! ### Chains -/

variable [Std.Asymm lt] {xs : List ι} {i : ℕ}

/-- On a list ordered by `lt`, an unvalued nominal takes what the rule says of the caseless
nominals before it and after it. -/
theorem pass_getElem (r : CaseRule κ) (hxs : xs.Pairwise lt) (hi : i < xs.length)
    (hs : s xs[i] = .unvalued) : r.pass lt xs.toFinset s xs[i] =
      .offer (r ((xs.take i).countP fun y ↦ (s y).value? = none)
        ((xs.drop (i + 1)).countP fun y ↦ (s y).value? = none)) := by
  rw [pass_of_mem (List.mem_toFinset.2 (List.getElem_mem hi)) hs, caseless,
    hxs.card_filter_rel_getElem _ hi, hxs.card_filter_getElem_rel _ hi]

/-- On a list ordered by `lt`, a pass over the unvalued nominals gives one of them what the rule
says of the unvalued nominals before it and after it. -/
theorem passUnvalued_getElem (r : CaseRule κ) (hxs : xs.Pairwise lt) (hi : i < xs.length)
    (hs : s xs[i] = .unvalued) : r.passUnvalued lt xs.toFinset s xs[i] =
      .offer (r ((xs.take i).countP fun y ↦ s y = .unvalued)
        ((xs.drop (i + 1)).countP fun y ↦ s y = .unvalued)) := by
  rw [passUnvalued_of_mem (mem_unvaluedIn.2 ⟨List.mem_toFinset.2 (List.getElem_mem hi), hs⟩),
    unvaluedIn, hxs.card_filter_rel_getElem _ hi, hxs.card_filter_getElem_rel _ hi]

/-- On a chain of unvalued nominals, the values of a pass are the rule's case frame. -/
theorem map_value?_pass (r : CaseRule κ) (hxs : xs.Pairwise lt)
    (hs : ∀ x ∈ xs, s x = .unvalued) :
    xs.map (fun x ↦ (r.pass lt xs.toFinset s x).value?) = r.caseFrame xs.length := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  have hi : i < xs.length := by simpa using h₁
  have hc (l : List ι) (hl : ∀ x ∈ l, x ∈ xs) :
      l.countP (fun y ↦ (s y).value? = none) = l.length :=
    List.countP_eq_length.2 fun x hx ↦ by simp [hs x (hl x hx)]
  simp only [List.getElem_map, pass_getElem r hxs hi (hs _ (List.getElem_mem hi)),
    hc _ fun _ ↦ List.mem_of_mem_take, hc _ fun _ ↦ List.mem_of_mem_drop, caseFrame,
    FeatureSlot.value?_offer, List.getElem_ofFn, List.length_take, List.length_drop]
  congr 1 <;> omega

end Pass

/-! ### Positions -/

section Fin

variable {κ : Type*} {n : ℕ} (r : CaseRule κ) (s : Fin n → FeatureSlot κ) (i : Fin n)

/-- Over the positions `Fin n`, an unvalued nominal takes what the rule says of the caseless slots
before its own and after it. -/
theorem pass_fin (hs : s i = .unvalued) : r.pass (· < ·) univ s i =
    .offer (r (((List.ofFn s).take i).countP (·.value? = none))
      (((List.ofFn s).drop (i + 1)).countP (·.value? = none))) := by
  have h := pass_getElem (s := s) r (List.pairwise_lt_finRange n) (i := i) (by simp)
    (by simpa using hs)
  simpa [List.ofFn_eq_map, ← List.map_take, ← List.map_drop, List.countP_map,
    Function.comp_def] using h

/-- Over the positions `Fin n`, a pass over the unvalued nominals gives one of them what the rule
says of the unvalued slots before its own and after it. -/
theorem passUnvalued_fin (hs : s i = .unvalued) : r.passUnvalued (· < ·) univ s i =
    .offer (r (((List.ofFn s).take i).countP (· = .unvalued))
      (((List.ofFn s).drop (i + 1)).countP (· = .unvalued))) := by
  have h := passUnvalued_getElem (s := s) r (List.pairwise_lt_finRange n) (i := i) (by simp)
    (by simpa using hs)
  simpa [List.ofFn_eq_map, ← List.map_take, ← List.map_drop, List.countP_map,
    Function.comp_def] using h

end Fin

/-- A pass is not monotone in the state whenever the rule offers something to a nominal with a
caseless nominal above it that it does not offer one alone: valuing the higher nominal bleeds the
lower one's case. -/
theorem not_monotone_pass {r : CaseRule κ} {c : κ} (h₁ : r 1 0 = some c) (h₀ : r 0 0 = none) :
    ¬ Monotone (r.pass (· < ·) (univ : Finset (Fin 2))) := by
  intro hmono
  let bled : Fin 2 → FeatureSlot κ := fun i ↦ if i = 0 then .valued c else .unvalued
  have hle : (fun _ ↦ .unvalued : Fin 2 → FeatureSlot κ) ≤ bled := by
    intro i
    by_cases hi : i = 0 <;> simp [bled, hi]
  have hcaseless : caseless univ bled = {1} := by
    ext i
    by_cases hi : i = 0
    · simp [bled, hi]
    · simp [bled, show i = 1 by omega]
  have hs : caseless univ (fun _ ↦ .unvalued : Fin 2 → FeatureSlot κ) = univ := by
    ext i
    simp
  have hbled : r.pass (· < ·) univ bled 1 = .unvalued := by
    rw [pass_of_mem (mem_univ _) (by simp [bled]), hcaseless,
      show (({1} : Finset (Fin 2)).filter (· < 1)).card = 0 by decide,
      show (({1} : Finset (Fin 2)).filter (1 < ·)).card = 0 by decide, h₀]
    rfl
  have hfull :
      r.pass (· < ·) univ (fun _ ↦ .unvalued : Fin 2 → FeatureSlot κ) 1 = .valued c := by
    rw [pass_of_mem (s := fun _ ↦ .unvalued) (mem_univ _) rfl, hs,
      show ((univ : Finset (Fin 2)).filter (· < 1)).card = 1 by decide,
      show ((univ : Finset (Fin 2)).filter (1 < ·)).card = 0 by decide, h₁]
    rfl
  have := hmono hle 1
  simp [hbled, hfull] at this

end CaseRule
