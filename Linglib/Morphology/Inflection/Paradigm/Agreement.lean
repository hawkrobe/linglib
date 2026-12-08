/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Morphology.Word.Agree
public import Linglib.Syntax.Feature.Agreement
public import Linglib.Morphology.Exponence.Select
public import Linglib.Morphology.Inflection.Paradigm.Morphome
public import Mathlib.Order.Comparable

/-!
# Agreement paradigms

This file defines the agreement paradigm of a target, a table pairing cells, which are feature
bundles, with the exponents realizing them, and realizes a bundle such as a controller's
agreement bundle by the exponent of the most specific cell it extends.

Since cells are partial, a target reads a controller only along the dimensions its cells
specify: a verb whose cells give person and number realizes a controller bearing gender and case
too by its person and number. Syncretism is two cells with one exponent, and a bundle extending
no cell has no form. Cells may differ in how much they specify, as where gender is distinguished
in some persons only, and a cell that specifies less than another is realized only where the other
does not apply. On a table of incomparable cells realization is
[looking the cell up](##realize_of_mem).

## Implementation notes

Each entry is a rule of exponence applying at the bundles that extend its cell, and realization is
the Elsewhere selection of a `Morphology.RuleSet` under inclusion of cells, so that it does not
depend on the order of the entries wherever the cells a bundle extends include a most specific one.

## Main definitions

* `Agreement.Paradigm`: a table of cells and exponents.
* `Agreement.Paradigm.realize`: the exponent of the most specific cell a bundle extends.
* `Agreement.Paradigm.words`: the tokens of a paradigm of forms.
* `Agreement.Paradigm.tabulate`: the paradigm of a function from cells to exponents.
* `Agreement.Paradigm.entries`: each exponent of a paradigm once, with what its cells share.

## Main statements

* `Agreement.Paradigm.realize_congr`: bundles agreeing wherever some cell is specified are
  realized alike.
* `Agreement.Paradigm.realize_of_mem`: a table of incomparable cells realizes each cell by its
  own exponent.
* `Agreement.Paradigm.realize_tabulate`: the paradigm of a function realizes a cell by the value
  of the function.

## References

* [corbett-1998]
* [kiparsky-1973]
-/

@[expose] public section

namespace Agreement

/-- An agreement paradigm, the table of a target's cells and the exponents realizing them. -/
abbrev Paradigm (Exp : Type*) := List (Features × Exp)

namespace Paradigm

open Morphology

variable {Exp : Type*} {p q : Paradigm Exp} {x y c : Features} {e : Exp}

/-- An entry is a rule of exponence applying at the bundles that extend its cell. -/
instance : ExponenceRule (Features × Exp) Features Exp := ⟨Prod.snd, fun e x ↦ e.1 ≤ x⟩

@[simp] theorem applies_iff {e : Features × Exp} : Applies e x ↔ e.1 ≤ x := Iff.rfl

instance : DecidableRel (Applies : Features × Exp → Features → Prop) :=
  fun e x ↦ inferInstanceAs (Decidable (e.1 ≤ x))

/-- The exponent realizing a bundle, that of the first of the most specific cells it extends. -/
def realize (p : Paradigm Exp) (x : Features) : Option Exp :=
  RuleSet.realizeMinimal p (fun e ↦ OrderDual.toDual e.1) x

/-- The tokens of a paradigm of forms: each form with the category `cat` and with the features
`f` beside the agreement features of its cell. -/
def words (p : Paradigm String) (cat : UD.UPOS) (f : Word.Features) : List Word :=
  p.map fun c ↦ { form := c.2, cat, features := f.withAgreement c.1 }

/-- The cells of the paradigm, in the order of its entries. -/
def cells (p : Paradigm Exp) : List Features := p.map (·.1)

/-- A bundle has no form when it extends no cell, the outcome in which missing agreement
morphology makes a construction ungrammatical rather than taking a default form
([corbett-1998] p. 199). -/
theorem realize_eq_none_iff : p.realize x = none ↔ ∀ e ∈ p, ¬ e.1 ≤ x := by
  simp [realize, RuleSet.realizeMinimal_eq_none_iff, RuleSet.applicable]

/-- The exponent realizing a bundle belongs to a cell the bundle extends, and no cell the bundle
extends is more specific. -/
theorem exists_mem_of_realize_eq_some (h : p.realize x = some e) :
    ∃ c, (c, e) ∈ p ∧ c ≤ x ∧ ∀ e' ∈ p, e'.1 ≤ x → ¬ c < e'.1 := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  have hw := RuleSet.selectMinimal_isElsewhereWinner hr
  exact ⟨r.1, hw.prop.1, hw.prop.2, fun e' he' hle hlt ↦
    hlt.not_ge (hw.le_of_le (j := e') ⟨he', hle⟩ hlt.le)⟩

/-- Bundles that agree wherever some cell is specified are realized alike, so that a target
reads a controller only along the dimensions its cells specify, as in Upper Sorbian *wón je
pisał* 'he wrote' the finite verb reads the person and number of its controller and the
participle its number and gender ([corbett-1998] p. 201). -/
theorem realize_congr (h : ∀ c ∈ p.cells, ∀ d, c d ≠ none → x d = y d) :
    p.realize x = p.realize y := by
  refine RuleSet.realizeMinimal_congr (List.filter_congr fun e he ↦ decide_eq_decide.2 ?_)
  refine Features.le_iff.trans ((forall_congr' fun d ↦ ?_).trans Features.le_iff.symm)
  by_cases hd : e.1 d = none
  · simp [hd]
  · rw [h e.1 (List.mem_map_of_mem he) d hd]

/-- In a paradigm whose cells are pairwise incomparable, as in a table of fully specified cells,
each cell is realized by its own exponent. -/
theorem realize_of_mem (hp : p.cells.Pairwise (IncompRel (· ≤ ·))) (he : (c, e) ∈ p) :
    p.realize c = some e := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 fun h ↦ realize_eq_none_iff.1 h _ he le_rfl
  obtain ⟨c', hc', hle, -⟩ := exists_mem_of_realize_eq_some hr
  obtain rfl : c' = c := by
    by_contra hne
    exact (hp.forall (List.mem_map_of_mem hc') (List.mem_map_of_mem he) hne).1 hle
  have hnd : p.cells.Nodup := hp.imp fun h hcc ↦ h.1 hcc.le
  obtain rfl : r = e := (Prod.mk.inj (List.inj_on_of_nodup_map hnd hc' he rfl)).2
  exact hr

/-- Entries appended to a paradigm leave the realization of a bundle extending none of their
cells unchanged. -/
theorem realize_append_of_forall_not_le (h : ∀ e ∈ q, ¬ e.1 ≤ x) :
    (p ++ q).realize x = p.realize x := by
  have : RuleSet.applicable (p ++ q) x = RuleSet.applicable p x := by
    simpa [RuleSet.applicable, List.filter_append] using h
  simp only [realize, RuleSet.realizeMinimal, RuleSet.selectMinimal, this]

/-! ### Paradigms of functions -/

section Tabulate

variable {κ : Type*} {cell : κ → Features} {f : κ → Exp} {ks : List κ} {k : κ}

/-- The paradigm of the function `f` from cells to exponents: the exponent `f k` at the bundle
`cell k`, for each cell `k` of `ks`. -/
def tabulate (cell : κ → Features) (f : κ → Exp) (ks : List κ) : Paradigm Exp :=
  ks.map fun k ↦ (cell k, f k)

/-- The paradigm of a function over cells with incomparable bundles realizes the bundle of a cell
by the value of the function there. -/
theorem realize_tabulate (hks : (ks.map cell).Pairwise (IncompRel (· ≤ ·))) (hk : k ∈ ks) :
    (tabulate cell f ks).realize (cell k) = some (f k) :=
  realize_of_mem (by rwa [cells, tabulate, List.map_map]) (List.mem_map_of_mem hk)

end Tabulate

/-- The entries of a paradigm: each exponent once, at the infimum of the cells it realizes, as
English *are*, of the second person and the plurals, at the bundle with no person and no number.
-/
def entries [DecidableEq Exp] (p : Paradigm Exp) : Paradigm Exp :=
  ((List.finRange p.length).map fun i ↦
    (fibreInf (fun j : Fin p.length ↦ p[j].2) (fun j ↦ p[j].1) i, p[i].2)).dedup

end Paradigm

end Agreement
