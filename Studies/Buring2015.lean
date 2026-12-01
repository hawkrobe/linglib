/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Focus.Unalternatives

/-!
# Büring 2015

Büring derives focal targets from metrical structure, without F-markers. This file runs his
calculus on a transitive clause such as *Smith ordered breakfast*, for any meanings of its words
and any alternatives to them. Default stress on the object allows exactly the foci containing the
object; reversal on the verb allows the foci containing the verb but not the object, and reversal
on the subject only narrow subject focus. Whether a meaning is a target depends only on which
words it changes, so each of these is checked on the clause whose three words are Booleans.
Reversal inside the promoted subject of a reversed clause gives narrow focus on the promoted
word, and reversal inside its demoted VP leaves no target.

A root must allow only its literal meaning. After Focus Reset at the VP the clause does, and with
no reset no prosody of the clause does, provided the object has an alternative. An F-marked VP
has the targets of narrow focus on its verb, and default stress excludes them.

## References

* [buring-2015]
-/

@[expose] public section

namespace Buring2015

open Set WithAlternatives UnalternativeSemantics

variable {E R O : Type*} (s : E) (v : R) (o : O) {s' : E} {v' : R} {o' : O}

/-- The VP of verb `v` and object `o` with restriction `r` on the verb, weak under default stress
on the object and strong under reversal. -/
def vp (r : Restriction) : WithAlternatives (R × O) :=
  .node Prod.mk .left r (.focused v) (.focused o)

/-- The clause of subject `s` and the VP of `v` and `o`, with restriction `r` on the subject and
`r'` on the verb. -/
def clause (r r' : Restriction) : WithAlternatives (E × R × O) :=
  .node Prod.mk .left r (.focused s) (vp v o r')

private theorem inj {α β : Type*} : Function.Injective2 (@Prod.mk α β) :=
  fun _ _ _ _ ↦ Prod.mk.inj

private theorem bij {α β : Type*} : Function.Bijective (Function.uncurry (@Prod.mk α β)) :=
  Function.bijective_id

/-! ### The VP -/

-- (5)
theorem compl_alternatives_vp_weak : (vp v o .weak).alternativesᶜ = {v}ᶜ ×ˢ {o} := by
  rw [vp, alternatives_node_mk, focused_alternatives, focused_alternatives, univ_prod_univ,
    ← compl_eq_univ_sdiff, compl_compl, focused_ordinary, focused_ordinary, excluded_weak,
    narrow_left, image2_mk_eq_prod]

-- (10)
theorem alternatives_vp_strong : (vp v o .strong).alternatives = {v}ᶜ ×ˢ {o} := by
  rw [vp, alternatives_node_mk, focused_alternatives, focused_alternatives, univ_prod_univ,
    ← compl_eq_univ_sdiff, focused_ordinary, focused_ordinary, excluded_strong, compl_compl,
    narrow_left, image2_mk_eq_prod]

theorem isCompl_alternatives_vp :
    IsCompl (vp v o .weak).alternatives (vp v o .strong).alternatives := by
  rw [alternatives_vp_strong, ← compl_alternatives_vp_weak]
  exact isCompl_compl

/-! ### The clause

Whether a meaning is a target of the clause depends only on which of its words the meaning
changes, so the targets are computed on the clause whose words mean `false` and whose
alternatives mean `true`. -/

section Differs

variable [DecidableEq E] [DecidableEq R] [DecidableEq O]

/-- The words of the clause that a meaning changes: its subject, its verb and its object. -/
def differs : E × R × O → Bool × Bool × Bool :=
  Prod.map (· != s) (Prod.map (· != v) (· != o))

theorem isComap_differs (r r' : Restriction) :
    IsComap (differs s v o) (clause s v o r r') (clause false false false r r') :=
  .node (.focused fun _ ↦ bne_eq_false_iff_eq)
    (.node (.focused fun _ ↦ bne_eq_false_iff_eq) (.focused fun _ ↦ bne_eq_false_iff_eq))

/-- A meaning is a target of the clause exactly when the words it changes are a target of the
clause of Booleans. -/
theorem mem_alternatives_clause_iff (r r' : Restriction) {t : E × R × O} :
    t ∈ (clause s v o r r').alternatives ↔
      differs s v o t ∈ (clause false false false r r').alternatives :=
  (isComap_differs s v o r r').mem_alternatives_iff

end Differs

/-- Default stress allows exactly the foci containing the object, and the literal meaning
(Figure 2). -/
theorem mem_alternatives_clause_weak_weak : ∀ a b c : Bool,
    (a, b, c) ∈ (clause false false false .weak .weak).alternatives ↔
      c = true ∨ a = false ∧ b = false := by
  unfold clause vp
  decide

-- Figure 4
theorem mem_alternatives_clause_weak_strong : ∀ a b c : Bool,
    (a, b, c) ∈ (clause false false false .weak .strong).alternatives ↔
      b = true ∧ c = false := by
  unfold clause vp
  decide

-- Figure 4
theorem mem_alternatives_clause_strong_weak : ∀ a b c : Bool,
    (a, b, c) ∈ (clause false false false .strong .weak).alternatives ↔
      a = true ∧ b = false ∧ c = false := by
  unfold clause vp
  decide

/-- Reversal inside the demoted VP of a reversed clause leaves no target (Figure 5). -/
theorem alternatives_clause_strong_strong : (clause s v o .strong .strong).alternatives = ∅ :=
  alternatives_node_left_strong_eq_empty (not_wellFormed_node_strong inj)

-- Figure 5
theorem alternatives_node_strong_node_strong {P C : Type*} (p : P) (c : C) :
    (node Prod.mk .left .strong (node Prod.mk .left .strong (.focused p) (.focused c))
      (vp v o .weak)).alternatives = ({p}ᶜ ×ˢ {c}) ×ˢ {(v, o)} := by
  have hvp : (vp v o .weak).alternatives ∩ {(v, o)} = {(v, o)} :=
    inter_eq_right.2 (singleton_subset_iff.2 (WellFormed.node_weak inj (.focused _) (.focused _)))
  have hpc : Disjoint (({p}ᶜ : Set P) ×ˢ ({c} : Set C)) {(p, c)} :=
    disjoint_singleton_right.2 fun h ↦ h.1 rfl
  rw [alternatives_node_left_strong inj, alternatives_node_left_strong inj, image2_mk_eq_prod,
    image2_mk_eq_prod]
  simp only [ordinary_node, focused_alternatives, focused_ordinary, univ_inter,
    ← compl_eq_univ_sdiff]
  rw [sdiff_eq_left.2 hpc]
  exact congrArg _ hvp

/-! ### Use Focus! -/

-- Figure 6
theorem alternatives_reset_vp :
    (node Prod.mk .left .weak (.focused s) (.unfeatured (vp v o .weak).ordinary)).alternatives =
      {(s, v, o)} :=
  (given_node_left_iff bij).2 ⟨rfl, .focused _, rfl⟩

/-- With no Focus Reset, no prosody of the clause leaves it only its literal meaning, as (12)
requires of a root. -/
theorem not_given_clause [Nontrivial O] (r r' : Restriction) :
    ¬ (clause s v o r r').Given (s, v, o) := fun h ↦
  have h' : (vp v o r').Given (v, o) := ((given_node_left_iff bij).1 h).2.2
  not_given_of_nontrivial nontrivial_univ o ((given_node_left_iff bij).1 h').2.2

/-! ### Overfocussing -/

/-- An F-marked VP has the targets of narrow focus on its verb, which default stress excludes
(15), (16). -/
theorem mem_alternatives_map₂_and_notMem_clause (hv : v' ≠ v) :
    (s, v', o) ∈ (map₂ Prod.mk (.unfeatured s) (.focused (v, o))).alternatives ∧
      (s, v', o) ∉ (clause s v o .weak .weak).alternatives := by
  classical
  refine ⟨⟨s, rfl, _, mem_univ _, rfl⟩, fun h ↦ ?_⟩
  have hd : differs s v o (s, v', o) = (false, true, false) := by simp [differs, hv]
  rw [mem_alternatives_clause_iff, hd, mem_alternatives_clause_weak_weak] at h
  simp at h

end Buring2015
