/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.InductiveInference
public import Linglib.Core.Computability.LocallyTestable
public import Linglib.Core.Computability.PiecewiseTestable
public import Linglib.Phonology.Subregular.Stringset.StrictlyLocal
public import Linglib.Phonology.Subregular.Stringset.StrictlyPiecewise
public import Mathlib.Data.List.ReduceOption
public import Mathlib.Data.Multiset.Lattice

/-!
# Heinz, Kasprzik and Kötzing (2012): Learning in the limit with lattice-structured
hypothesis spaces

A lattice space maps each word to a node of an upper semilattice, every node being the join of the
nodes of finitely many words, and the language of a node is the words mapped at or below it. The
lattice learner keeps the join of the nodes it has seen, and so identifies every language of the
class in the limit. It is the learner that conjectures the closure of the data, for the closure
operator sending a set of words to the least language containing it, and a class is a lattice
class exactly when it is the class of closures of finite sets under some closure operator on sets
of words.

Two lattice spaces on the same words have a product, whose languages are the intersections
$L_1(\bigsqcup f_1 D) \cap L_2(\bigsqcup f_2 D)$ over finite sets $D$ of words; these form a
lattice class. The intersections of an arbitrary language of one class with an arbitrary language
of the other form a larger class, which need not be identifiable, and which coincides with the
first when no node has an infinite ascending chain below it.

The paper's subregular classes, the strictly local, strictly piecewise, locally testable and
piecewise testable languages of a given width, are instances, the first two on finite grammars.

## Implementation notes

The paper requires `f` and `⊔` to be computable and learners to be computable functions; here they
are arbitrary, so the results are those of ineffective identification. A learner conjectures a
language rather than an index, so the paper's condition that the indexing be one-to-one disappears.
A lattice space has a least element, which the learner conjectures on the empty sample. The words
form an arbitrary type `W`, of which the paper's `Σ*` is an instance.

The characterization by learners takes the class to be all the languages the learner identifies.
The characterization by least languages has two clauses: each finite set of words has a least
language containing it, and each language is the least containing some finite set. The theorems of
the section on those conditions show what each clause excludes. The sufficient condition by
closure under intersection is stated for a learner whose conjectures lie in the class.

A strictly local grammar is a set of factors of the word padded with boundary symbols, in place of
the paper's product of prefix, suffix and interior factor spaces. The subsequence sets of words
are not closed under joins in the inclusion order, so the strictly piecewise languages are given
by finite sets of permitted subsequences.

## TODO

The order embedding between lattice spaces with nested classes, the closure of a lattice class
under unions, complements and reversal in terms of its semilattice, the pattern languages,
monomials and function-distinguishable classes, the query complexity and the VC-dimension
characterization are not formalized.

## References

* [heinz-kasprzik-kotzing-2012]
* [gold-1967]
* [angluin-1980]
-/

@[expose] public section

namespace HeinzKasprzikKotzing2012

open InductiveInference Set Filter Subregular

universe u

variable {W : Type u}

/-! ### Lattice spaces and the lattice learner -/

section LatticeSpace

variable {V : Type*} [SemilatticeSup V] [OrderBot V] (f : W → V)

/-- `f` maps words to the nodes of a **lattice space** when every node is the join of the nodes of
finitely many words. -/
def IsLatticeSpace : Prop := ∀ v, ∃ D : Finset W, D.sup f = v

/-- The language of a grammar `v` consists of the words mapped at or below it. -/
def language (v : V) : Set W := {x | f x ≤ v}

/-- The lattice learner's grammar: the join of the nodes of the words seen so far. -/
def conjecture (σ : List (Option W)) : V := ((σ.reduceOption : Multiset W).map f).sup

/-- The lattice learner conjectures the language of the join of the nodes it has seen. -/
def learner : Learner W := fun σ ↦ language f (conjecture f σ)

variable {f}

omit [OrderBot V] in
@[simp] theorem mem_language {v : V} {x : W} : x ∈ language f v ↔ f x ≤ v := Iff.rfl

omit [OrderBot V] in
theorem language_mono : Monotone (language f) := fun _ _ hab _ hx ↦ le_trans hx hab

theorem conjecture_le_iff {σ : List (Option W)} {v : V} :
    conjecture f σ ≤ v ↔ content σ ⊆ language f v := by
  rw [conjecture, Multiset.sup_le]
  simp only [Multiset.mem_map, Multiset.mem_coe, List.reduceOption_mem_iff]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h hx⟩

theorem conjecture_le_of_content_subset {σ τ : List (Option W)} (h : content σ ⊆ content τ) :
    conjecture f σ ≤ conjecture f τ :=
  conjecture_le_iff.mpr (h.trans (conjecture_le_iff.mp le_rfl))

theorem subset_language_finset_sup (D : Finset W) : ↑D ⊆ language f (D.sup f) :=
  fun _ hx ↦ Finset.le_sup hx

variable (f) in
/-- The closure operator of `f` sends a set of words to the words whose node lies below every
grammar whose language contains the set: the least language containing it, when there is one. -/
def closure : ClosureOperator (Set W) :=
  .mk₂ (fun S ↦ {x | ∀ v, S ⊆ language f v → f x ≤ v}) (fun _ _ hx _ hv ↦ hv hx)
    fun _ _ hxy _ hz v hv ↦ hz v fun _ hw ↦ hxy hw v hv

theorem closure_coe_finset (D : Finset W) : closure f ↑D = language f (D.sup f) :=
  Set.ext fun _ ↦ ⟨fun hx ↦ hx _ (subset_language_finset_sup D),
    fun hx _ hv ↦ le_trans hx (Finset.sup_le fun _ hy ↦ hv hy)⟩

variable (f) in
theorem learner_eq_closureLearner : learner f = closureLearner (closure f) :=
  funext fun _ ↦ Set.ext fun _ ↦ ⟨fun hx _ hv ↦ le_trans hx (conjecture_le_iff.mpr hv),
    fun hx ↦ hx _ (conjecture_le_iff.mp le_rfl)⟩

theorem identifies_language_finset_sup (D : Finset W) :
    Identifies (learner f) (language f (D.sup f)) := by
  rw [learner_eq_closureLearner, ← closure_coe_finset]
  exact identifies_closureLearner _ D.finite_toSet

/-- Theorem 2.9: the lattice learner identifies every language of its lattice space. -/
theorem identifies_language (hf : IsLatticeSpace f) (v : V) :
    Identifies (learner f) (language f v) := by
  obtain ⟨D, rfl⟩ := hf v
  exact identifies_language_finset_sup D

-- Theorem 4.1: languages are ordered as their grammars are.
theorem language_subset_language_iff (hf : IsLatticeSpace f) {a b : V} :
    language f a ⊆ language f b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ language_mono h⟩
  obtain ⟨D, rfl⟩ := hf a
  exact Finset.sup_le fun _ hx ↦ h (subset_language_finset_sup D hx)

-- Lemma 4.4(v) and Theorem 4.5(iii), (iv): intersections of languages are infima of grammars.
theorem language_eq_iInter_iff (hf : IsLatticeSpace f) {A : Set V} {c : V} :
    language f c = ⋂ v ∈ A, language f v ↔ IsGLB A c := by
  refine ⟨fun h ↦ ⟨fun v hv ↦ (language_subset_language_iff hf).mp
      (h.le.trans (biInter_subset_of_mem hv)), fun d hd ↦ (language_subset_language_iff hf).mp
      (h ▸ subset_iInter₂ fun _ hv ↦ language_mono (hd hv))⟩, fun h ↦ Set.ext fun x ↦ ?_⟩
  simp [le_isGLB_iff h, mem_lowerBounds]

/-- Theorem 4.1: the grammars of a lattice space are ordered as their languages are. -/
def languageEmbedding (hf : IsLatticeSpace f) : V ↪o Set W :=
  .ofMapLEIff (language f) fun _ _ ↦ language_subset_language_iff hf

@[simp] theorem coe_languageEmbedding (hf : IsLatticeSpace f) :
    ⇑(languageEmbedding hf) = language f := rfl

end LatticeSpace

/-! ### Examples 2.4 and 2.8, and Table 1 -/

/-- `fac k` maps a word to the set of its `k`-factors, its substrings of length `k`
(Example 2.4). -/
def fac {α : Type*} [DecidableEq α] (k : ℕ) (w : List α) : Finset (List α) :=
  (w.sublists.filter fun v ↦ v <:+: w ∧ v.length = k).toFinset

theorem mem_fac {α : Type*} [DecidableEq α] {k : ℕ} {v w : List α} :
    v ∈ fac k w ↔ v <:+: w ∧ v.length = k := by
  simp only [fac, List.mem_toFinset, List.mem_filter, List.mem_sublists, decide_eq_true_eq]
  exact ⟨And.right, fun h ↦ ⟨h.1.sublist, h⟩⟩

section Table1

/-- The letters of the paper's running example. -/
inductive Letter
  | a | b
  deriving DecidableEq

open Letter

-- Table 1: the grammar after each of `ab`, `abb`, `aba`, `bba`; it stops changing at `aba`.
theorem table1 :
    conjecture (fac 2) [some [a, b]] = {[a, b]} ∧
    conjecture (fac 2) [some [a, b], some [a, b, b]] = {[a, b], [b, b]} ∧
    conjecture (fac 2) [some [a, b], some [a, b, b], some [a, b, a]] = {[a, b], [b, b], [b, a]} ∧
    conjecture (fac 2) [some [a, b], some [a, b, b], some [a, b, a], some [b, b, a]] =
      {[a, b], [b, b], [b, a]} := by
  decide

-- Example 2.8: the language that forbids the 2-factor `aa`.
theorem language_table1 :
    language (fac 2) ({[a, b], [b, b], [b, a]} : Finset (List Letter)) = {w | ¬ [a, a] <:+: w} := by
  ext w
  refine ⟨fun h haa ↦ absurd (h (mem_fac.2 ⟨haa, rfl⟩)) (by decide), fun h x hx ↦ ?_⟩
  obtain ⟨hx', hlen⟩ := mem_fac.1 hx
  match x, hlen, hx' with
  | [a, a], _, hx' => exact absurd hx' h
  | [a, b], _, _ => decide
  | [b, a], _, _ => decide
  | [b, b], _, _ => decide

theorem identifies_table1 : Identifies (learner (fac 2)) {w | ¬ [a, a] <:+: w} ∧
    [a, b, b, b] ∈ {w : List Letter | ¬ [a, a] <:+: w} ∧
    [a, a, b] ∉ {w : List Letter | ¬ [a, a] <:+: w} := by
  refine ⟨?_, by decide, by decide⟩
  have := identifies_language_finset_sup (f := fac 2) {[a, b], [a, b, b], [a, b, a]}
  rwa [show Finset.sup {[a, b], [a, b, b], [a, b, a]} (fac 2) = {[a, b], [b, b], [b, a]} by decide,
    language_table1] at this

end Table1

/-! ### Properties of the lattice learner (Theorem 2.9) -/

section LearnerProperties

variable {V : Type*} [SemilatticeSup V] [OrderBot V] (f : W → V)

-- Theorem 2.9(i): the learner is iterative, updating its grammar by the join with the new node.
theorem conjecture_append_some (σ : List (Option W)) (x : W) :
    conjecture f (σ ++ [some x]) = conjecture f σ ⊔ f x := by
  refine le_antisymm (conjecture_le_iff.mpr ?_) (sup_le (conjecture_le_of_content_subset ?_) ?_)
  · rw [content_append, content_singleton_some]
    refine union_subset (conjecture_le_iff.mp le_sup_left) ?_
    rintro _ rfl
    exact le_sup_right
  · simp
  · exact conjecture_le_iff.mp le_rfl (by simp)

theorem isSetDriven_learner : IsSetDriven (learner f) :=
  learner_eq_closureLearner f ▸ isSetDriven_closureLearner _

theorem isConsistent_learner : IsConsistent (learner f) :=
  learner_eq_closureLearner f ▸ isConsistent_closureLearner _

theorem isConservative_learner : IsConservative (learner f) :=
  learner_eq_closureLearner f ▸ isConservative_closureLearner _

theorem isStronglyMonotone_learner : IsStronglyMonotone (learner f) :=
  learner_eq_closureLearner f ▸ isStronglyMonotone_closureLearner _

end LearnerProperties

/-! ### Lattice classes -/

/-- A class of languages is a **lattice class** when it is the class of some lattice space. -/
def IsLatticeClass (𝓛 : Set (Set W)) : Prop :=
  ∃ (V : Type u) (_ : SemilatticeSup V) (_ : OrderBot V) (f : W → V),
    IsLatticeSpace f ∧ range (language f) = 𝓛

-- Theorem 4.7(iii), with the clause that each language is the least containing some finite set.
theorem isLatticeClass_iff {𝓛 : Set (Set W)} :
    IsLatticeClass 𝓛 ↔ (∀ D : Finset W, ∃ M, IsLeast {L ∈ 𝓛 | ↑D ⊆ L} M) ∧
      ∀ L ∈ 𝓛, ∃ D : Finset W, IsLeast {L' ∈ 𝓛 | ↑D ⊆ L'} L := by
  classical
  constructor
  · rintro ⟨V, _, _, f, hf, rfl⟩
    have hleast : ∀ D : Finset W,
        IsLeast {L ∈ range (language f) | ↑D ⊆ L} (language f (D.sup f)) :=
      fun D ↦ ⟨⟨⟨_, rfl⟩, subset_language_finset_sup D⟩, by
        rintro _ ⟨⟨v, rfl⟩, hv⟩
        exact language_mono (Finset.sup_le fun _ hx ↦ hv hx)⟩
    refine ⟨fun D ↦ ⟨_, hleast D⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    obtain ⟨D, rfl⟩ := hf v
    exact ⟨D, hleast D⟩
  · rintro ⟨hleast, hgen⟩
    choose cl hcl using hleast
    choose gen hgen using hgen
    let _ : SemilatticeSup 𝓛 :=
      { (inferInstance : PartialOrder 𝓛) with
        sup := fun A B ↦ ⟨cl (gen A A.2 ∪ gen B B.2), (hcl _).1.1⟩
        le_sup_left := fun A B ↦ (hgen A A.2).2
          ⟨(hcl _).1.1, fun _ hx ↦ (hcl _).1.2 (by simp [Finset.mem_coe.mp hx])⟩
        le_sup_right := fun A B ↦ (hgen B B.2).2
          ⟨(hcl _).1.1, fun _ hx ↦ (hcl _).1.2 (by simp [Finset.mem_coe.mp hx])⟩
        sup_le := fun A B C hAC hBC ↦ (hcl _).2 ⟨C.2, by
          rw [Finset.coe_union]
          exact union_subset ((hgen A A.2).1.2.trans hAC) ((hgen B B.2).1.2.trans hBC)⟩ }
    let _ : OrderBot 𝓛 :=
      { bot := ⟨cl ∅, (hcl _).1.1⟩
        bot_le := fun A ↦ (hcl _).2 ⟨A.2, by simp⟩ }
    let f : W → 𝓛 := fun x ↦ ⟨cl {x}, (hcl _).1.1⟩
    have hsingle : ∀ x, x ∈ cl {x} := fun x ↦ (hcl {x}).1.2 (by simp)
    have hf_le : ∀ {x} {A : 𝓛}, f x ≤ A ↔ x ∈ A.1 := fun {x A} ↦
      ⟨fun h ↦ h (hsingle x), fun h ↦ (hcl {x}).2 ⟨A.2, by simpa using h⟩⟩
    refine ⟨𝓛, inferInstance, inferInstance, f, fun A ↦ ⟨gen A A.2, ?_⟩, ?_⟩
    · refine le_antisymm (Finset.sup_le fun x hx ↦ hf_le.mpr ((hgen A A.2).1.2 hx)) ?_
      refine (hgen A A.2).2 ⟨(Finset.sup (gen A A.2) f).2, fun x hx ↦ ?_⟩
      exact (Finset.le_sup (f := f) (Finset.mem_coe.mp hx)) (hsingle x)
    · refine Set.Subset.antisymm ?_ fun L hL ↦ ⟨⟨L, hL⟩, Set.ext fun _ ↦ hf_le⟩
      rintro _ ⟨A, rfl⟩
      have : language f A = A.1 := Set.ext fun _ ↦ hf_le
      rw [this]
      exact A.2

/-- A class of languages is a lattice class exactly when it consists of the closures of the finite
sets of words under some closure operator. -/
theorem isLatticeClass_iff_exists_closureOperator {𝓛 : Set (Set W)} :
    IsLatticeClass 𝓛 ↔ ∃ c : ClosureOperator (Set W), range (fun D : Finset W ↦ c ↑D) = 𝓛 := by
  constructor
  · rintro ⟨V, _, _, f, hf, rfl⟩
    refine ⟨closure f, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨D, rfl⟩
      exact ⟨_, (closure_coe_finset D).symm⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨D, rfl⟩ := hf v
      exact ⟨D, closure_coe_finset D⟩
  · rintro ⟨c, rfl⟩
    have h (D : Finset W) : IsLeast {L ∈ range (fun D : Finset W ↦ c ↑D) | ↑D ⊆ L} (c ↑D) :=
      ⟨⟨⟨D, rfl⟩, c.le_closure _⟩, by
        rintro _ ⟨⟨D', rfl⟩, hD⟩
        exact c.le_closure_iff.mp hD⟩
    refine isLatticeClass_iff.mpr ⟨fun D ↦ ⟨_, h D⟩, ?_⟩
    rintro _ ⟨D, rfl⟩
    exact ⟨D, h D⟩

theorem IsLatticeClass.identifiable {𝓛 : Set (Set W)} (h : IsLatticeClass 𝓛) : Identifiable 𝓛 := by
  obtain ⟨c, rfl⟩ := isLatticeClass_iff_exists_closureOperator.mp h
  exact identifiable_range_closure c

-- Theorem 4.7
theorem isLatticeClass_iff_exists_learner [Countable W] {𝓛 : Set (Set W)} :
    IsLatticeClass 𝓛 ↔ ∃ h : Learner W, IsSetDriven h ∧ IsConsistent h ∧ IsConservative h ∧
      IsStronglyMonotone h ∧ {L | Identifies h L} = 𝓛 := by
  classical
  constructor
  · rintro ⟨V, _, _, f, hf, rfl⟩
    refine ⟨learner f, isSetDriven_learner f, isConsistent_learner f, isConservative_learner f,
      isStronglyMonotone_learner f, Set.Subset.antisymm (fun L hL ↦ ?_) ?_⟩
    · obtain ⟨t, ht⟩ := Text.exists_content_eq L
      obtain ⟨n, hn⟩ := (hL t ht).exists
      exact ⟨_, hn⟩
    · rintro _ ⟨v, rfl⟩
      exact identifies_language hf v
  · rintro ⟨h, hsd, hcons, hcv, hmono, rfl⟩
    have hsnoc : ∀ ρ τ : List (Option W), h ρ ⊆ h (ρ ++ τ) := fun ρ τ ↦ by
      induction τ using List.reverseRecOn with
      | nil => simp
      | append_singleton τ a ih =>
        rw [← List.append_assoc]
        refine ih.trans ?_
        rcases a with _ | x
        · exact (hsd _ _ (by simp)).subset
        · exact hmono _ x
    have hstay := hsd.apply_append hcv
    have hleast : ∀ ρ : List (Option W), IsLeast {L | Identifies h L ∧ content ρ ⊆ L} (h ρ) := by
      intro ρ
      refine ⟨⟨fun t ht ↦ ?_, hcons ρ⟩, ?_⟩
      · filter_upwards [Text.eventually_subset_content_take (content_finite ρ)
          (ht ▸ hcons ρ)] with n hn
        have hsub : content (t.take n) ⊆ h ρ := ht ▸ t.content_take_subset n
        rw [← hstay ρ (t.take n) hsub]
        exact hsd _ _ (by rw [content_append]; exact (union_eq_right.mpr hn).symm)
      · rintro L ⟨hL, hρL⟩
        obtain ⟨t, ht⟩ := Text.exists_content_eq L
        have htext : Text.content (ρ ++ₛ t) = L := by
          rw [Text.content_appendStream, ht, union_eq_right.mpr hρL]
        obtain ⟨n, hn, hge⟩ := ((hL _ htext).and (eventually_ge_atTop ρ.length)).exists
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
        rw [Text.take_appendStream] at hn
        exact hn ▸ hsnoc ρ _
    have hfin : ∀ D : Finset W, content (D.toList.map some) = ↑D := fun D ↦ by
      ext; simp [content]
    refine isLatticeClass_iff.mpr ⟨fun D ↦ ⟨h (D.toList.map some), ?_⟩, fun L hL ↦ ?_⟩
    · have := hleast (D.toList.map some)
      rwa [hfin] at this
    · obtain ⟨t, ht⟩ := Text.exists_content_eq L
      obtain ⟨n, hn⟩ := (hL t ht).exists
      obtain ⟨D, hD⟩ := (content_finite (t.take n)).exists_finset_coe
      refine ⟨D, ?_⟩
      have hlst := hleast (t.take n)
      rw [hn, ← hD] at hlst
      exact hlst

-- Proposition 4.8, for a learner whose conjectures lie in the class.
theorem isLeast_apply_of_inter_mem [Countable W] {𝓛 : Set (Set W)} {h : Learner W}
    (hinter : ∀ L ∈ 𝓛, ∀ M ∈ 𝓛, L ∩ M ∈ 𝓛) (hsd : IsSetDriven h) (hcons : IsConsistent h)
    (hcv : IsConservative h) (hmem : ∀ σ, h σ ∈ 𝓛) (hid : ∀ L ∈ 𝓛, Identifies h L)
    (σ : List (Option W)) : IsLeast {L ∈ 𝓛 | content σ ⊆ L} (h σ) :=
  ⟨⟨hmem σ, hcons σ⟩, fun _ ⟨hL, hσ⟩ ↦ inter_eq_left.mp <| .symm <|
    (hid _ (hinter _ (hmem σ) _ hL)).apply_eq hsd hcv (subset_inter (hcons σ) hσ)
      inter_subset_left⟩

-- Proposition 4.8
theorem isLatticeClass_of_inter_mem [Countable W] {𝓛 : Set (Set W)} {h : Learner W}
    (hinter : ∀ L ∈ 𝓛, ∀ M ∈ 𝓛, L ∩ M ∈ 𝓛) (hsd : IsSetDriven h) (hcons : IsConsistent h)
    (hcv : IsConservative h) (hmem : ∀ σ, h σ ∈ 𝓛) (hid : ∀ L ∈ 𝓛, Identifies h L) :
    IsStronglyMonotone h ∧ IsLatticeClass 𝓛 := by
  have hmono : IsStronglyMonotone h := fun σ x ↦
    (isLeast_apply_of_inter_mem hinter hsd hcons hcv hmem hid σ).2
      ⟨hmem _, subset_trans (by simp) (hcons (σ ++ [some x]))⟩
  refine ⟨hmono, isLatticeClass_iff_exists_learner.mpr ⟨h, hsd, hcons, hcv, hmono,
    Subset.antisymm (fun L hL ↦ ?_) hid⟩⟩
  obtain ⟨t, ht⟩ := Text.exists_content_eq L
  obtain ⟨n, hn⟩ := (hL t ht).exists
  exact hn ▸ hmem _

/-! ### The conditions of Theorem 4.7 -/

theorem not_isLatticeClass_singleton {K : Set W} (hK : K ≠ univ) : ¬IsLatticeClass {K} := by
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem K).mp hK
  rintro ⟨V, _, _, f, _, hrange⟩
  have : language f (f x) ∈ ({K} : Set (Set W)) := hrange ▸ mem_range_self _
  exact hx (mem_singleton_iff.mp this ▸ (le_refl (f x) : x ∈ language f (f x)))

-- Theorem 4.7
theorem exists_learner_singleton (K : Set W) :
    ∃ h : Learner W, IsSetDriven h ∧ IsConsistent h ∧ IsConservative h ∧ IsStronglyMonotone h ∧
      Identifies h K := by
  have hsub : ∀ σ x, content (σ ++ [some x]) ⊆ K ↔ content σ ⊆ K ∧ x ∈ K := fun σ x ↦ by
    rw [content_append, content_singleton_some, union_subset_iff, singleton_subset_iff]
  refine ⟨fun σ ↦ {y | content σ ⊆ K → y ∈ K}, fun σ τ e ↦ by simp only [e],
    fun σ y hy hσ ↦ hσ hy, fun σ x hne hx ↦ hne (Set.ext fun y ↦ ?_),
    fun σ x y hy hσ ↦ hy ((hsub σ x).mp hσ).1, fun t ht ↦ .of_forall fun n ↦ Set.ext fun y ↦ ?_⟩
  · exact ⟨fun h hσ ↦ h ((hsub σ x).mp hσ).1, fun h hσ ↦ h ((hsub σ x).mpr ⟨hσ, hx hσ⟩)⟩
  · exact ⟨fun h ↦ h (ht ▸ t.content_take_subset n), fun h _ ↦ h⟩

-- Theorem 4.7
theorem forall_exists_isLeast_finite_union_univ (D : Finset W) :
    ∃ M, IsLeast {L ∈ {L : Set W | L.Finite ∨ L = univ} | ↑D ⊆ L} M := by
  refine ⟨↑D, ⟨.inl D.finite_toSet, subset_rfl⟩, ?_⟩
  rintro _ ⟨_, hL⟩
  exact hL

theorem not_identifiable_finite_union_univ [Countable W] [Infinite W] :
    ¬Identifiable {L : Set W | L.Finite ∨ L = univ} :=
  not_identifiable_of_finite_subsets (L := univ) (.inr rfl) infinite_univ fun _ _ hT ↦ .inl hT

/-! ### Finite joins and the chain condition -/

section ChainCondition

variable {V : Type*} [SemilatticeSup V] [OrderBot V] {f : W → V}

theorem exists_finset_forall_le {a : V} [WellFoundedGT (Iic a)] {S : Set W}
    (hS : S ⊆ language f a) : ∃ D : Finset W, ↑D ⊆ S ∧ ∀ x ∈ S, f x ≤ D.sup f := by
  classical
  have hsup : ∀ D : Finset W, ↑D ⊆ S → D.sup f ≤ a :=
    fun D hD ↦ Finset.sup_le fun _ hx ↦ hS (hD hx)
  let P : Set (Iic a) := {v | ∃ D : Finset W, ↑D ⊆ S ∧ D.sup f = v.1}
  have hne : P.Nonempty := ⟨⟨⊥, bot_le⟩, ∅, by simp, rfl⟩
  obtain ⟨⟨v, hv⟩, ⟨D, hDS, hDv⟩, hmax⟩ := (wellFounded_gt (α := Iic a)).has_min P hne
  have hDv' : D.sup f = v := hDv
  refine ⟨D, hDS, fun x hx ↦ ?_⟩
  have hins : ↑(insert x D) ⊆ S := by
    rw [Finset.coe_insert]; exact insert_subset hx hDS
  by_contra hle
  have h₁ : v ≤ (insert x D).sup f := hDv' ▸ Finset.sup_mono (Finset.subset_insert _ _)
  have h₂ : f x ≤ (insert x D).sup f := Finset.le_sup (Finset.mem_insert_self _ _)
  have hne' : v ≠ (insert x D).sup f := fun e ↦ hle (hDv' ▸ e ▸ h₂)
  exact hmax ⟨_, hsup _ hins⟩ ⟨_, hins, rfl⟩ (Subtype.mk_lt_mk.mpr (lt_of_le_of_ne h₁ hne'))

-- Definition 2.3, n. 2
theorem isLatticeClass_range_language [∀ v : V, WellFoundedGT (Iic v)] (f : W → V) :
    IsLatticeClass (range (language f)) := by
  refine isLatticeClass_iff.mpr ⟨fun D ↦ ⟨language f (D.sup f), ⟨⟨_, rfl⟩,
    subset_language_finset_sup D⟩, ?_⟩, ?_⟩
  · rintro _ ⟨⟨v, rfl⟩, hv⟩
    exact language_mono (Finset.sup_le fun _ hx ↦ hv hx)
  · rintro _ ⟨a, rfl⟩
    obtain ⟨D, hD, hle⟩ := exists_finset_forall_le (a := a) (S := language f a) subset_rfl
    refine ⟨D, ⟨⟨_, rfl⟩, hD⟩, ?_⟩
    rintro _ ⟨⟨v, rfl⟩, hv⟩ x hx
    exact (hle x hx).trans (Finset.sup_le fun _ hy ↦ hv hy)

end ChainCondition

/-! ### Products of lattice spaces (§3) -/

section Product

variable {V₁ V₂ : Type*} [SemilatticeSup V₁] [OrderBot V₁] [SemilatticeSup V₂] [OrderBot V₂]

omit [OrderBot V₁] [OrderBot V₂] in
theorem language_prod (f₁ : W → V₁) (f₂ : W → V₂) (a : V₁) (b : V₂) :
    language (fun x ↦ (f₁ x, f₂ x)) (a, b) = language f₁ a ∩ language f₂ b := rfl

/-- The languages of the product of two lattice spaces, the intersections of the two languages
generated by one finite set of words, form a lattice class. -/
theorem isLatticeClass_range_inter (f₁ : W → V₁) (f₂ : W → V₂) :
    IsLatticeClass (range fun D : Finset W ↦
      language f₁ (D.sup f₁) ∩ language f₂ (D.sup f₂)) := by
  have h (D : Finset W) : IsLeast {L ∈ (range fun D : Finset W ↦
      language f₁ (D.sup f₁) ∩ language f₂ (D.sup f₂)) | ↑D ⊆ L}
      (language f₁ (D.sup f₁) ∩ language f₂ (D.sup f₂)) :=
    ⟨⟨⟨D, rfl⟩, subset_inter (subset_language_finset_sup D) (subset_language_finset_sup D)⟩, by
      rintro _ ⟨⟨D', rfl⟩, hD⟩
      exact inter_subset_inter
        (language_mono (Finset.sup_le fun _ hx ↦ (hD hx).1))
        (language_mono (Finset.sup_le fun _ hx ↦ (hD hx).2))⟩
  refine isLatticeClass_iff.mpr ⟨fun D ↦ ⟨_, h D⟩, ?_⟩
  rintro _ ⟨D, rfl⟩
  exact ⟨D, h D⟩

-- Under the chain condition every intersection of two languages is generated by one finite set.
theorem isLatticeClass_inter [∀ v : V₁, WellFoundedGT (Iic v)] [∀ v : V₂, WellFoundedGT (Iic v)]
    (f₁ : W → V₁) (f₂ : W → V₂) :
    IsLatticeClass {L | ∃ a b, L = language f₁ a ∩ language f₂ b} := by
  classical
  refine isLatticeClass_iff.mpr ⟨fun D ↦ ⟨language f₁ (D.sup f₁) ∩ language f₂ (D.sup f₂),
    ⟨⟨_, _, rfl⟩, subset_inter (subset_language_finset_sup D) (subset_language_finset_sup D)⟩,
    ?_⟩, ?_⟩
  · rintro _ ⟨⟨a, b, rfl⟩, hD⟩
    exact inter_subset_inter
      (language_mono (Finset.sup_le fun _ hx ↦ (hD hx).1))
      (language_mono (Finset.sup_le fun _ hx ↦ (hD hx).2))
  · rintro _ ⟨a, b, rfl⟩
    obtain ⟨D₁, hD₁, hle₁⟩ := exists_finset_forall_le (f := f₁) (a := a)
      (S := language f₁ a ∩ language f₂ b) inter_subset_left
    obtain ⟨D₂, hD₂, hle₂⟩ := exists_finset_forall_le (f := f₂) (a := b)
      (S := language f₁ a ∩ language f₂ b) inter_subset_right
    refine ⟨D₁ ∪ D₂, ⟨⟨_, _, rfl⟩, by rw [Finset.coe_union]; exact union_subset hD₁ hD₂⟩, ?_⟩
    rintro _ ⟨⟨a', b', rfl⟩, hD⟩ x hx
    refine ⟨(hle₁ x hx).trans (Finset.sup_le fun y hy ↦ (hD ?_).1),
      (hle₂ x hx).trans (Finset.sup_le fun y hy ↦ (hD ?_).2)⟩
    · simp [Finset.mem_coe.mp hy]
    · simp [Finset.mem_coe.mp hy]

/-- A lattice space whose words are the natural numbers and one further word `none`, whose node
lies above every finite set of numbers. The class is the finite sets of numbers together with all
words, learnable because `none` is a telltale of all words. -/
def finsetNode : Option ℕ → WithTop (Finset ℕ)
  | some n => (({n} : Finset ℕ) : WithTop (Finset ℕ))
  | none => ⊤

/-- A lattice space in which a word's node records whether it is `none`. The class is the numbers
and all words. -/
def noneNode : Option ℕ → Bool
  | some _ => false
  | none => true

theorem isLatticeSpace_finsetNode : IsLatticeSpace finsetNode := by
  classical
  refine fun v ↦ ?_
  induction v using WithTop.recTopCoe with
  | top => exact ⟨{none}, by simp [finsetNode]⟩
  | coe F =>
    induction F using Finset.induction_on with
    | empty => exact ⟨∅, rfl⟩
    | insert n F _ ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨insert (some n) D, ?_⟩
      rw [Finset.sup_insert, hD, Finset.insert_eq]
      exact (WithTop.coe_sup _ _).symm

theorem isLatticeSpace_noneNode : IsLatticeSpace noneNode := by
  rintro (_ | _)
  · exact ⟨∅, rfl⟩
  · exact ⟨{none}, by simp [noneNode]⟩

theorem language_finsetNode_coe (F : Finset ℕ) :
    language finsetNode (F : WithTop (Finset ℕ)) = some '' (F : Set ℕ) := by
  ext (_ | n)
  · simp [finsetNode]
  · simp [finsetNode, WithTop.coe_le_coe]

theorem language_noneNode_false : language noneNode false = range some := by
  ext (_ | n) <;> simp [noneNode]

/-- The intersections of a language of one lattice class with a language of another need not be
identifiable: here they include the numbers and all their finite subsets. -/
theorem not_identifiable_inter :
    ¬Identifiable {L | ∃ a b, L = language finsetNode a ∩ language noneNode b} := by
  have huniv₁ : language finsetNode ⊤ = univ :=
    eq_univ_of_forall fun x ↦ show finsetNode x ≤ ⊤ from le_top
  have huniv₂ : language noneNode true = univ :=
    eq_univ_of_forall fun x ↦ show noneNode x ≤ true from le_top
  refine not_identifiable_of_finite_subsets (L := range some)
    ⟨⊤, false, ?_⟩ (infinite_range_of_injective (Option.some_injective ℕ)) fun T hT hfin ↦ ?_
  · rw [huniv₁, univ_inter, language_noneNode_false]
  · have hF : (some ⁻¹' T).Finite := hfin.preimage (Option.some_injective ℕ).injOn
    refine ⟨(hF.toFinset : Finset ℕ), true, ?_⟩
    rw [huniv₂, inter_univ, language_finsetNode_coe, hF.coe_toFinset,
      image_preimage_eq_of_subset hT]

-- §3
theorem not_isLatticeSpace_prod :
    ¬IsLatticeSpace fun x ↦ (finsetNode x, noneNode x) := fun h ↦
  not_identifiable_inter ⟨learner _, by
    rintro _ ⟨a, b, rfl⟩
    exact identifies_language h (a, b)⟩

end Product

/-! ### Subsequence sets under inclusion -/

section SubsequenceSets

open List

private theorem sublist_or_sublist : ∀ w : List Bool, [true] <+ w → [false] <+ w →
    [true, false] <+ w ∨ [false, true] <+ w
  | [], ht, _ => by simp at ht
  | true :: w, _, hf => .inl (cons_sublist_cons.mpr (by simpa using hf))
  | false :: w, ht, _ => .inr (cons_sublist_cons.mpr (by simpa using ht))

theorem not_exists_isLUB_subseqSet :
    ¬∃ v : range (subseqSet 2 : List Bool → Set (List Bool)),
      IsLUB {⟨_, mem_range_self [true]⟩, ⟨_, mem_range_self [false]⟩} v := by
  rintro ⟨⟨_, w, rfl⟩, hub, hlb⟩
  have ht : [true] <+ w :=
    (hub (mem_insert _ _) (show [true] ∈ subseqSet 2 [true] by simp)).1
  have hf : [false] <+ w :=
    (hub (mem_insert_of_mem _ rfl) (show [false] ∈ subseqSet 2 [false] by simp)).1
  have hmem (u : List Bool) (h₁ : [true] <+ u) (h₂ : [false] <+ u) :
      subseqSet 2 w ⊆ subseqSet 2 u := by
    refine hlb (a := ⟨_, mem_range_self u⟩) ?_
    rintro _ (rfl | rfl) s hs
    · exact ⟨hs.1.trans h₁, hs.2⟩
    · exact ⟨hs.1.trans h₂, hs.2⟩
  rcases sublist_or_sublist w ht hf with h | h
  · exact absurd (hmem [false, true] (by simp) (by simp) ⟨h, by simp⟩).1 (by decide)
  · exact absurd (hmem [true, false] (by simp) (by simp) ⟨h, by simp⟩).1 (by decide)

end SubsequenceSets

/-! ### Grammars as finite sets of features

A word has a finite set of features and a grammar permits finitely many, the shape of the paper's
subregular examples. -/

section Features

variable {X : Type*}

-- Definition 2.5, n. 3
theorem isLatticeClass_finite_grammars (F : W → Set X) (hF : ∀ w, (F w).Finite) :
    IsLatticeClass {L | ∃ G : Finset X, L = {w | F w ⊆ ↑G}} := by
  classical
  have : ∀ v : Finset X, WellFoundedGT (Iic v) := fun v ↦
    have : Finite (Iic v) := (Finset.finite_toSet v.powerset).subset fun u hu ↦ by simpa using hu
    Finite.to_wellFoundedGT
  have key (G : Finset X) : language (fun w ↦ (hF w).toFinset) G = {w | F w ⊆ ↑G} :=
    Set.ext fun _ ↦ Set.Finite.toFinset_subset
  have heq : {L | ∃ G : Finset X, L = {w | F w ⊆ ↑G}} =
      range (language fun w ↦ (hF w).toFinset) :=
    Set.ext fun L ↦ ⟨fun ⟨G, hG⟩ ↦ ⟨G, (key G).trans hG.symm⟩,
      fun ⟨G, hG⟩ ↦ ⟨G, hG.symm.trans (key G)⟩⟩
  rw [heq]
  exact isLatticeClass_range_language _

theorem isLatticeClass_factorsThrough (vec : W → X) (hvec : (range vec).Finite) :
    IsLatticeClass {L : Set W | Function.FactorsThrough (· ∈ L) vec} := by
  have heq : {L : Set W | Function.FactorsThrough (· ∈ L) vec} =
      {L | ∃ G : Finset X, L = {w | ({vec w} : Set X) ⊆ ↑G}} := by
    ext L
    constructor
    · intro hL
      refine ⟨(hvec.subset (image_subset_range vec L)).toFinset, Set.ext fun w ↦ ?_⟩
      simp only [mem_ofPred_eq, singleton_subset_iff, Finset.mem_coe, Finite.mem_toFinset,
        mem_image]
      exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨v, hv, e⟩ ↦ (hL e).mp hv⟩
    · rintro ⟨G, rfl⟩ u v e
      simp [e]
  rw [heq]
  exact isLatticeClass_finite_grammars _ fun _ ↦ finite_singleton _

end Features

/-! ### Subregular languages (§3) -/

section Subregular

variable {α : Type u}

theorem isLatticeClass_strictlyLocal (k : ℕ) :
    IsLatticeClass {L : Set (List α) | ∃ G : Finset (Augmented α),
      L = StrictlyLocalGrammar.language k (G : Set (Augmented α))} := by
  simp only [StrictlyLocalGrammar.language_eq_core]
  exact isLatticeClass_finite_grammars _ (StrictlyLocalGrammar.finite_setOf_infix_boundary k)

theorem isLatticeClass_strictlyPiecewise (k : ℕ) :
    IsLatticeClass {L : Set (List α) | ∃ G : Finset (List α),
      L = StrictlyPiecewiseGrammar.language k (G : Set (List α))} := by
  simp only [StrictlyPiecewiseGrammar.language_eq_core]
  exact isLatticeClass_finite_grammars _ (finite_subseqSet k)

theorem isLatticeClass_isLocallyTestable [Finite α] (k : ℕ) :
    IsLatticeClass {L : Set (List α) | Language.IsLocallyTestable L k} :=
  isLatticeClass_factorsThrough (List.kTestVector k) (List.finite_range_kTestVector k)

theorem isLatticeClass_isPiecewiseTestable [Finite α] (k : ℕ) :
    IsLatticeClass {L : Set (List α) | Language.IsPiecewiseTestable L k} :=
  isLatticeClass_factorsThrough (subseqSet k) (finite_range_subseqSet k)

end Subregular

end HeinzKasprzikKotzing2012
