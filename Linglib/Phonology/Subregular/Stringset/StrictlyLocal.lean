/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Computability.Language
public import Linglib.Phonology.Subregular.Stringset.Boundary
public import Linglib.Phonology.Subregular.ModelTheory.Local
public import Linglib.Phonology.Subregular.ModelTheory.WordModel.Factor
public import Linglib.Core.Computability.LocallyTestable
public import Linglib.Core.Order.GenerateCompleteBoolean
public import Linglib.Core.Relation.SetRel

/-!
# Strictly local languages (SL_k)

A language `L` is **strictly `k`-local** when membership is determined by the
length-`k` substrings of the boundary-augmented input: a grammar is a set `G` of
permitted `k`-factors, and `w ∈ L` iff every `k`-factor of `boundary k w` lies in
`G`. The grammar may be any set, finite or not. Over a finite alphabet only the finitely many
`k`-factors matter, so this agrees with the usual finite grammars; over an infinite alphabet it
admits languages that no finite set of permitted or forbidden factors defines, such as the
strictly increasing sequences of natural numbers, strictly `2`-local here. A finite set `F` of
forbidden factors presents its language as `ofForbidden F`, whose grammar `Fᶜ` is infinite over
an infinite alphabet.

The language of a grammar is the core of the relation between a word and its `k`-factors, the
upper adjoint of the map taking a set of words to the factors they contain
(`StrictlyLocalGrammar.language_eq_core`). Intersection and monotonicity are then mathlib's
facts about the core, and a language is strictly `k`-local exactly when the factors of its
members regenerate it (`Language.isStrictlyLocal_iff_language_image`).

## Main definitions

* `StrictlyLocalGrammar α`: a grammar is just a set of permitted factors over
  `Augmented α`; the locality width `k` is supplied to `language`, not baked in.
* `StrictlyLocalGrammar.language k`: the `Language α` it generates at width `k`.
* `StrictlyLocalGrammar.ofForbidden`: the grammar of a forbidden-factor set (its
  complement).
* `Language.IsStrictlyLocal L k`: `L` is strictly `k`-local.
* `Language.SuffixSubstitutionClosed L k`: members sharing a length-`(k − 1)` window
  admit suffix crossover.

## Main results

* `StrictlyLocalGrammar.language_eq_core`: the language is `SetRel.core` of the factor relation.
* `Language.isStrictlyLocal_iff_language_image`: the canonical grammar, the factors of the
  members, regenerates every strictly local language.
* `Language.isStrictlyLocal_iff_wordModel`: for `k ≥ 2`, strict `k`-locality of a language is
  strict `k`-locality of the set of word models of its padded words under successor.
* `Language.isStrictlyLocal_iff_suffixSubstitutionClosed`: for `k ≥ 2`, strict
  `k`-locality is exactly closure under suffix substitution: the crossover's factors
  split into the two members' shared parts, and conversely a member is marched along a word
  whose factors are licensed (`Language.SuffixSubstitutionClosed.mem_of_exists_infix`), the
  argument the word models of `Subregular.WordModel` share.

* `List.kTestVector_eq_iff_setOf_infix_boundary`,
  `Language.isLocallyTestable_iff_forall_setOf_infix_boundary`: two words have the same `k`-test
  vector exactly when their padded forms have the same factors of length `k`, so a language is
  locally `k`-testable exactly when membership depends only on those factors.
* `Language.IsStrictlyLocal.toIsLocallyTestable`: `SL_k ⊆ LT_k`.
* `Language.isLocallyTestable_iff_generateCompleteBoolean`,
  `Language.isLocallyTestable_iff_mem_closure`: the locally `k`-testable languages are generated
  from the strictly `k`-local ones by complements and arbitrary unions, and over a finite alphabet
  by the Boolean operations.
* `Language.IsStrictlyLocal.isStarFree`: `SL_k ⊆ SF` over a finite alphabet.

## Implementation notes

Grammars are arbitrary sets over an arbitrary alphabet rather than finite sets over a finite one.
Only star-freeness assumes a finite alphabet (`Language.IsStrictlyLocal.isStarFree`). Learning from
positive data needs finite grammars: at a fixed width the languages of arbitrary grammars are
identifiable in the limit only over a finite alphabet.

## References

* [rogers-pullum-2011]
* [mcnaughton-papert-1971]
-/

@[expose] public section

open Subregular

variable {α : Type*}

/-- A **strictly-local grammar** over `α` is a set of *permitted* factors over the
boundary-augmented alphabet `Option α`, with `none` the boundary. The locality width `k` is an
argument of `language`. -/
abbrev StrictlyLocalGrammar (α : Type*) := Set (Augmented α)

namespace StrictlyLocalGrammar

/-- The language generated at width `k` consists of the strings whose boundary-augmented form
has every infix of length `k` permitted. -/
def language (k : ℕ) (G : StrictlyLocalGrammar α) : Language α :=
  {w | ∀ f, f.length = k → f <:+: boundary k w → f ∈ G}

@[simp] lemma mem_language (k : ℕ) (G : StrictlyLocalGrammar α) (w : List α) :
    w ∈ G.language k ↔ ∀ f, f.length = k → f <:+: boundary k w → f ∈ G :=
  Iff.rfl

/-- The grammar of a **forbidden**-factor set is its complement: a string is
accepted iff none of its `k`-factors are forbidden. -/
def ofForbidden (forbidden : Set (Augmented α)) : StrictlyLocalGrammar α := forbiddenᶜ

@[simp] lemma mem_ofForbidden_language (forbidden : Set (Augmented α)) (k : ℕ)
    (w : List α) :
    w ∈ (ofForbidden forbidden).language k
      ↔ ∀ f, f.length = k → f <:+: boundary k w → f ∉ forbidden :=
  Iff.rfl

theorem mem_language_iff_window {k : ℕ} {G : StrictlyLocalGrammar α} {w : List α} (hk : 1 ≤ k) :
    w ∈ G.language k ↔ ∀ i : ℤ, 1 - k ≤ i → i < w.length → window k w i ∈ G := by
  rw [mem_language]
  constructor
  · intro h i h1 h2
    obtain ⟨hf, hl⟩ := (infix_boundary_and_length_eq_iff hk).mpr ⟨i, h1, h2, rfl⟩
    exact h _ hl hf
  · intro h f hl hf
    obtain ⟨i, h1, h2, rfl⟩ := (infix_boundary_and_length_eq_iff hk).mp ⟨hf, hl⟩
    exact h i h1 h2

/-! ### The factor relation -/

/-- The language at width `k` is the core of the relation taking a word to its `k`-factors. -/
theorem language_eq_core (k : ℕ) (G : StrictlyLocalGrammar α) :
    G.language k =
      (SetRel.cgraph fun w : List α ↦ {f | f <:+: boundary k w ∧ f.length = k}).core G :=
  Set.ext fun _ ↦ ⟨fun h _ hf ↦ h _ hf.2 hf.1, fun h _ hl hf ↦ h ⟨hf, hl⟩⟩

theorem finite_setOf_infix_boundary (k : ℕ) (w : List α) :
    {f | f <:+: boundary k w ∧ f.length = k}.Finite :=
  (List.finite_toSet (boundary k w).sublists).subset fun _ hf ↦ List.mem_sublists.mpr hf.1.sublist

theorem language_inter (k : ℕ) (G₁ G₂ : StrictlyLocalGrammar α) :
    (G₁ ∩ G₂).language k = G₁.language k ⊓ G₂.language k := by
  simp only [language_eq_core]
  exact SetRel.core_inter _ _ _

theorem language_mono (k : ℕ) : Monotone (language k : StrictlyLocalGrammar α → Language α) :=
  fun G₁ G₂ h ↦ by
    simp only [language_eq_core]
    exact SetRel.core_subset_core h

end StrictlyLocalGrammar

namespace Language

variable {α : Type*}


/-- A language `L` is **strictly `k`-local** iff some `StrictlyLocalGrammar α` generates it at
width `k`. Witness-style, mirroring `Language.IsRegular`/`Language.IsContextFree`
("L is regular iff some DFA accepts L"). -/
def IsStrictlyLocal (L : Language α) (k : ℕ) : Prop :=
  ∃ G : StrictlyLocalGrammar α, G.language k = L

/-- A language is strictly `k`-local iff its canonical grammar, the `k`-factors of its members,
generates it. -/
theorem isStrictlyLocal_iff_language_image {L : Language α} {k : ℕ} :
    L.IsStrictlyLocal k ↔
      StrictlyLocalGrammar.language k {f | ∃ z ∈ L, f <:+: boundary k z ∧ f.length = k} = L := by
  refine ⟨?_, fun h ↦ ⟨_, h⟩⟩
  rintro ⟨G, rfl⟩
  simp only [StrictlyLocalGrammar.language_eq_core]
  exact SetRel.image_core_gc.u_l_u_eq_u G

/-! ### Suffix substitution closure -/

/-- `L` is closed under *suffix substitution* at width `k` when two members sharing a
length-`(k − 1)` window admit the crossover of their suffixes at it. -/
def SuffixSubstitutionClosed (L : Language α) (k : ℕ) : Prop :=
  ∀ u₁ v₁ u₂ v₂ x : List α, x.length = k - 1 →
    u₁ ++ x ++ v₁ ∈ L → u₂ ++ x ++ v₂ ∈ L → u₁ ++ x ++ v₂ ∈ L

theorem IsStrictlyLocal.suffixSubstitutionClosed {L : Language α} {k : ℕ}
    (h : L.IsStrictlyLocal k) : L.SuffixSubstitutionClosed k := by
  obtain ⟨G, rfl⟩ := h
  intro u₁ v₁ u₂ v₂ x hx h₁ h₂ f hk hf
  have hb (u v : List α) : boundary k (u ++ x ++ v) = (List.replicate (k - 1) none ++ u.map some) ++
      x.map some ++ (v.map some ++ List.replicate (k - 1) none) := by
    simp [boundary, List.append_assoc]
  have hl : f.length ≤ (x.map some).length + 1 := by simp only [List.length_map]; omega
  rw [hb, List.infix_append_append_iff hl] at hf
  rcases hf with hf | hf
  · exact h₁ f hk (by rw [hb, List.infix_append_append_iff hl]; exact .inl hf)
  · exact h₂ f hk (by rw [hb, List.infix_append_append_iff hl]; exact .inr hf)

/-- A language closed under suffix substitution contains a word of at least `k - 1` symbols
once members show its first `k - 1` symbols as a prefix, each of its infixes of `k` symbols, and
its last `k - 1` symbols as a suffix: a member is marched along the word, its suffix exchanged at
each step. -/
theorem SuffixSubstitutionClosed.mem_of_exists_infix {L : Language α} {k : ℕ}
    (hL : L.SuffixSubstitutionClosed k) (hk : 2 ≤ k) {w : List α} (hw : k - 1 ≤ w.length)
    (hpre : ∃ v ∈ L, w.take (k - 1) <+: v)
    (hmid : ∀ s, s <:+: w → s.length = k → ∃ v ∈ L, s <:+: v)
    (hsuf : ∃ v ∈ L, w.rtake (k - 1) <:+ v) : w ∈ L := by
  have march (j : ℕ) (hj : k - 1 ≤ j) (hjw : j ≤ w.length) : ∃ y, w.take j ++ y ∈ L := by
    induction j, hj using Nat.le_induction with
    | base =>
      obtain ⟨v, hv, y, rfl⟩ := hpre
      exact ⟨y, hv⟩
    | succ j hj ih =>
      obtain ⟨y, hy⟩ := ih (by omega)
      have hjlt : j < w.length := by omega
      have hx : ((w.take j).drop (j - (k - 1))).length = k - 1 := by simp; omega
      have hinf : (w.take j).drop (j - (k - 1)) ++ [(w[j])] <:+: w := by
        rw [← List.drop_append_of_le_length (by simp; omega),
          ← List.take_succ_eq_append_getElem hjlt]
        exact (List.drop_suffix _ _).isInfix.trans (List.take_prefix _ _).isInfix
      obtain ⟨v, hv, u₂, v₂, rfl⟩ := hmid _ hinf (by simp; omega)
      refine ⟨v₂, ?_⟩
      have := hL ((w.take j).take (j - (k - 1))) y u₂ ([(w[j])] ++ v₂) _ hx
        (by rwa [List.take_append_drop]) (by simpa only [List.append_assoc] using hv)
      rw [List.take_append_drop] at this
      rwa [List.take_succ_eq_append_getElem hjlt, List.append_assoc]
  obtain ⟨y, hy⟩ := march w.length hw le_rfl
  rw [List.take_length] at hy
  have hx : (w.rtake (k - 1)).length = k - 1 := by simp; omega
  obtain ⟨v, hv, u₂, rfl⟩ := hsuf
  have := hL (w.rdrop (k - 1)) y u₂ [] _ hx (by rwa [List.rdrop_append_rtake])
    (by simpa using hv)
  simpa using this

theorem SuffixSubstitutionClosed.isStrictlyLocal {L : Language α} {k : ℕ} (hk : 2 ≤ k)
    (h : L.SuffixSubstitutionClosed k) : L.IsStrictlyLocal k := by
  refine isStrictlyLocal_iff_language_image.2 (le_antisymm (fun w hw ↦ ?_) ?_)
  swap
  · simp only [StrictlyLocalGrammar.language_eq_core]
    exact SetRel.image_core_gc.le_u_l (L : Set (List α))
  have hwin (f : Augmented α) (hf : f <:+: boundary k w) (hlen : f.length ≤ k) :
      ∃ z ∈ L, f <:+: boundary k z := by
    obtain ⟨g, hg, hgk, hfg⟩ :=
      List.exists_infix_length_eq hf hlen (by rw [length_boundary]; omega)
    obtain ⟨z, hz, hgz, -⟩ := hw g hgk hg
    exact ⟨z, hz, hfg.trans hgz⟩
  have htwo : boundary 2 w = none :: (w.map some ++ [none]) := by simp [boundary]
  rcases lt_or_ge w.length (k - 1) with hshort | hlong
  · rcases eq_or_ne w [] with rfl | hne
    · obtain ⟨z, hz, hfz⟩ := hwin (List.replicate k none)
        ⟨[], List.replicate (k - 2) none, by
          simp only [boundary, List.map_nil, List.append_nil, List.nil_append,
            ← List.replicate_add]
          congr 1
          omega⟩ (by simp)
      exact eq_nil_of_replicate_none_infix_boundary (by omega) hfz ▸ hz
    · obtain ⟨z, hz, hfz⟩ := hwin _ (boundary_two_infix_boundary hk w)
        (by simp [length_boundary]; omega)
      exact eq_of_boundary_two_infix_boundary hne hfz ▸ hz
  · have hne : w.take (k - 1) ≠ [] := fun h0 ↦ by
      have := congrArg List.length h0
      rw [List.length_take, List.length_nil] at this
      omega
    refine h.mem_of_exists_infix hk hlong ?_ (fun s hs hlen ↦ ?_) ?_
    · have hinf : none :: (w.take (k - 1)).map some <:+: boundary 2 w := by
        rw [htwo]
        exact (List.cons_prefix_cons.2 ⟨rfl, ((List.take_prefix _ w).map _).trans
          (List.prefix_append _ _)⟩).isInfix
      obtain ⟨z, hz, hfz⟩ := hwin _ (hinf.trans (boundary_two_infix_boundary hk w))
        (by simp; omega)
      exact ⟨z, hz, prefix_of_cons_none_infix_boundary hne hfz⟩
    · obtain ⟨z, hz, hfz⟩ := hwin (s.map some)
        ((hs.map _).trans (map_some_infix_boundary k w)) (by simp [hlen])
      exact ⟨z, hz, infix_of_map_some_infix_boundary hfz⟩
    · have hlen : (w.rtake (k - 1)).length = k - 1 := by simp; omega
      have hne' : w.rtake (k - 1) ≠ [] := fun h0 ↦ by
        rw [h0, List.length_nil] at hlen
        omega
      have hinf : (w.rtake (k - 1)).map some ++ [none] <:+: boundary 2 w := by
        obtain ⟨t, ht⟩ := (List.rtake_suffix w (k - 1)).map (some : α → Option α)
        exact ⟨none :: t, [], by rw [htwo, ← ht]; simp⟩
      obtain ⟨z, hz, hfz⟩ := hwin _ (hinf.trans (boundary_two_infix_boundary hk w))
        (by simp; omega)
      exact ⟨z, hz, suffix_of_concat_none_infix_boundary hne' hfz⟩

/-- For widths `k ≥ 2`, a language is strictly `k`-local if and only if it is closed under
suffix substitution at `k`. -/
theorem isStrictlyLocal_iff_suffixSubstitutionClosed {L : Language α} {k : ℕ}
    (hk : 2 ≤ k) : L.IsStrictlyLocal k ↔ L.SuffixSubstitutionClosed k :=
  ⟨IsStrictlyLocal.suffixSubstitutionClosed, fun hL ↦ hL.isStrictlyLocal hk⟩

/-- From width two up, a language is strictly `k`-local exactly when it is a strictly `k`-local
set of the word models of its padded words under successor. -/
theorem isStrictlyLocal_iff_wordModel {L : Language α} {k : ℕ} (hk : 2 ≤ k) :
    L.IsStrictlyLocal k ↔
      FirstOrder.Language.IsStrictlyLocal (wordLanguage (Option α) {.succ})
        (fun w : List α ↦ WordModel ({·}) (boundary k w)) k (L : Set (List α)) := by
  have hlen (w : List α) : k ≤ (boundary k w).length := by rw [length_boundary]; omega
  refine isStrictlyLocal_iff_language_image.trans
    (Iff.trans ⟨fun h w hw ↦ ?_, fun h ↦ ?_⟩ FirstOrder.Language.isStrictlyLocal_iff.symm)
  · have hw := (WordModel.factors_subset_iUnion₂_factors_iff_infix (b := boundary k)).1 hw
    rw [← h]
    exact fun f hf hfw ↦ (hw f hfw hf.le).imp fun z hz ↦ ⟨hz.1, hz.2, hf⟩
  · refine Set.Subset.antisymm (fun w hw ↦ h w
      ((WordModel.factors_subset_iUnion₂_factors_iff_infix (b := boundary k)).2 fun c hc hck ↦ ?_))
      fun w hw f hf hfw ↦ ⟨w, hw, hfw, hf⟩
    obtain ⟨d, hdw, hd, hcd⟩ := List.exists_infix_length_eq hc hck (hlen w)
    obtain ⟨z, hz, hdz, -⟩ := hw d hd hdw
    exact ⟨z, hz, hcd.trans hdz⟩

/-! ### Local testability

The factors of length `k` of a word padded with `k - 1` boundary markers on each side carry the
same information as its `k`-test vector: a factor that begins with a marker is a prefix of the
word, one that ends with a marker is a suffix, and one with markers at both ends is the whole
word. -/

section KTestVector

open List

variable {u v : List α} {k : ℕ}

private theorem setOf_infix_boundary_eq_of_kTestVector_eq
    (h : u.kTestVector k = v.kTestVector k) :
    {f | f <:+: boundary k u ∧ f.length = k} = {f | f <:+: boundary k v ∧ f.length = k} := by
  have hm : (u.map some).kTestVector k = (v.map some).kTestVector k := by
    rw [kTestVector_map, kTestVector_map, h]
  exact congrArg (·.2.1) (kTestVector_append_congr
    (kTestVector_append_congr (u := replicate (k - 1) none) rfl hm)
    (v := replicate (k - 1) none) rfl)

variable (h : {f | f <:+: boundary k u ∧ f.length = k} ⊆ {f | f <:+: boundary k v ∧ f.length = k})
include h

private theorem infix_of_setOf_infix_boundary_subset {f : List α} (hf : f <:+: u)
    (hk : f.length = k) : f <:+: v :=
  infix_of_map_some_infix_boundary
    (h ⟨(hf.map some).trans (map_some_infix_boundary k u), by simpa⟩).1

private theorem take_prefix_of_setOf_infix_boundary_subset (hu : k ≤ u.length + 1) :
    u.take (k - 1) <+: v := by
  obtain _ | _ | m := k
  · simp
  · simp
  have hne : u.take (m + 1) ≠ [] := by
    rw [ne_eq, take_eq_nil_iff]; rintro (h | rfl) <;> simp at h hu
  refine prefix_of_cons_none_infix_boundary (k := m + 2) hne (h ⟨?_, by simp; omega⟩).1
  refine ⟨replicate m none, (u.drop (m + 1)).map some ++ replicate (m + 1) none, ?_⟩
  conv_rhs => rw [boundary, ← take_append_drop (m + 1) u]
  simp [replicate_succ', append_assoc]
  rw [← append_assoc, take_append_drop]

private theorem eq_of_setOf_infix_boundary_subset (hu : u.length + 1 < k) : u = v := by
  rcases eq_or_ne u [] with rfl | hne
  · refine (eq_nil_of_replicate_none_infix_boundary (k := k) (by omega) (h ⟨?_, by simp⟩).1).symm
    exact ⟨[], replicate (k - 2) none, by simp [boundary]; omega⟩
  · obtain ⟨f, hf, hfk, hsf⟩ := exists_infix_length_eq (k := k)
      (boundary_two_infix_boundary (k := k) (by omega) u) (by rw [length_boundary]; omega)
      (by rw [length_boundary]; omega)
    exact eq_of_boundary_two_infix_boundary hne (hsf.trans (h ⟨hf, hfk⟩).1)

omit h

private theorem take_eq_take_of_setOf_infix_boundary_eq
    (h : {f | f <:+: boundary k u ∧ f.length = k} = {f | f <:+: boundary k v ∧ f.length = k}) :
    u.take (k - 1) = v.take (k - 1) := by
  rcases lt_or_ge (u.length + 1) k with hu | hu
  · rw [eq_of_setOf_infix_boundary_subset h.subset hu]
  rcases lt_or_ge (v.length + 1) k with hv | hv
  · rw [eq_of_setOf_infix_boundary_subset h.superset hv]
  · rw [prefix_iff_eq_take.1 (take_prefix_of_setOf_infix_boundary_subset h.subset hu),
      length_take, min_eq_left (by omega)]

/-- Two words have the same `k`-test vector exactly when their forms padded with `k - 1` boundary
markers have the same factors of length `k`. -/
theorem _root_.List.kTestVector_eq_iff_setOf_infix_boundary :
    u.kTestVector k = v.kTestVector k ↔
      {f | f <:+: boundary k u ∧ f.length = k} = {f | f <:+: boundary k v ∧ f.length = k} := by
  refine ⟨setOf_infix_boundary_eq_of_kTestVector_eq, fun h ↦ ?_⟩
  have hr : {f | f <:+: boundary k u.reverse ∧ f.length = k} =
      {f | f <:+: boundary k v.reverse ∧ f.length = k} := Set.ext fun f ↦ by
    have := Set.ext_iff.1 h f.reverse
    simp only [Set.mem_ofPred_eq, List.length_reverse] at this
    simp only [Set.mem_ofPred_eq, ← boundary_reverse]
    rwa [← reverse_infix, List.reverse_reverse, ← reverse_infix (l₂ := boundary k v),
      List.reverse_reverse] at this
  refine Prod.ext (take_eq_take_of_setOf_infix_boundary_eq h) (Prod.ext
    (Set.ext fun f ↦ and_congr_left fun hk ↦
      ⟨fun hf ↦ infix_of_setOf_infix_boundary_subset h.subset hf hk,
        fun hf ↦ infix_of_setOf_infix_boundary_subset h.superset hf hk⟩) ?_)
  have := take_eq_take_of_setOf_infix_boundary_eq hr
  rwa [← reverse_rtake, ← reverse_rtake, reverse_inj] at this

end KTestVector

/-- A language is locally `k`-testable exactly when membership of a word depends only on the
factors of length `k` of its form padded with `k - 1` boundary markers on each side. -/
theorem isLocallyTestable_iff_forall_setOf_infix_boundary {L : Language α} {k : ℕ} :
    L.IsLocallyTestable k ↔ ∀ ⦃a b : List α⦄,
      {f | f <:+: boundary k a ∧ f.length = k} = {f | f <:+: boundary k b ∧ f.length = k} →
        (a ∈ L ↔ b ∈ L) :=
  forall₂_congr fun _ _ ↦ imp_congr_left List.kTestVector_eq_iff_setOf_infix_boundary

/-- A strictly `k`-local language is locally `k`-testable, since membership asks only whether the
factors of the padded word are all permitted. -/
theorem IsStrictlyLocal.toIsLocallyTestable {L : Language α} {k : ℕ} (h : L.IsStrictlyLocal k) :
    L.IsLocallyTestable k := by
  obtain ⟨G, rfl⟩ := h
  refine isLocallyTestable_iff_forall_setOf_infix_boundary.2 fun a b e ↦ ?_
  simp only [StrictlyLocalGrammar.mem_language]
  refine forall_congr' fun f ↦ ?_
  have := Set.ext_iff.1 e f
  simp only [Set.mem_ofPred_eq] at this
  tauto

/-- The strictly `k`-local languages are those cut out by a set of permitted factors of the padded
word. -/
theorem setOf_isStrictlyLocal (k : ℕ) : {L : Language α | L.IsStrictlyLocal k} =
    Set.range fun G ↦ {w : List α | {f | f <:+: boundary k w ∧ f.length = k} ⊆ G} :=
  Set.ext fun _ ↦ exists_congr fun G ↦ by rw [StrictlyLocalGrammar.language_eq_core]; rfl

/-- The locally `k`-testable languages are those generated from the strictly `k`-local ones by
complements and arbitrary unions. -/
theorem isLocallyTestable_iff_generateCompleteBoolean {L : Language α} {k : ℕ} :
    L.IsLocallyTestable k ↔ GenerateCompleteBoolean {M : Language α | M.IsStrictlyLocal k} L := by
  rw [setOf_isStrictlyLocal, isLocallyTestable_iff_forall_setOf_infix_boundary]
  exact generateCompleteBoolean_range_setOf_subset_iff.symm

/-- Over a finite alphabet the locally `k`-testable languages are the Boolean combinations of the
strictly `k`-local ones. -/
theorem isLocallyTestable_iff_mem_closure [Finite α] {L : Language α} {k : ℕ} :
    L.IsLocallyTestable k ↔
      L ∈ BooleanSubalgebra.closure {M : Language α | M.IsStrictlyLocal k} := by
  rw [setOf_isStrictlyLocal, isLocallyTestable_iff_forall_setOf_infix_boundary]
  refine (mem_closure_range_setOf_subset_iff ?_).symm
  exact (List.finite_length_eq (Option α) k).finite_subsets.subset <|
    Set.range_subset_iff.2 fun w _ hf ↦ hf.2

/-- Over a finite alphabet strictly local languages are star-free. -/
theorem IsStrictlyLocal.isStarFree [Finite α] {L : Language α} {k : ℕ}
    (h : L.IsStrictlyLocal k) : L.IsStarFree :=
  h.toIsLocallyTestable.isStarFree

end Language
