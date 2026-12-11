/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.ShuffleIdeal
public import Linglib.Core.Relation.SetRel
public import Linglib.Phonology.Subregular.ModelTheory.Local
public import Linglib.Phonology.Subregular.ModelTheory.WordModel.Factor

/-!
# Strictly piecewise languages (SP_k)

A language `L` is **strictly `k`-piecewise** when membership is determined by which
*subsequences* (scattered, non-contiguous selections) of length at most `k` the input
contains. Where SL_k constrains adjacent material via contiguous
factors, SP_k constrains long-distance co-occurrence — the subregular class of
unbounded-distance phonotactics. The class is the program's vocabulary for the sublist-closed
languages of `Linglib.Core.Computability.ShuffleIdeal`: a language is SP at *some* width iff
it is sublist-closed. The language of a grammar is the core of the relation between a word and
its short subsequences (`StrictlyPiecewiseGrammar.language_eq_core`), so a language is strictly
`k`-piecewise exactly when the short subsequences of its members regenerate it.

## Main definitions

* `StrictlyPiecewiseGrammar α`: a set of permitted subsequences; the width `k` is supplied to
  `language`, not baked into the carrier.
* `StrictlyPiecewiseGrammar.language k`: the `Language α` it generates: every subsequence of `w`
  of length at most `k` must be permitted.
* `Language.IsStrictlyPiecewise L k`: some grammar generates `L` at width `k`;
  `isStrictlyPiecewise_iff_language_self` recovers the fixed point, `L` as its own grammar.

## Main results

* `StrictlyPiecewiseGrammar.language_eq_core`: the language is `SetRel.core` of the
  subsequence relation.
* `Language.isStrictlyPiecewise_iff_language_image`: the canonical grammar, the short
  subsequences of the members, regenerates every strictly piecewise language.
* `Language.isStrictlyPiecewise_iff_wordModel`: strict `k`-piecewiseness of a language is strict
  `k`-locality of the set of word models of its words under precedence.
* `Language.IsStrictlyPiecewise.isSublistClosed`: SP languages are sublist-closed.
* `Language.IsStrictlyPiecewise.preimage_map`: SP languages are closed under inverse images of
  letter-to-letter maps.
* `Language.IsStrictlyPiecewise.mono`: `SP_k ⊆ SP_k'` for `k ≤ k'`.
* `Language.IsStrictlyPiecewise.toIsPiecewiseTestable`: `SP_k ⊆ PT_k`.
* `Language.IsStrictlyPiecewise.isStarFree`: `SP_k ⊆ SF` over a finite alphabet.
* `Language.isStrictlyPiecewise_compl_shuffleIdeal`: shuffle-ideal complements are SP.
* `Language.exists_isStrictlyPiecewise_iff_isSublistClosed`: SP at some width is exactly
  sublist-closure.

## Implementation notes

`List.Sublist` (`<+`) is mathlib's non-contiguous "is a subsequence of", exactly the SP
primitive. Unlike SL no boundary augmentation is needed, since subsequences are blind to
position; the "≤ k" (rather than "exactly k") bound is instead what keeps words shorter than
`k` distinguishable, matching `subseqSet`.

## References

* [rogers-heinz-et-al-2010]
-/

@[expose] public section

open List

/-- A **strictly-piecewise grammar** over `α` is a set of *permitted* subsequences. Unlike SL
grammars it uses no boundary alphabet, since subsequences are insensitive to position. The width
`k` is an argument of `language`. -/
abbrev StrictlyPiecewiseGrammar (α : Type*) := Set (List α)

namespace StrictlyPiecewiseGrammar

variable {α : Type*}

/-- The language generated at width `k` consists of the strings whose every subsequence of
length at most `k` is permitted. -/
def language (k : ℕ) (G : StrictlyPiecewiseGrammar α) : Language α :=
  {w | ∀ s, s.length ≤ k → s <+ w → s ∈ G}

@[simp] lemma mem_language (k : ℕ) (G : StrictlyPiecewiseGrammar α) (w : List α) :
    w ∈ G.language k ↔ ∀ s, s.length ≤ k → s <+ w → s ∈ G :=
  Iff.rfl

theorem isSublistClosed_language (k : ℕ) (G : StrictlyPiecewiseGrammar α) :
    (G.language k).IsSublistClosed :=
  fun _ _ hvw hw s hlen hs ↦ hw s hlen (hs.trans hvw)

/-- The language at width `k` is the core of the relation taking a word to its subsequences of
length at most `k`. -/
theorem language_eq_core (k : ℕ) (G : StrictlyPiecewiseGrammar α) :
    G.language k = (SetRel.cgraph (subseqSet k)).core G :=
  Set.ext fun _ ↦ ⟨fun h _ hs ↦ h _ hs.2 hs.1, fun h _ hl hs ↦ h ⟨hs, hl⟩⟩

theorem language_inter (k : ℕ) (G₁ G₂ : StrictlyPiecewiseGrammar α) :
    (G₁ ∩ G₂).language k = G₁.language k ⊓ G₂.language k := by
  simp only [language_eq_core]
  exact SetRel.core_inter _ _ _

theorem language_mono (k : ℕ) :
    Monotone (language k : StrictlyPiecewiseGrammar α → Language α) :=
  fun G₁ G₂ h ↦ by
    simp only [language_eq_core]
    exact SetRel.core_subset_core h

theorem language_preimage_map {β : Type*} (k : ℕ) (G : StrictlyPiecewiseGrammar α) (f : β → α) :
    language k (List.map f ⁻¹' G) = List.map f ⁻¹' G.language k := by
  ext w
  show _ ↔ w.map f ∈ G.language k
  simp only [mem_language, Set.mem_preimage, List.sublist_map_iff]
  refine ⟨fun h t ht ⟨s, hs, e⟩ ↦ e ▸ h s (by simpa [e] using ht) hs,
    fun h s hs hsw ↦ h _ (by simpa using hs) ⟨s, hsw, rfl⟩⟩

theorem language_preimage_filter (k : ℕ) (G : StrictlyPiecewiseGrammar α) (p : α → Prop)
    [DecidablePred p] :
    language k {s | s.filter p ∈ G} = {w | w.filter p ∈ G.language k} := by
  refine Set.ext fun w ↦ ⟨fun h s hs hsw ↦ ?_,
    fun h s hs hsw ↦ h _ ((List.length_filter_le _ _).trans hs) (hsw.filter _)⟩
  have : s.filter p ∈ G := h s hs (hsw.trans List.filter_sublist)
  rwa [List.filter_eq_self.2 fun a ha ↦ (List.mem_filter.1 (hsw.subset ha)).2] at this

theorem mem_language_iff_forall_mem_sublistsLen (k : ℕ) (G : StrictlyPiecewiseGrammar α)
    (w : List α) :
    w ∈ G.language k ↔ ∀ j ≤ k, ∀ s ∈ w.sublistsLen j, s ∈ G := by
  refine ⟨fun h j hj s hs ↦ ?_, fun h s hlen hs ↦ h s.length hlen s ?_⟩
  · obtain ⟨hsub, rfl⟩ := List.mem_sublistsLen.mp hs
    exact h s hj hsub
  · exact List.mem_sublistsLen.mpr ⟨hs, rfl⟩

instance decidableMemLanguage (k : ℕ) (G : StrictlyPiecewiseGrammar α)
    [DecidablePred (· ∈ G)] (w : List α) : Decidable (w ∈ G.language k) :=
  decidable_of_iff' _ (mem_language_iff_forall_mem_sublistsLen k G w)

end StrictlyPiecewiseGrammar

namespace Language

variable {α : Type*} {L : Language α} {k : ℕ}

/-- A language `L` is **strictly `k`-piecewise** iff some `StrictlyPiecewiseGrammar α` generates
it at width `k`. -/
def IsStrictlyPiecewise (L : Language α) (k : ℕ) : Prop :=
  ∃ G : StrictlyPiecewiseGrammar α, G.language k = L

/-- A language is strictly `k`-piecewise iff its canonical grammar, the subsequences of length at
most `k` of its members, generates it. -/
theorem isStrictlyPiecewise_iff_language_image :
    L.IsStrictlyPiecewise k ↔
      StrictlyPiecewiseGrammar.language k {s | ∃ w ∈ L, s ∈ subseqSet k w} = L := by
  refine ⟨?_, fun h ↦ ⟨_, h⟩⟩
  rintro ⟨G, rfl⟩
  simp only [StrictlyPiecewiseGrammar.language_eq_core]
  exact SetRel.image_core_gc.u_l_u_eq_u G

/-- A language is strictly `k`-piecewise iff it is its own grammar. -/
theorem isStrictlyPiecewise_iff_language_self :
    L.IsStrictlyPiecewise k ↔ StrictlyPiecewiseGrammar.language k L = L := by
  refine ⟨?_, fun h ↦ ⟨L, h⟩⟩
  rintro ⟨G, rfl⟩
  exact le_antisymm (fun w hw s hlen hs ↦ hw s hlen hs s hlen (Sublist.refl s))
    fun w hw s hlen hs ↦ G.isSublistClosed_language k hs hw

/-- A language is strictly `k`-piecewise exactly when it is a strictly `k`-local set of the word
models of its words under precedence. -/
theorem isStrictlyPiecewise_iff_wordModel :
    L.IsStrictlyPiecewise k ↔
      FirstOrder.Language.IsStrictlyLocal (Subregular.wordLanguage α {.prec})
        (fun w : List α ↦ Subregular.WordModel ({·}) w) k (L : Set (List α)) := by
  refine isStrictlyPiecewise_iff_language_image.trans
    (Iff.trans ⟨fun h w hw ↦ ?_, fun h ↦ ?_⟩ FirstOrder.Language.isStrictlyLocal_iff.symm)
  · have hw := (Subregular.WordModel.factors_subset_iUnion₂_factors_iff_sublist (b := id)).1 hw
    rw [← h]
    exact fun s hs hsw ↦ (hw s hsw hs).imp fun z hz ↦ ⟨hz.1, hz.2, hs⟩
  · exact Set.Subset.antisymm (fun w hw ↦ h w
      ((Subregular.WordModel.factors_subset_iUnion₂_factors_iff_sublist (b := id)).2
        fun c hc hck ↦ (hw c hck hc).imp fun z hz ↦ ⟨hz.1, hz.2.1⟩))
      fun w hw s hs hsw ↦ ⟨w, hw, hsw, hs⟩

theorem IsStrictlyPiecewise.language_self (h : L.IsStrictlyPiecewise k) :
    StrictlyPiecewiseGrammar.language k L = L :=
  isStrictlyPiecewise_iff_language_self.1 h

/-- Strictly piecewise languages are closed under inverse images of letter-to-letter maps. -/
theorem IsStrictlyPiecewise.preimage_map {β : Type*} (h : L.IsStrictlyPiecewise k) (f : β → α) :
    IsStrictlyPiecewise (List.map f ⁻¹' L) k := by
  obtain ⟨G, rfl⟩ := h
  exact ⟨_, StrictlyPiecewiseGrammar.language_preimage_map k G f⟩

/-- Strictly piecewise languages are closed under preimage by erasure, since a subsequence of
what is left of a word is a subsequence of the word. -/
theorem IsStrictlyPiecewise.preimage_filter (h : L.IsStrictlyPiecewise k) (p : α → Prop)
    [DecidablePred p] : IsStrictlyPiecewise {w | w.filter p ∈ L} k := by
  obtain ⟨G, rfl⟩ := h
  exact ⟨_, StrictlyPiecewiseGrammar.language_preimage_filter k G p⟩

/-- SP languages are sublist-closed. -/
theorem IsStrictlyPiecewise.isSublistClosed (h : L.IsStrictlyPiecewise k) : L.IsSublistClosed := by
  obtain ⟨G, rfl⟩ := h
  exact G.isSublistClosed_language k

theorem IsStrictlyPiecewise.nil_mem (h : L.IsStrictlyPiecewise k) {w : List α}
    (hw : w ∈ L) : [] ∈ L :=
  h.isSublistClosed (nil_sublist w) hw

/-- The complement of a shuffle ideal is strictly `k`-piecewise as soon as the forbidden pattern
fits in the window. -/
theorem isStrictlyPiecewise_compl_shuffleIdeal {p : List α} (hp : p.length ≤ k) :
    (shuffleIdeal p)ᶜ.IsStrictlyPiecewise k :=
  ⟨(shuffleIdeal p)ᶜ, le_antisymm (fun _ hw hpw ↦ hw p hp hpw (Sublist.refl p))
    fun _ hw _ _ hs hps ↦ hw (hps.trans hs)⟩

/-- Widening the window loses nothing, `SP_k ⊆ SP_k'` for `k ≤ k'`. -/
theorem IsStrictlyPiecewise.mono {k' : ℕ} (h : L.IsStrictlyPiecewise k) (hk : k ≤ k') :
    L.IsStrictlyPiecewise k' :=
  ⟨L, le_antisymm (fun _ hw ↦ h.language_self ▸ fun s hs ↦ hw s (hs.trans hk)) fun _ hw _ _ hs ↦
    h.isSublistClosed hs hw⟩

/-- The strictly-piecewise test, that every subsequence of length at most `k` is permitted,
depends only on `subseqSet k`, so `SP_k ⊆ PT_k`. -/
theorem IsStrictlyPiecewise.toIsPiecewiseTestable (h : L.IsStrictlyPiecewise k) :
    L.IsPiecewiseTestable k := by
  obtain ⟨G, rfl⟩ := h
  refine fun w₁ w₂ heq ↦ ⟨fun hw s hlen hs ↦ ?_, fun hw s hlen hs ↦ ?_⟩
  · exact hw s hlen ((subseqSet_eq_iff heq hlen).mpr hs)
  · exact hw s hlen ((subseqSet_eq_iff heq hlen).mp hs)

/-- Over a finite alphabet strictly piecewise languages are star-free. -/
theorem IsStrictlyPiecewise.isStarFree [Finite α] (h : L.IsStrictlyPiecewise k) : L.IsStarFree :=
  h.toIsPiecewiseTestable.isStarFree

/-- A language is strictly piecewise at some width iff it is sublist-closed
[rogers-heinz-et-al-2010]. Backwards, `L` is its own grammar at the width bounding the
finite forbidden basis, so that any word outside `L` is already refuted by a basis word it
contains. -/
theorem exists_isStrictlyPiecewise_iff_isSublistClosed [Finite α] :
    (∃ k, L.IsStrictlyPiecewise k) ↔ L.IsSublistClosed := by
  refine ⟨fun ⟨_, hk⟩ ↦ hk.isSublistClosed, fun hL ↦ ?_⟩
  obtain ⟨F, hF⟩ := hL.exists_finset_compl_eq_biSup_shuffleIdeal
  have hFmem (w : List α) : w ∈ Lᶜ ↔ ∃ m ∈ F, m <+ w := by rw [hF]; simp [mem_iSup]
  refine ⟨F.sup length, L,
    le_antisymm (fun w h ↦ by_contra fun hwL ↦ ?_) fun _ hw _ _ hs ↦ hL hs hw⟩
  obtain ⟨m, hm, hmw⟩ := (hFmem w).mp hwL
  exact (hFmem m).mpr ⟨m, hm, .refl m⟩ (h m (F.le_sup hm) hmw)

end Language
