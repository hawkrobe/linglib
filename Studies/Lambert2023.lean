/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Subregular.Stringset.ForbiddenPairs
public import Linglib.Phonology.Subregular.Stringset.StrictlyPiecewise
public import Linglib.Core.Computability.ShuffleIdeal
public import Mathlib.Computability.DFA
public import Mathlib.Tactic.DeriveFintype

/-!
# Lambert (2023): Relativized adjacency

A symbol is salient for a stringset when it is not freely insertable and deletable. A stringset
is tier-based strictly local when some tier $T$ holds its salient symbols and suffixes cross over
middles with one projection to $T$. A stringset is refuted by finding salient symbols and words
over them that violate the crossover. We do this for the constraint against `a … b … a`,
which is strictly piecewise and is not tier-based strictly local at any width.

Relativizing the strictly piecewise stringsets gives the same class at every width, since a
subsequence of a projection is a subsequence of the word.

A stringset and its complement have the same salient symbols, but the tier-based strictly local
stringsets on one tier are closed under neither union nor complement. On the tier `{a, b}`, the
union of the stringsets with no `a b` and with no `b a` is not tier-based strictly local, and
neither is the complement of the first.

On a canonical automaton the symbols that are not salient are those on which every state loops,
$∁T = ⋂_q \{σ : δ_σ(q) = q\}$. We check that the automaton of Figure 3 is canonical and read off
that `d` is its one symbol that is not salient. Its stringset is tier-based strictly 2-local on the
tier `{a, b, c}`, which is the least tier of any grammar for it, and it is not strictly local.

In the syntactic monoid of a star-free stringset a product is the identity only when both
factors are, so the classes of the nonempty words over the salient symbols are exactly the
elements other than the identity.

## Implementation notes

A canonical automaton is minimal with its nonaccepting sink removed. `fig3DFA` restores the sink
so that its transition function is total; the sink loops on every symbol, so the symbols that
loop on every state are the same with and without it. Minimality is stated as its two halves,
that every state is reached by some word and that distinct states accept distinct stringsets.
The figure's stringset is shown tier-based strictly local through the closure properties and not
by a grammar.

## References

* [lambert-2023]
* [rogers-heinz-et-al-2010]
-/

@[expose] public section

namespace Lambert2023

open Language
open scoped List

/-- The symbols of Lambert's examples. -/
inductive Sym
  | a | b | c | d
  deriving DecidableEq, Fintype

/-! ## A precedence constraint -/

/-- The words with no subsequence `a … b … a`: sequential but not necessarily adjacent
occurrences of `a`, `b` and `a` are banned. -/
def abaFree : Language Sym := (shuffleIdeal [.a, .b, .a])ᶜ

@[simp] theorem mem_abaFree {w : List Sym} : w ∈ abaFree ↔ ¬ [.a, .b, .a] <+ w := Iff.rfl

instance : DecidablePred (· ∈ abaFree) := fun _ ↦ decidable_of_iff _ mem_abaFree.symm

theorem abaFree_isStrictlyPiecewise : abaFree.IsStrictlyPiecewise 3 :=
  isStrictlyPiecewise_compl_shuffleIdeal le_rfl

/-- The constraint against `a … b … a` is not tier-based strictly local at any width: `b` is not
freely insertable, so it lies on every tier, and suffix substitution across a middle of `b`s
carries `a b⋯b b` and `b b⋯b a` to `a b⋯b a`. -/
-- The middle has `k + 1` symbols where the paper's has `k - 1`, to cover widths 0 and 1.
theorem abaFree_not_isTierStrictlyLocal (k : ℕ) : ¬ abaFree.IsTierStrictlyLocal k := fun h ↦ by
  obtain ⟨T, _, hinv, hL⟩ := h.exists_tier
  have hb : T .b := hinv .b (isSalient_iff.2 ⟨[.a], [.a], by decide⟩)
  have hx : (List.replicate (k + 1) Sym.b).filter T = List.replicate (k + 1) .b := by simp [hb]
  have hmem (u v : List Sym) (huv : u.count .a + v.count .a ≤ 1) :
      u ++ List.replicate (k + 1) .b ++ v ∈ abaFree := fun hs ↦ by
    have := hs.count_le .a
    simp [List.count_replicate] at this
    omega
  exact mem_abaFree.1 (hL [.a] (List.replicate (k + 1) .b) [.b] [.b] (List.replicate (k + 1) .b)
    [.a] rfl (by rw [hx, List.length_replicate]; omega) (hmem _ _ (by decide))
    (hmem _ _ (by decide))) (by simp [List.replicate_succ])

/-! ## Piecewise relativization -/

-- Reading on a tier commutes with generating from permitted subsequences.
theorem language_onTier {α : Type*} (T : α → Prop) [DecidablePred T] (k : ℕ)
    (G : StrictlyPiecewiseGrammar α) :
    StrictlyPiecewiseGrammar.language k (onTier T G) = onTier T (G.language k) := by
  ext w
  simp only [StrictlyPiecewiseGrammar.mem_language, mem_onTier]
  refine ⟨fun h s hs hsw ↦ ?_,
    fun h s hs hsw ↦ h _ ((List.length_filter_le _ _).trans hs) (hsw.filter _)⟩
  have : s.filter T ∈ G := h s hs (hsw.trans List.filter_sublist)
  rwa [List.filter_eq_self.2 fun a ha ↦ (List.mem_filter.1 (hsw.subset ha)).2] at this

/-- §3.5: relativizing the strictly piecewise stringsets adds nothing, since a strictly piecewise
stringset read on a tier is generated by its grammar read on the tier. -/
theorem tierBased_isStrictlyPiecewise {α : Type*} (k : ℕ) :
    tierBased {L : Language α | L.IsStrictlyPiecewise k} = {L | L.IsStrictlyPiecewise k} := by
  refine Set.Subset.antisymm ?_ subset_tierBased
  rintro _ ⟨T, _, _, ⟨G, rfl⟩, rfl⟩
  exact ⟨_, language_onTier T k G⟩

/-! ## Unions and complements -/

/-- The words whose projection to `{a, b}` has no factor `x y`. -/
def noFactor (x y : Sym) : Language Sym :=
  (TierStrictlyLocalGrammar.ofForbiddenPairs (fun u v ↦ u = x ∧ v = y)
    (fun s ↦ s = .a ∨ s = .b)).language 2

instance (x y : Sym) : DecidablePred (· ∈ noFactor x y) := fun _ ↦
  TierStrictlyLocalGrammar.decidableMemOfForbiddenPairsLanguage _ _

theorem noFactor_isTierStrictlyLocal (x y : Sym) : (noFactor x y).IsTierStrictlyLocal 2 :=
  ⟨_, rfl⟩

private theorem isChain_append_replicate_append {α : Type*} {R : α → α → Prop} {c : α}
    (hc : R c c) (u v : List α) (n : ℕ) :
    (u ++ List.replicate (n + 1) c ++ v).IsChain R ↔ (u ++ [c]).IsChain R ∧ (c :: v).IsChain R := by
  rw [List.replicate_succ, List.append_assoc, List.cons_append, List.isChain_split]
  refine and_congr_right fun _ ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, List.isChain_cons_cons, ih]; simp [hc]

-- A run of one tier symbol that may follow itself splits a word into two tests.
private theorem mem_noFactor_append_replicate {x y z : Sym} (hz : z = .a ∨ z = .b)
    (hxy : ¬ (z = x ∧ z = y)) (u v : List Sym) (n : ℕ) :
    u ++ List.replicate (n + 1) z ++ v ∈ noFactor x y ↔
      u ++ [z] ∈ noFactor x y ∧ z :: v ∈ noFactor x y := by
  simp only [noFactor, TierStrictlyLocalGrammar.mem_ofForbiddenPairs_language_iff,
    List.filter_append, List.filter_replicate, List.filter_cons, List.filter_nil, hz,
    decide_true, ite_true]
  exact isChain_append_replicate_append hxy _ _ n

-- §5.3: the union of two stringsets on the tier `{a, b}`, with words `a b b⋯b` and `b⋯b b a`.
theorem noFactor_sup_not_isTierStrictlyLocal (k : ℕ) :
    ¬ (noFactor .a .b + noFactor .b .a).IsTierStrictlyLocal k := fun h ↦ by
  obtain ⟨T, _, hinv, hL⟩ := h.exists_tier
  have hb : T .b := hinv .b <| isSalient_iff.2 ⟨[.a], [.a], by simp only [mem_add]; decide⟩
  have hx : (List.replicate (k + 1) Sym.b).filter T = List.replicate (k + 1) .b := by simp [hb]
  have hmem {x y : Sym} (hxy : ¬ (Sym.b = x ∧ Sym.b = y)) (u v : List Sym) :=
    mem_noFactor_append_replicate (z := .b) (.inr rfl) hxy u v k
  rcases (mem_add _ _ _).1 <| hL [.a, .b] (List.replicate (k + 1) .b) [] []
    (List.replicate (k + 1) .b) [.b, .a] rfl (by rw [hx, List.length_replicate]; omega)
    (.inr ((hmem (by decide) _ _).2 (by decide)))
    (.inl ((hmem (by decide) _ _).2 (by decide)) : _ ∈ noFactor .a .b + noFactor .b .a) with h | h
  exacts [(hmem (by decide) _ _).not.2 (by decide) h, (hmem (by decide) _ _).not.2 (by decide) h]

-- §5.3: the complement of a stringset on the tier `{a, b}`, with words `a⋯a a b` and `a b a⋯a`.
theorem noFactor_compl_not_isTierStrictlyLocal (k : ℕ) :
    ¬ (noFactor .a .b)ᶜ.IsTierStrictlyLocal k := fun h ↦ by
  obtain ⟨T, _, hinv, hL⟩ := h.exists_tier
  have ha : T .a := hinv .a <| isSalient_compl.2 <| isSalient_iff.2 ⟨[], [.b], by decide⟩
  have hx : (List.replicate (k + 1) Sym.a).filter T = List.replicate (k + 1) .a := by simp [ha]
  have hmem (u v : List Sym) :=
    mem_noFactor_append_replicate (x := .a) (y := .b) (z := .a) (.inl rfl) (by decide) u v k
  exact hL [] (List.replicate (k + 1) .a) [.a, .b] [.a, .b] (List.replicate (k + 1) .a) [] rfl
    (by rw [hx, List.length_replicate]; omega) ((hmem _ _).not.2 (by decide))
    ((hmem _ _).not.2 (by decide)) ((hmem _ _).2 (by decide))

/-! ## Salience on an automaton -/

/-- The states of Figure 3, with the nonaccepting sink that its canonical automaton leaves out. -/
inductive State
  | one | two | three | sink
  deriving DecidableEq, Fintype

/-- The automaton of Figure 3. From state 2, the start, `a` leads to state 1 and `b` to state 3,
`c` leads back to state 2, `d` loops on every state, and `b` after state 1 or `a` after state 3
falls into the sink. -/
def fig3DFA : DFA Sym State where
  step
    | .one, .a | .two, .a => .one
    | .two, .b | .three, .b => .three
    | .one, .c | .two, .c | .three, .c => .two
    | s, .d => s
    | _, _ => .sink
  start := .two
  accept := {s | s ≠ .sink}

/-- The stringset of Figure 3. -/
def fig3 : Language Sym := fig3DFA.accepts

theorem mem_fig3 {w : List Sym} : w ∈ fig3 ↔ fig3DFA.eval w ≠ .sink := Iff.rfl

instance : DecidablePred (· ∈ fig3) := fun _ ↦ decidable_of_iff _ mem_fig3.symm

-- Every state of Figure 3 is reached from the start.
theorem fig3DFA_eval_surjective : Function.Surjective fig3DFA.eval
  | .one => ⟨[.a], rfl⟩
  | .two => ⟨[], rfl⟩
  | .three => ⟨[.b], rfl⟩
  | .sink => ⟨[.a, .b], rfl⟩

-- Distinct states of Figure 3 are told apart by the empty word, `a` or `b`.
theorem fig3DFA_acceptsFrom_injective : Function.Injective fig3DFA.acceptsFrom := fun s t h ↦ by
  by_contra hst
  have key : ∀ s t, s ≠ t → ∃ w ∈ [[], [Sym.a], [.b]],
      ¬ (fig3DFA.evalFrom s w ≠ .sink ↔ fig3DFA.evalFrom t w ≠ .sink) := by decide
  obtain ⟨w, -, hw⟩ := key s t hst
  exact hw (Set.ext_iff.1 h w)

-- §4.1, `∁T = {d}`: the symbols on which every state loops.
theorem fig3_step_eq_self_iff {x : Sym} : (∀ q, fig3DFA.step q x = q) ↔ x = .d := by
  cases x <;> decide

/-- §4.1: the salient symbols of Figure 3 are `a`, `b` and `c`, since the automaton is canonical
and `d` is the one symbol on which every state loops. -/
theorem fig3_isSalient_iff {x : Sym} : fig3.IsSalient x ↔ x ≠ .d :=
  ((syntacticClass_accepts_eq_one_iff (w := [x]) fig3DFA_eval_surjective
    fig3DFA_acceptsFrom_injective).trans fig3_step_eq_self_iff).not

private theorem evalFrom_sink (v : List Sym) : fig3DFA.evalFrom .sink v = .sink := by
  induction v with
  | nil => rfl
  | cons x v ih => cases x <;> exact ih

-- After a word whose projection to `{a, b, c}` ends in `t`, the automaton is where `t` leads
-- from state 2, unless it is in the sink.
private theorem evalFrom_eq_of_getLast? (q : State) {x : List Sym} {t : Sym}
    (ht : (x.filter (· ≠ .d)).getLast? = some t) :
    fig3DFA.evalFrom q x = .sink ∨ fig3DFA.evalFrom q x = fig3DFA.step .two t := by
  induction x using List.reverseRecOn generalizing t with
  | nil => simp at ht
  | append_singleton x y ih =>
    rw [DFA.evalFrom_append_singleton]
    by_cases hy : y = .d
    · subst hy
      rw [fig3_step_eq_self_iff.2 rfl]
      exact ih (by simpa [List.filter_append] using ht)
    · obtain rfl : y = t := by simpa [List.filter_append, hy] using ht
      have key : ∀ s y, y ≠ Sym.d →
          fig3DFA.step s y = .sink ∨ fig3DFA.step s y = fig3DFA.step .two y := by decide
      exact key _ _ hy

theorem fig3_preprojectiveSuffixSubstitutionClosed :
    fig3.PreprojectiveSuffixSubstitutionClosed (· ≠ .d) 2 := by
  intro u₁ x₁ v₁ u₂ x₂ v₂ hx hlen h₁ h₂
  beta_reduce at hx hlen
  obtain ⟨t, ht⟩ : ∃ t, (x₁.filter (· ≠ .d)).getLast? = some t := by
    rw [← Option.isSome_iff_exists, List.getLast?_isSome]
    exact List.ne_nil_of_length_pos (by omega)
  have hmem (u x v : List Sym) :
      u ++ x ++ v ∈ fig3 ↔ fig3DFA.evalFrom (fig3DFA.eval (u ++ x)) v ≠ .sink := by
    rw [mem_fig3, DFA.eval, fig3DFA.evalFrom_of_append _ (u ++ x) v]
  have hstate (u x v : List Sym) (hxt : (x.filter (· ≠ .d)).getLast? = some t)
      (h : u ++ x ++ v ∈ fig3) : fig3DFA.eval (u ++ x) = fig3DFA.step .two t := by
    have he : fig3DFA.eval (u ++ x) = fig3DFA.evalFrom (fig3DFA.eval u) x :=
      fig3DFA.evalFrom_of_append _ _ _
    rcases evalFrom_eq_of_getLast? (fig3DFA.eval u) hxt with hs | hs
    · exact absurd (by rw [he, hs, evalFrom_sink]) ((hmem u x v).1 h)
    · rw [he, hs]
  rw [hmem, hstate u₁ x₁ v₁ ht h₁, ← hstate u₂ x₂ v₂ (hx ▸ ht) h₂]
  exact (hmem u₂ x₂ v₂).1 h₂

-- Off the tier `{a, b, c}` only `d` remains, and the state after a middle with a tier symbol
-- depends only on its last one, so suffixes cross over such middles.
theorem fig3_isTierStrictlyLocal : fig3.IsTierStrictlyLocal 2 :=
  (isTierStrictlyLocal_iff_exists_tier le_rfl).2
    ⟨(· ≠ .d), inferInstance, fun _ ↦ fig3_isSalient_iff.1,
      fig3_preprojectiveSuffixSubstitutionClosed⟩

/-- The salient symbols of Figure 3 are its least tier: its stringset is generated at width 2 on
the tier `{a, b, c}`, and every grammar that generates it, at any width, has `a`, `b` and `c` on
its tier. -/
theorem fig3_least_tier :
    (∃ G : TierStrictlyLocalGrammar Sym, G.language 2 = fig3 ∧ ∀ x, G.tier x ↔ x ≠ .d) ∧
      ∀ k (G : TierStrictlyLocalGrammar Sym), G.language k = fig3 → ∀ x ≠ .d, G.tier x := by
  refine ⟨?_, fun k G hG x hx ↦ G.tier_of_isSalient (hG ▸ fig3_isSalient_iff.2 hx)⟩
  obtain ⟨G, hG, htier⟩ := fig3_isTierStrictlyLocal.exists_salient_tier
  exact ⟨G, hG, fun x ↦ (htier x).trans fig3_isSalient_iff⟩

-- Figure 4: a run of `d`s of any length separates `a` from `b`, so suffix substitution carries
-- `a d⋯d a` and `b d⋯d b` to `a d⋯d b`.
theorem fig3_not_isStrictlyLocal (k : ℕ) : ¬ fig3.IsStrictlyLocal k := fun h ↦ by
  have hd (q : State) (n : ℕ) : fig3DFA.evalFrom q (List.replicate n .d) = q := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ', DFA.evalFrom_append_singleton, ih, fig3_step_eq_self_iff.2 rfl]
  have hmem (x y : Sym) : [x] ++ List.replicate (k - 1) .d ++ [y] ∈ fig3 ↔
      fig3DFA.step (fig3DFA.step .two x) y ≠ .sink := by
    rw [mem_fig3, DFA.eval, DFA.evalFrom_append_singleton, DFA.evalFrom_of_append, hd]
    rfl
  exact (hmem .a .b).1 (h.suffixSubstitutionClosed [.a] [.a] [.b] [.b] _ (by simp)
    ((hmem _ _).2 (by decide)) ((hmem _ _).2 (by decide))) rfl

/-! ## The projected subsemigroup -/

/-- Theorem 4: the projected subsemigroup of a star-free stringset, the classes of the nonempty
words over its salient symbols, is its syntactic monoid without the identity. -/
theorem setOf_syntacticClass_salient {α : Type*} {L : Language α} (h : L.IsStarFree) :
    {s | ∃ w ≠ [], (∀ a ∈ w, L.IsSalient a) ∧ L.syntacticClass w = s} =
      {s | s ≠ 1} := by
  classical
  refine Set.ext fun s ↦ ⟨?_, fun hs ↦ ?_⟩
  · rintro ⟨_ | ⟨a, w⟩, hw, hT, rfl⟩ h1
    exacts [hw rfl, hT a (by simp) (h.syntacticClass_eq_one_iff.1 h1 a (by simp))]
  · obtain ⟨w, rfl⟩ := L.syntacticClass_surjective s
    have hw := syntacticClass_filter_of_isSalient (T := L.IsSalient) (fun _ ↦ id) w
    refine ⟨_, ?_, fun a ha ↦ of_decide_eq_true (List.mem_filter.1 ha).2, hw⟩
    rintro he
    exact hs (by rw [← hw, he, syntacticClass_nil])

-- Figure 9: the projected subsemigroup of Figure 3, the classes of the nonempty words without `d`.
theorem fig3_setOf_syntacticClass :
    {s | ∃ w ≠ [], .d ∉ w ∧ fig3.syntacticClass w = s} = {s | s ≠ 1} := by
  rw [← setOf_syntacticClass_salient fig3_isTierStrictlyLocal.isStarFree]
  simp only [fig3_isSalient_iff]
  exact Set.ext fun s ↦ exists_congr fun w ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ⟨fun h x hx e ↦ h (e ▸ hx), fun h hd ↦ h _ hd rfl⟩

end Lambert2023
