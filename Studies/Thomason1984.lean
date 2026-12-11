module

public import Linglib.Logic.Temporal.HistoricalNecessity.Basic
public import Linglib.Logic.Modal.Definability
public import Linglib.Logic.Temporal.BranchingTime
public import Linglib.Logic.Temporal.HistoricalNecessity.Alternatives

/-!
# Thomason (1984): Combinations of Tense and Modality

Thomason compares frames for tense with historical necessity. In a T × W frame the worlds share
one time order, and worlds are historical alternatives through a time when they differ only in
what is future to it. In a treelike frame the worlds are the branches of an order of moments.
Both are sets of points with a relation for the tenses and a relation for necessity, and each
result is stated for the relations it holds of.

Suppose necessity is along an equivalence relation, a step into the future followed by a step
to an alternative is a step to an alternative followed by a step into the future, and atoms are
true at the same alternatives. Then a formula without the future tense is necessary when true,
and the past of a necessity is a necessity of the past. On a T × W frame an assignment makes atoms
respect historical alternativeness, which holds of a valuation exactly when the frame refines
the agreement of worlds on its atoms up to each time, and the converse of the second law fails.

The two kinds of frame come apart on two points. Whether a last point lies ahead is necessary
on a T × W frame, where every world has the same times, and not on a treelike frame, where one
branch through a moment may end and another go on forever. And if on every branch it will always
be possible that an atom will hold, then on some branch it will always be going to hold: this is
valid on treelike frames, where every chain of moments lies on a branch, and fails on a T × W
frame whose worlds are not all the branches.

## Implementation notes

* Thomason's language has one necessity, historical necessity, so its formulas are
  `Formula Unit Atom`.
* The chapter was read in the second edition of the Handbook (2002, vol. 7), whose pages the
  locators give, which reprints it with bracketed editorial updates.
* Definition 1 requires the order of moments of a treelike frame to be linear towards the past.
  The results on treelike frames here do not use it.

## TODO

* The truth value of a formula at a moment, by supervaluation over the branches through it
  (Definition 5). Kamp frames, in which each world has its own times (Definition 9), neutral
  frames (Definition 10), and the deontic section.

## References

* [thomason-1984]
-/

@[expose] public section

namespace Thomason1984

open Temporal Temporal.Formula ModalLogic
open scoped SetRel

variable {Atom : Type*}

/-- A formula contains no occurrences of `F` when it has no `G`, the primitive of which `F` is the
dual in `Formula`. -/
def ContainsNoF : Formula Unit Atom → Prop
  | .atom _ => True
  | .neg a => ContainsNoF a
  | .and a b => ContainsNoF a ∧ ContainsNoF b
  | .G _ => False
  | .H a => ContainsNoF a
  | .nec _ a => ContainsNoF a

/-! ### Points with a tense relation and a necessity relation -/

section Points

variable {I : Type*} {F N : SetRel I I} {V : Atom → I → Prop} {a : Formula Unit Atom} {i : I}

theorem sat_iff_of_rel [N.IsSymm] [N.IsTrans] (hFN : F ○ N ⊆ N ○ F)
    (hV : ∀ p ⦃i j⦄, i ~[N] j → (V p i ↔ V p j)) :
    ∀ {a : Formula Unit Atom}, ContainsNoF a → ∀ {i j : I}, i ~[N] j →
      (a.Sat F (fun _ ↦ N) V i ↔ a.Sat F (fun _ ↦ N) V j)
  | .atom p, _, _, _, h => hV p h
  | .neg a, ha, _, _, h => not_congr (sat_iff_of_rel hFN hV (a := a) ha h)
  | .and a b, ha, _, _, h =>
    and_congr (sat_iff_of_rel hFN hV (a := a) ha.1 h) (sat_iff_of_rel hFN hV (a := b) ha.2 h)
  | .H a, ha, _, _, h => by
    have key : ∀ {i j : I}, i ~[N] j → □[F.inv] (a.Sat F (fun _ ↦ N) V) i →
        □[F.inv] (a.Sat F (fun _ ↦ N) V) j := fun {i j} h hi j' hj' ↦
      let ⟨i', hji', hi'i⟩ := hFN (a := (j', i)) ⟨j, hj', SetRel.symm N h⟩
      (sat_iff_of_rel hFN hV (a := a) ha hji').2 (hi i' hi'i)
    exact ⟨key h, key (SetRel.symm N h)⟩
  | .nec _ _, _, _, _, h =>
    ⟨fun hi k hk ↦ hi k (SetRel.trans N h hk),
      fun hj k hk ↦ hj k (SetRel.trans N (SetRel.symm N h) hk)⟩

/-- (6): where necessity is along an equivalence relation, a future step followed by a step to an
alternative is a step to an alternative followed by a future step, and atoms are true at the same
alternatives, a formula without the future tense is necessary exactly when it is true (p. 209). -/
theorem sat_nec_iff [N.IsRefl] [N.IsSymm] [N.IsTrans] (hFN : F ○ N ⊆ N ○ F)
    (hV : ∀ p ⦃i j⦄, i ~[N] j → (V p i ↔ V p j)) (ha : ContainsNoF a) :
    (a.nec ()).Sat F (fun _ ↦ N) V i ↔ a.Sat F (fun _ ↦ N) V i :=
  ⟨fun h ↦ h i (SetRel.rfl N), fun h _ hij ↦ (sat_iff_of_rel hFN hV ha hij).1 h⟩

-- (7), p. 209: this needs only the inclusion of the two compositions.
theorem sat_nec_past_of_past_nec (hFN : F ○ N ⊆ N ○ F)
    (h : (a.nec ()).Pst.Sat F (fun _ ↦ N) V i) : (a.Pst.nec ()).Sat F (fun _ ↦ N) V i := by
  simp only [sat_Pst, sat_nec] at h ⊢
  exact diamond_comp_box_le_iff.2 (by rwa [SetRel.inv_inv]) _ i h

-- The atomic instance of (8) is valid, by (6) and the T axiom.
theorem sat_past_nec_of_nec_past [N.IsRefl] [N.IsSymm] [N.IsTrans]
    (hV : ∀ p ⦃i j⦄, i ~[N] j → (V p i ↔ V p j)) {p : Atom}
    (h : ((Formula.atom p).Pst.nec ()).Sat F (fun _ ↦ N) V i) :
    ((Formula.atom p).nec ()).Pst.Sat F (fun _ ↦ N) V i := by
  simp only [sat_Pst, sat_nec] at h ⊢
  obtain ⟨j, hij, hp⟩ := h i (SetRel.rfl N)
  exact ⟨j, hij, fun k hjk ↦ (hV p hjk).1 hp⟩

variable {M : Type*} {R : M → SetRel I I} {a : Formula M Atom}

-- `FG[p ∧ ¬p]` says that a last point lies ahead (p. 217).
theorem sat_fut_G_contradiction_iff :
    (Formula.Fut (.G (.and a (.neg a)))).Sat F R V i ↔ ∃ j, i ~[F] j ∧ ∀ k, ¬ j ~[F] k := by
  simp only [sat_Fut, sat_G, diamond_iff, box_iff, sat_and, sat_neg, and_not_self, imp_false]

-- `GF[p ∨ ¬p]` says that no last point lies ahead (p. 217).
theorem sat_G_fut_excluded_middle_iff :
    (Formula.G (.Fut (.or a (.neg a)))).Sat F R V i ↔ ∀ j, i ~[F] j → ∃ k, j ~[F] k := by
  simp only [sat_G, sat_Fut, diamond_iff, box_iff, sat_or, sat_neg, em, and_true]

end Points

/-! ### T × W frames -/

section TW

variable {T World : Type*} [Preorder T] {F : TWFrame World T}
  {V : Atom → Index World T → Prop} {a : Formula Unit Atom} {t : T} {w : World}

/-- Definition 8: the truth value of a formula at an index of a T × W frame. -/
abbrev satTW (F : TWFrame World T) (V : Atom → Index World T → Prop)
    (a : Formula Unit Atom) : Index World T → Prop :=
  a.Sat Index.future (fun _ ↦ F.historical) V

/-- Definition 7: an assignment treats historical alternatives through a time alike on each atom,
up to and including that time. -/
def IsAssignment (F : TWFrame World T) (V : Atom → Index World T → Prop) : Prop :=
  ∀ p ⦃t₁ t w w'⦄, t₁ ≤ t → F.sim t w w' → (V p ⟨w, t₁⟩ ↔ V p ⟨w', t₁⟩)

theorem IsAssignment.iff_of_historical (hV : IsAssignment F V) (p : Atom)
    ⦃i j : Index World T⦄ (h : i ~[F.historical] j) : V p i ↔ V p j := by
  obtain ⟨w, t⟩ := i
  obtain ⟨v, u⟩ := j
  obtain ⟨rfl, hs⟩ := h
  exact hV p le_rfl hs

-- A valuation is an assignment of a frame exactly when the frame's historical equivalence refines
-- agreement on the valuation's atoms up to each time, so `TWFrame.ofDatedFacts` is the coarsest
-- frame for which the valuation is an assignment.
theorem isAssignment_iff_sim_le :
    IsAssignment F V ↔
      ∀ t, F.sim t ≤ (TWFrame.ofDatedFacts (World := World) Prod.snd
        (fun w (f : Atom × T) ↦ V f.1 ⟨w, f.2⟩)).sim t :=
  ⟨fun h _ _ _ hww f hf ↦ h f.1 hf hww, fun h p t₁ _ _ _ hle hww ↦ h _ hww (p, t₁) hle⟩

theorem isAssignment_iff_isSettled :
    IsAssignment F V ↔ ∀ p t, F.IsSettled Set.univ t (fun w ↦ V p ⟨w, t⟩) :=
  ⟨fun h p _ ↦ TWFrame.isSettled_univ_iff.2 fun _ _ hv ↦ h p le_rfl hv,
    fun h p t₁ _ _ _ hle hs ↦ TWFrame.isSettled_univ_iff.1 (h p t₁) (F.antitone_sim hle hs)⟩

-- (6) in the terms of `TWFrame.IsSettled`: past and present issues are settled.
theorem isSettled_sat (hV : IsAssignment F V) (ha : ContainsNoF a) (cg : Set World) :
    F.IsSettled cg t (fun w ↦ satTW F V a ⟨w, t⟩) :=
  fun _ _ _ hv ↦ sat_iff_of_rel F.future_comp_historical_subset hV.iff_of_historical ha ⟨rfl, hv⟩

/-- (8) is invalid (p. 209): it can have been that something would happen, on every alternative,
while at no earlier time was it settled that it would. The countermodel is an assignment, on a
frame of dated facts. -/
theorem exists_not_nec_past_imp_past_nec :
    ∃ (F : TWFrame Bool ℕ) (V : Unit → Index Bool ℕ → Prop), IsAssignment F V ∧
      satTW F V (.nec () (.Pst (.Fut (.atom ())))) ⟨true, 1⟩ ∧
        ¬ satTW F V (.Pst (.nec () (.Fut (.atom ())))) ⟨true, 1⟩ := by
  refine ⟨.ofDatedFacts (fun _ : Unit ↦ 1) (fun w _ ↦ w = true),
    fun _ i ↦ i.time = 1 ∧ i.world = true, ?_, ?_, ?_⟩
  · rintro _ t₁ t w w' hle h
    by_cases hne : t₁ = 1
    · subst hne
      simpa using h () hle
    · simp [hne]
  · simp only [sat_nec, sat_Pst, sat_Fut, Index.inv_future, TWFrame.box_historical,
      Index.diamond_past, Index.diamond_future, sat_atom]
    intro v hv
    obtain rfl : v = true := by simpa using (hv () le_rfl).1 rfl
    exact ⟨0, Nat.zero_lt_one, 1, Nat.zero_lt_one, rfl, rfl⟩
  · simp only [sat_nec, sat_Pst, sat_Fut, Index.inv_future, TWFrame.box_historical,
      Index.diamond_past, Index.diamond_future, sat_atom]
    rintro ⟨t', ht', h⟩
    obtain rfl : t' = 0 := by omega
    obtain ⟨_, _, _, hf⟩ := h false fun _ hf ↦ absurd hf (by simp)
    exact Bool.false_ne_true hf

-- (15) is valid on T × W frames, where the last time of one world is the last time of every
-- world (p. 217).
theorem valid_fifteen : satTW F V ((Formula.Fut (.G (.and a (.neg a)))).imp
    (.nec () (.Fut (.G (.and a (.neg a)))))) ⟨w, t⟩ := by
  simp only [sat_imp, sat_nec, TWFrame.box_historical, sat_fut_G_contradiction_iff]
  rintro ⟨⟨_, t'⟩, ⟨rfl, hlt⟩, hmax⟩ w' -
  exact ⟨⟨w', t'⟩, ⟨rfl, hlt⟩, fun ⟨_, t''⟩ ⟨_, hlt'⟩ ↦ hmax ⟨w, t''⟩ ⟨rfl, hlt'⟩⟩

-- (16), p. 217
theorem valid_sixteen : satTW F V ((Formula.G (.Fut (.or a (.neg a)))).imp
    (.nec () (.G (.Fut (.or a (.neg a)))))) ⟨w, t⟩ := by
  simp only [sat_imp, sat_nec, TWFrame.box_historical, sat_G_fut_excluded_middle_iff]
  rintro h w' - ⟨_, t'⟩ ⟨rfl, hlt⟩
  obtain ⟨⟨_, t''⟩, ⟨_, hlt'⟩⟩ := h ⟨w, t'⟩ ⟨rfl, hlt⟩
  exact ⟨⟨w', t''⟩, rfl, hlt'⟩

/-- A sequence of truth values that is false from some time on. -/
abbrev EventuallyFalse : Type := {f : ℕ → Bool // ∃ n, ∀ k, n ≤ k → f k = false}

/-- (19) is not valid on T × W frames, under an assignment (p. 222): if the worlds are the
sequences that are eventually false, each can be made true once more at any later time, and none
is true forever after. -/
theorem exists_not_nineteen :
    ∃ (F : TWFrame EventuallyFalse ℕ) (V : Unit → Index EventuallyFalse ℕ → Prop)
      (w : EventuallyFalse), IsAssignment F V ∧
        ¬ satTW F V ((Formula.nec () (.G (.poss () (.Fut (.atom ()))))).imp
          (.poss () (.G (.Fut (.atom ()))))) ⟨w, 0⟩ := by
  refine ⟨.ofDatedFacts id (fun w t ↦ w.1 t = true), fun _ i ↦ i.world.1 i.time = true,
    ⟨fun _ ↦ false, 0, fun _ _ ↦ rfl⟩, fun _ _ _ _ _ hle h ↦ h _ hle, fun H ↦ ?_⟩
  simp only [sat_imp, sat_nec, sat_poss, sat_G, sat_Fut, TWFrame.box_historical,
    TWFrame.diamond_historical, Index.box_future, Index.diamond_future, sat_atom] at H
  obtain ⟨⟨f, n, hn⟩, -, hf⟩ := H fun w' _ t _ ↦
    ⟨⟨Function.update w'.1 (t + 1) true, by
      obtain ⟨n, hn⟩ := w'.2
      exact ⟨max n (t + 2), fun k hk ↦ by
        rw [Function.update_of_ne (by omega)]; exact hn k (by omega)⟩⟩,
      fun k hk ↦ by simp [Function.update_of_ne (show k ≠ t + 1 by simp at hk; omega)],
      t + 1, t.lt_succ_self, by simp⟩
  obtain ⟨t', ht', htrue⟩ := hf (n + 1) n.succ_pos
  simp [hn t' (by omega)] at htrue

end TW

/-! ### Treelike frames

A treelike frame is an order of moments, a branch through a moment is a history through it, and
a formula is evaluated at a moment and a branch through it, a point of the order, under an
assignment that gives each atom a set of moments (Definitions 1 to 4). -/

section Treelike

open BranchingTime

variable {M : Type*} [PartialOrder M] {v : Atom → M → Prop}

/-- Definition 4: the truth value of a formula at a moment and a branch through it, under an
assignment of sets of moments to the atoms (Definition 3). -/
abbrev satTree (v : Atom → M → Prop) (a : Formula Unit Atom) : Point M → Prop :=
  a.Sat future (fun _ ↦ historical) fun p i ↦ v p i.moment

-- With (6), `p → □p` is valid on treelike frames whose moments form a forest (p. 214).
theorem sat_nec_atom_iff [IsForestOrder M] (p : Atom) (i : Point M) :
    satTree v (.nec () (.atom p)) i ↔ satTree v (.atom p) i :=
  sat_nec_iff future_comp_historical_subset (fun p _ _ (h : _ = _) ↦ by rw [h]) trivial

/-- (19) is valid on treelike frames (p. 222): if on every branch it will always be possible that
`p` will hold, then on some branch `p` will always be going to hold. -/
theorem valid_nineteen (p : Atom) (i : Point M) :
    satTree v ((Formula.nec () (.G (.poss () (.Fut (.atom p))))).imp
      (.poss () (.G (.Fut (.atom p))))) i := by
  simp only [sat_imp, sat_nec, sat_poss, sat_G, sat_Fut]
  exact box_box_diamond_diamond_le (v p) i

/-- A treelike frame with a root, a branch that ends at once and a branch that never ends. -/
abbrev Comb : Type := WithBot (Unit ⊕ ℕ)

private theorem isMax_tip : IsMax ((Sum.inl () : Unit ⊕ ℕ) : Comb) := by
  rintro (_ | (_ | _)) h <;> simp_all [WithBot.none_eq_bot, WithBot.some_eq_coe]

private theorem exists_gt_of_mem {h : Flag Comb} (h0 : ((Sum.inr 0 : Unit ⊕ ℕ) : Comb) ∈ h)
    {m : Comb} (hm : m ∈ h) (hpos : ⊥ < m) : ∃ m' ∈ h, m < m' := by
  rcases m with _ | (_ | n)
  · exact absurd hpos (lt_irrefl _)
  · exact absurd (h.le_or_le hm h0) (by simp [WithBot.some_eq_coe])
  · exact Flag.exists_mem_gt_of_lt (x := ((Sum.inr (n + 1) : Unit ⊕ ℕ) : Comb)) hm
      (by simp [WithBot.some_eq_coe])

/-- (15) and (16) are not valid on treelike frames (p. 217): of two branches through one moment,
a last moment may lie ahead on one and not on the other. -/
theorem exists_not_fifteen_and_not_sixteen (v : Atom → Comb → Prop) (a : Formula Unit Atom) :
    (∃ i : Point Comb, ¬ satTree v ((Formula.Fut (.G (.and a (.neg a)))).imp
      (.nec () (.Fut (.G (.and a (.neg a)))))) i) ∧
    ∃ i : Point Comb, ¬ satTree v ((Formula.G (.Fut (.or a (.neg a)))).imp
      (.nec () (.G (.Fut (.or a (.neg a)))))) i := by
  obtain ⟨long, h0⟩ := Flag.exists_mem ((Sum.inr 0 : Unit ⊕ ℕ) : Comb)
  let s : Point Comb := .mk (Flag.ofIsMax isMax_tip) ⊥ (Flag.mem_ofIsMax.2 bot_le)
  let l : Point Comb := .mk long ⊥ long.bot_mem
  have hs : ∃ j, s ~[future] j ∧ ∀ k, ¬ j ~[future] k :=
    ⟨.mk _ _ (Flag.mem_ofIsMax.2 le_rfl), Point.mk_lt_mk.2 (WithBot.bot_lt_coe _),
      fun k hk ↦ isMax_tip.not_lt (Point.moment_strictMono hk)⟩
  have hl : ∀ j, l ~[future] j → ∃ k, j ~[future] k := fun j hj ↦ by
    obtain ⟨hlj, hlt⟩ := Point.lt_iff.1 hj
    obtain ⟨m', hm', hlt'⟩ := exists_gt_of_mem (hlj ▸ h0) j.moment_mem hlt
    exact ⟨.mk j.1 m' hm', Point.lt_iff.2 ⟨rfl, hlt'⟩⟩
  refine ⟨⟨s, fun H ↦ ?_⟩, l, fun H ↦ ?_⟩
  · obtain ⟨j, hj, hlast⟩ := sat_fut_G_contradiction_iff.1
      (sat_imp.1 H (sat_fut_G_contradiction_iff.2 hs) l rfl)
    obtain ⟨k, hk⟩ := hl j hj
    exact hlast k hk
  · obtain ⟨j, hj, hlast⟩ := hs
    obtain ⟨k, hk⟩ := sat_G_fut_excluded_middle_iff.1
      (sat_imp.1 H (sat_G_fut_excluded_middle_iff.2 hl) s rfl) j hj
    exact hlast k hk

end Treelike

end Thomason1984
