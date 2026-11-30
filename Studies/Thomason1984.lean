module

public import Linglib.Logic.Temporal.Basic
public import Linglib.Semantics.Modality.BranchingTime

/-!
# Thomason (1984): Combinations of Tense and Modality

Thomason compares three kinds of frame for tense with historical necessity. In a T × W frame the
worlds share one time order, and worlds are historical alternatives through a time when they
differ only in what is future to it. A Kamp frame lets each world have its own times. In a
treelike frame the worlds are the branches of an order of moments. All three are Kamp frames here,
and each result is stated for the frames it holds of.

On every Kamp frame, an assignment makes atoms respect historical alternativeness, which holds of
a valuation exactly when the frame refines the agreement of worlds on its atoms up to each time.
Then a formula without the future tense is historically necessary when true, and the past of a
necessity is a necessity of the past, while the converse fails.

The three kinds of frame come apart on two points. Whether a last time of the world lies ahead
is historically necessary on a T × W frame, where every world has the same times, and not on a
treelike frame, where one branch through a moment may end and another go on forever. And if on
every branch it will always be possible that an atom will hold, then on some branch it will
always be going to hold: this is valid on treelike frames, where every chain of moments lies on a
branch, and fails on a T × W frame whose worlds are not all the branches.

## Implementation notes

* Thomason's `□` is historical necessity, `Formula.N`; `Formula.box` is not in his language.
* The chapter was read in the second edition of the Handbook (2002, vol. 7), whose pages the
  locators give, which reprints it with bracketed editorial updates.
* A treelike frame is read as `BranchingTime.frame`, the Kamp frame whose worlds are the
  histories of the order of moments. Definition 1 requires the order to be linear towards the
  past, which is assumed only where a proof uses it.

## TODO

* The truth value of a formula at a moment, by supervaluation over the branches through it
  (Definition 5). The axioms of Kamp frames (Definition 9) beyond the ones proved in
  `Logic/Temporal/Basic.lean`, neutral frames (Definition 10), and the deontic section.

## References

* [thomason-1984]
-/

@[expose] public section

namespace Thomason1984

open Temporal Temporal.KampFrame Temporal.TWFrame
open scoped ModalLogic

variable {T World Atom : Type*} [Preorder T] {K : KampFrame World T}
  {V : Atom → T → World → Prop} {a : Formula Atom} {t : T} {w w' : World}

/-- Definition 7: an assignment treats historical alternatives through a time alike on each atom,
up to and including that time. -/
def IsAssignment (K : KampFrame World T) (V : Atom → T → World → Prop) : Prop :=
  ∀ p ⦃t₁ t w w'⦄, t₁ ≤ t → K.sim t w w' → (V p t₁ w ↔ V p t₁ w')

-- A valuation is an assignment of a frame exactly when the frame's historical equivalence refines
-- agreement on the valuation's atoms up to each time, so `TWFrame.ofDatedFacts` is the coarsest
-- frame for which the valuation is an assignment.
theorem isAssignment_iff_sim_le :
    IsAssignment K V ↔
      ∀ t, K.sim t ≤ (TWFrame.ofDatedFacts (World := World) Prod.snd
        (fun w (f : Atom × T) ↦ V f.1 f.2 w)).sim t :=
  ⟨fun h _ _ _ hww f hf ↦ h f.1 hf hww, fun h p t₁ _ _ _ hle hww ↦ h _ hww (p, t₁) hle⟩

theorem isAssignment_iff_isSettled :
    IsAssignment K V ↔ ∀ p t, K.IsSettled Set.univ t (V p t) :=
  ⟨fun h p _ ↦ isSettled_univ_iff.2 fun _ _ hv ↦ h p le_rfl hv,
    fun h p t₁ _ _ _ hle hs ↦ isSettled_univ_iff.1 (h p t₁) (K.antitone_sim hle hs)⟩

/-- A formula contains no occurrences of `F` when it has no `G`, the primitive of which `F` is the
dual in `Formula`. -/
def ContainsNoF : Formula Atom → Prop
  | .atom _ => True
  | .neg a => ContainsNoF a
  | .and a b => ContainsNoF a ∧ ContainsNoF b
  | .G _ => False
  | .H a => ContainsNoF a
  | .N a => ContainsNoF a
  | .box a => ContainsNoF a

theorem sat_iff_of_sim (hV : IsAssignment K V) :
    ∀ {a : Formula Atom}, ContainsNoF a → ∀ {t : T} {w w' : World}, K.sim t w w' →
      (K.sat V a ⟨w, t⟩ ↔ K.sat V a ⟨w', t⟩)
  | .atom p, _, _, _, _, h => hV p le_rfl h
  | .neg a, ha, _, _, _, h => not_congr (sat_iff_of_sim hV (a := a) ha h)
  | .and a b, ha, _, _, _, h =>
    and_congr (sat_iff_of_sim hV (a := a) ha.1 h) (sat_iff_of_sim hV (a := b) ha.2 h)
  | .H a, ha, _, _, _, h => by
    have ih {t'} (hlt : t' < _) := sat_iff_of_sim hV (a := a) ha (K.antitone_sim hlt.le h)
    rw [KampFrame.sat_H, KampFrame.sat_H]
    exact ⟨fun H ht t' ht' hlt ↦ (ih hlt).1
        (H ((K.mem_times_iff h).2 ht) t' ((K.mem_times_iff_of_le hlt.le h).2 ht') hlt),
      fun H ht t' ht' hlt ↦ (ih hlt).2
        (H ((K.mem_times_iff h).1 ht) t' ((K.mem_times_iff_of_le hlt.le h).1 ht') hlt)⟩
  | .N _, _, _, _, _, h => by
    simp only [sat_N]
    exact forall_congr' fun _ ↦
      imp_congr_left ⟨(K.sim _).trans' ((K.sim _).symm' h), (K.sim _).trans' h⟩
  | .box _, _, _, _, _, _ => by rw [KampFrame.sat_box, KampFrame.sat_box]

/-- (6): under an assignment, a formula without the future tense is historically necessary exactly
when it is true (p. 209). -/
theorem sat_N_iff (hV : IsAssignment K V) (ha : ContainsNoF a) :
    K.sat V (.N a) ⟨w, t⟩ ↔ K.sat V a ⟨w, t⟩ :=
  (sat_N K V a t w).trans
    ⟨fun h ↦ h w ((K.sim t).refl' w), fun h _ hw ↦ (sat_iff_of_sim hV ha hw).1 h⟩

-- (6) in the terms of `KampFrame.IsSettled`: past and present issues are settled.
theorem isSettled_sat (hV : IsAssignment K V) (ha : ContainsNoF a) (cg : Set World) :
    K.IsSettled cg t (fun w ↦ K.sat V a ⟨w, t⟩) :=
  fun _ _ _ hv ↦ sat_iff_of_sim hV ha hv

-- (7), p. 209: this needs only that the future and historical alternativeness commute.
theorem sat_N_past_of_past_N {i : Index World T} (h : K.sat V (.Pst (.N a)) i) :
    K.sat V (.N (.Pst a)) i :=
  fun j hj ↦ sat_Pst_iff_diamond.2 <|
    K.diamond_inv_future_box_historical_le _ _ (sat_Pst_iff_diamond.1 h) j hj

-- The atomic instance of (8) is valid, by (6) and the T axiom.
theorem sat_past_N_of_N_past (hV : IsAssignment K V) {p : Atom}
    (h : K.sat V (.N (.Pst (.atom p))) ⟨w, t⟩) : K.sat V (.Pst (.N (.atom p))) ⟨w, t⟩ := by
  obtain ⟨ht, t', ht', hlt, hp⟩ :=
    (KampFrame.sat_Pst K V _ t w).1 ((sat_N K V _ t w).1 h w ((K.sim t).refl' w))
  exact (KampFrame.sat_Pst K V _ t w).2
    ⟨ht, t', ht', hlt, (sat_N_iff hV (a := .atom p) trivial).2 hp⟩

/-- (8) is invalid (p. 209): it can have been that something would happen, on every alternative,
while at no earlier time was it settled that it would. The countermodel is an assignment, on a
frame of dated facts. -/
theorem exists_not_N_past_imp_past_N :
    ∃ (F : TWFrame Bool ℕ) (V : Unit → ℕ → Bool → Prop), IsAssignment F.toKampFrame V ∧
      F.sat V (.N (.Pst (.Fut (.atom ())))) ⟨true, 1⟩ ∧
        ¬ F.sat V (.Pst (.N (.Fut (.atom ())))) ⟨true, 1⟩ := by
  refine ⟨.ofDatedFacts (fun _ : Unit ↦ 1) (fun w _ ↦ w = true),
    fun _ t w ↦ t = 1 ∧ w = true, ?_, ?_, ?_⟩
  · rintro _ t₁ t w w' hle h
    by_cases hne : t₁ = 1
    · subst hne
      simpa using h () hle
    · simp [hne]
  · refine (sat_N _ _ _ _ _).2 fun v hv ↦ ?_
    obtain rfl : v = true := by simpa using (hv () le_rfl).1 rfl
    simp
  · simp only [sat_Pst, sat_N, sat_Fut, sat_atom]
    rintro ⟨t', ht', h⟩
    obtain rfl : t' = 0 := by omega
    obtain ⟨_, _, _, hf⟩ := h false fun _ hf ↦ absurd hf (by simp)
    exact Bool.false_ne_true hf

-- `FG[p ∧ ¬p]` says that a last time of the world lies ahead (p. 217).
theorem sat_fut_G_contradiction_iff :
    K.sat V (.Fut (.G (.and a (.neg a)))) ⟨w, t⟩ ↔
      t ∈ K.times w ∧ ∃ t' ∈ K.times w, t < t' ∧ ∀ t'' ∈ K.times w, ¬ t' < t'' := by
  simp only [KampFrame.sat_Fut, KampFrame.sat_G, sat_and, sat_neg, and_not_self, imp_false]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun ht' ↦
    and_congr_right fun _ ↦ ⟨fun H ↦ H ht', fun H _ ↦ H⟩

-- `GF[p ∨ ¬p]` says that no last time of the world lies ahead (p. 217).
theorem sat_G_fut_excluded_middle_iff :
    K.sat V (.G (.Fut (.or a (.neg a)))) ⟨w, t⟩ ↔
      (t ∈ K.times w → ∀ t' ∈ K.times w, t < t' → ∃ t'' ∈ K.times w, t' < t'') := by
  simp only [KampFrame.sat_G, KampFrame.sat_Fut, sat_or, sat_neg, em, and_true]
  exact imp_congr_right fun _ ↦ forall₃_congr fun _ ht' _ ↦ and_iff_right ht'

section TW

variable {F : TWFrame World T}

-- (15) is valid on T × W frames, where the last time of one world is the last time of every
-- world (p. 217).
theorem valid_fifteen : F.sat V ((Formula.Fut (.G (.and a (.neg a)))).imp
    (.N (.Fut (.G (.and a (.neg a)))))) ⟨w, t⟩ := by
  simp only [sat_imp, sat_N, sat_fut_G_contradiction_iff, TWFrame.mem_times, true_and]
  exact fun h _ _ ↦ h

-- (16), p. 217
theorem valid_sixteen : F.sat V ((Formula.G (.Fut (.or a (.neg a)))).imp
    (.N (.G (.Fut (.or a (.neg a)))))) ⟨w, t⟩ := by
  simp only [sat_imp, sat_N, sat_G_fut_excluded_middle_iff, TWFrame.mem_times, true_and,
    true_imp_iff]
  exact fun h _ _ ↦ h

end TW

/-! ### Treelike frames

A treelike frame is an order of moments that is linear towards the past, a branch through a
moment is a history through it, and the truth value of a formula at a moment and a branch is its
truth in the Kamp frame of histories, `BranchingTime.frame`, under an assignment that gives each
atom a set of moments (Definitions 1 to 4). -/

section Treelike

open BranchingTime

variable {M : Type*} [PartialOrder M] {v : Atom → M → Prop}

-- Definition 3: an assignment of atoms to sets of moments is an assignment of the frame of
-- histories, so (6) and (7) hold on treelike frames, and with (6) `p → □p` (p. 214).
theorem isAssignment_frame (v : Atom → M → Prop) : IsAssignment (frame M) fun p m _ ↦ v p m :=
  fun _ _ _ _ _ _ _ ↦ Iff.rfl

/-- (19) is valid on treelike frames (p. 222): if on every branch it will always be possible that
`p` will hold, then on some branch `p` will always be going to hold. -/
theorem valid_nineteen (p : Atom) (i : Index (Flag M) M) :
    (frame M).sat (fun p m _ ↦ v p m)
      ((Formula.N (.G (.M (.Fut (.atom p))))).imp (.M (.G (.Fut (.atom p))))) i := by
  obtain ⟨h, m⟩ := i
  have hF : (frame M).sat (fun p m _ ↦ v p m) (Formula.atom p).Fut =
      ◇[(frame M).future] fun i ↦ v p i.time := funext fun _ ↦ propext sat_Fut_iff_diamond
  have hM : (frame M).sat (fun p m _ ↦ v p m) (Formula.atom p).Fut.M =
      ◇[(frame M).historical] (◇[(frame M).future] fun i ↦ v p i.time) :=
    funext fun _ ↦ propext (sat_M_iff_diamond.trans (by rw [hF]))
  have hG : (frame M).sat (fun p m _ ↦ v p m) (Formula.atom p).Fut.G =
      □[(frame M).future] (◇[(frame M).future] fun i ↦ v p i.time) :=
    funext fun _ ↦ by rw [← hF]; rfl
  refine (sat_imp _ _ _ _ m h).2 fun H ↦ sat_M_iff_diamond.2 ?_
  rw [hG]
  exact box_box_diamond_diamond_le (v p) ⟨h, m⟩ (hM ▸ H)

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
theorem exists_not_fifteen_and_not_sixteen (V : Atom → Comb → Flag Comb → Prop)
    (a : Formula Atom) :
    (∃ h : Flag Comb, ¬ (frame Comb).sat V ((Formula.Fut (.G (.and a (.neg a)))).imp
      (.N (.Fut (.G (.and a (.neg a)))))) ⟨h, ⊥⟩) ∧
    ∃ h : Flag Comb, ¬ (frame Comb).sat V ((Formula.G (.Fut (.or a (.neg a)))).imp
      (.N (.G (.Fut (.or a (.neg a)))))) ⟨h, ⊥⟩ := by
  obtain ⟨long, h0⟩ := Flag.exists_mem ((Sum.inr 0 : Unit ⊕ ℕ) : Comb)
  have hs : (frame Comb).sim ⊥ (Flag.ofIsMax isMax_tip) long :=
    (sim_frame_iff_mem (Flag.mem_ofIsMax.2 bot_le)).2 long.bot_mem
  have hshort : (frame Comb).sat V (.Fut (.G (.and a (.neg a)))) ⟨Flag.ofIsMax isMax_tip, ⊥⟩ :=
    sat_fut_G_contradiction_iff.2 ⟨Flag.mem_ofIsMax.2 bot_le, _, Flag.mem_ofIsMax.2 le_rfl,
      WithBot.bot_lt_coe _,
      fun _ _ hlt ↦ isMax_tip.not_lt hlt⟩
  have hlong : (frame Comb).sat V (.G (.Fut (.or a (.neg a)))) ⟨long, ⊥⟩ :=
    sat_G_fut_excluded_middle_iff.2 fun _ _ hm hlt ↦ exists_gt_of_mem h0 hm hlt
  refine ⟨⟨Flag.ofIsMax isMax_tip, fun H ↦ ?_⟩, long, fun H ↦ ?_⟩
  · obtain ⟨-, m, hm, hlt, hlast⟩ := sat_fut_G_contradiction_iff.1
      ((sat_N _ _ _ _ _).1 ((sat_imp _ _ _ _ _ _).1 H hshort) long hs)
    obtain ⟨m', hm', hlt'⟩ := exists_gt_of_mem h0 hm hlt
    exact hlast m' hm' hlt'
  · obtain ⟨m, hm, hlt⟩ := sat_G_fut_excluded_middle_iff.1
      ((sat_N _ _ _ _ _).1 ((sat_imp _ _ _ _ _ _).1 H hlong) _ ((frame Comb).sim ⊥ |>.symm' hs))
      (Flag.mem_ofIsMax.2 bot_le) _ (Flag.mem_ofIsMax.2 le_rfl) (WithBot.bot_lt_coe _)
    exact isMax_tip.not_lt hlt

end Treelike

/-! ### Worlds that are not all the branches

(19) fails on a T × W frame whose worlds are the sequences that are eventually false: each can be
made true once more at any later time, and none is true forever after. -/

/-- A sequence of truth values that is false from some time on. -/
abbrev EventuallyFalse : Type := {f : ℕ → Bool // ∃ n, ∀ k, n ≤ k → f k = false}

/-- (19) is not valid on T × W frames, under an assignment (p. 222). -/
theorem exists_not_nineteen :
    ∃ (F : TWFrame EventuallyFalse ℕ) (V : Unit → ℕ → EventuallyFalse → Prop)
      (w : EventuallyFalse), IsAssignment F.toKampFrame V ∧
        ¬ F.sat V ((Formula.N (.G (.M (.Fut (.atom ()))))).imp
          (.M (.G (.Fut (.atom ()))))) ⟨w, 0⟩ := by
  refine ⟨.ofDatedFacts id (fun w t ↦ w.1 t = true), fun _ t w ↦ w.1 t = true,
    ⟨fun _ ↦ false, 0, fun _ _ ↦ rfl⟩, fun _ _ _ _ _ hle h ↦ h _ hle, fun H ↦ ?_⟩
  simp only [sat_imp, sat_N, sat_M, TWFrame.sat_G, TWFrame.sat_Fut, sat_atom] at H
  obtain ⟨⟨f, n, hn⟩, -, hf⟩ := H fun w' _ t _ ↦
    ⟨⟨Function.update w'.1 (t + 1) true, by
      obtain ⟨n, hn⟩ := w'.2
      exact ⟨max n (t + 2), fun k hk ↦ by
        rw [Function.update_of_ne (by omega)]; exact hn k (by omega)⟩⟩,
      fun k hk ↦ by simp [Function.update_of_ne (show k ≠ t + 1 by simp at hk; omega)],
      t + 1, t.lt_succ_self, by simp⟩
  obtain ⟨t', ht', htrue⟩ := hf (n + 1) n.succ_pos
  simp [hn t' (by omega)] at htrue

end Thomason1984
