module

public import Linglib.Core.Data.Fintype.Order
public import Linglib.Core.Order.ForestOrder
public import Linglib.Logic.Temporal.Tense.Basic
public import Linglib.Semantics.Modality.HistoricalAlternatives
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin

/-!
# Branching time

In the branching-time models of Prior and Thomason the possible courses of the world are read
off an order of moments. A *history* is a maximal chain of moments, mathlib's `Flag`, and the
histories through a moment are its possible futures. Making worlds out of histories gives a Kamp
frame: the times of a history are its moments, and two histories are historically equivalent at
a moment when they have the same moments up to it. Truth at a history and a moment is then
truth in that frame, the Ockhamist semantics: the tenses move along the history of evaluation
and historical necessity quantifies over its alternatives.

The order of moments is usually required to be a forest, linear towards the past. That is
exactly the condition under which the alternatives of a history at one of its moments are all
the histories through the moment, so that a moment stands for its own past. On a forest the
past of an index is every earlier moment, and the Peircean future, which holds at a moment when
every history through it has a later witness, is the historically necessary Ockhamist future.

Since every chain of moments lies on a history, a frame of histories has a limit property that
frames with chosen worlds lack: if on every history it will always be possible that a
proposition of moments will hold, then on some history it will always be going to hold.

## Main definitions

* `BranchingTime.histories`: the histories through a moment.
* `BranchingTime.frame`: the Kamp frame whose worlds are the histories of an order of moments.
* `BranchingTime.Peircean.future`: the Peircean future of a proposition of moments.

## Main results

* `BranchingTime.antitone_histories_iff`: later moments lie on fewer histories exactly when the
  moments form a forest.
* `BranchingTime.forall_sim_frame_iff_isForestOrder`: histories with the same moments up to one
  of their moments are the histories through it exactly when the moments form a forest.
* `BranchingTime.box_historical_diamond_future`: the Peircean future is the historically
  necessary Ockhamist future.
* `BranchingTime.Peircean.future_eq_F`: on linear time the Peircean future is the future of
  tense logic.
* `BranchingTime.box_box_diamond_diamond_le`: the limit property of a frame of histories.
* `BranchingTime.Peircean.future_iff`: on a finite forest the Peircean future is a search over
  the maximal moments, hence decidable.

## Implementation notes

The frame is defined for any partial order of moments. The laws that hold in every Kamp frame,
among them that the past of a historical necessity is a historical necessity of the past and
that a past future is a past, a present or a future, hold of it without the moments forming a
forest, since two histories are alternatives when they share a past and not when they merely
cross. Historical connectedness, the condition that any two moments share a common past,
figures in no theorem here.

## References

* [prior-1967]
* [thomason-1984]
* [rumberg-lauer-2023]
-/

@[expose] public section

namespace BranchingTime

open Temporal Temporal.KampFrame ModalLogic
open scoped SetRel

variable {M : Type*} [PartialOrder M]

/-! ### Histories -/

/-- The histories through a moment are the maximal chains containing it, written `Hist(m)` in
the branching-time literature. -/
def histories (m : M) : Set (Flag M) := {h | m ∈ h}

@[simp] theorem mem_histories {m : M} {h : Flag M} : h ∈ histories m ↔ m ∈ h := Iff.rfl

theorem histories_nonempty (m : M) : (histories m).Nonempty := Flag.exists_mem m

/-- Two moments share a history exactly when they are comparable. -/
theorem histories_inter_nonempty_iff {m n : M} :
    (histories m ∩ histories n).Nonempty ↔ m ≤ n ∨ n ≤ m :=
  ⟨fun ⟨h, hm, hn⟩ ↦ h.le_or_le hm hn, fun hmn ↦ hmn.elim Flag.exists_mem_mem
    fun hnm ↦ let ⟨h, hn, hm⟩ := Flag.exists_mem_mem hnm; ⟨h, hm, hn⟩⟩

/-- Later moments lie on fewer histories exactly when the moments form a forest. -/
theorem antitone_histories_iff : Antitone (histories (M := M)) ↔ IsForestOrder M :=
  (isForestOrder_iff_forall_flag_isLowerSet.trans
    ⟨fun H _ _ hmn h hn ↦ H h hmn hn, fun H _ _ _ hmn hn ↦ H hmn hn⟩).symm

theorem histories_antitone [IsForestOrder M] : Antitone (histories (M := M)) :=
  antitone_histories_iff.2 ‹_›

/-- A maximal moment of a forest lies on exactly one history, its past. -/
theorem histories_eq_singleton [IsForestOrder M] {x : M} (hx : IsMax x) :
    histories x = {Flag.ofIsMax hx} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨Set.mem_Iic.2 le_rfl, fun _ ↦ Flag.eq_ofIsMax_of_mem hx⟩

/-! ### The frame of histories -/

/-- The Kamp frame of an order of moments. Its worlds are the histories, the times of a history
are its moments, and two histories are historically equivalent at a moment when they have the
same moments up to it ([thomason-1984]). -/
def frame (M : Type*) [PartialOrder M] : KampFrame (Flag M) M where
  times h := h
  sim := (TWFrame.ofDatedFacts id fun (h : Flag M) m ↦ m ∈ h).sim
  antitone_sim := (TWFrame.ofDatedFacts id fun (h : Flag M) m ↦ m ∈ h).antitone_sim
  mem_times_iff _ _ _ hs := hs _ le_rfl

variable {h h' : Flag M} {m : M} {P : Index (Flag M) M → Prop} {p : M → Prop}

@[simp] theorem mem_times_frame : m ∈ (frame M).times h ↔ m ∈ h := Iff.rfl

theorem sim_frame : (frame M).sim m h h' ↔ ∀ k ≤ m, (k ∈ h ↔ k ∈ h') := Iff.rfl

/-- The moments of a history are linearly ordered. -/
theorem isChain_times_frame (h : Flag M) : IsChain (· < ·) ((frame M).times h) := h.chain_lt

/-- The histories with the same moments up to a moment of a history are the histories through
the moment exactly when the moments form a forest. -/
theorem forall_sim_frame_iff_isForestOrder :
    (∀ ⦃m : M⦄ ⦃h h' : Flag M⦄, m ∈ h → ((frame M).sim m h h' ↔ m ∈ h')) ↔ IsForestOrder M := by
  refine ⟨fun H ↦ isForestOrder_iff_forall_flag_isLowerSet.2 fun h' c a hac hc ↦ ?_,
    fun _ m h h' hm ↦ ⟨fun hs ↦ (hs m le_rfl).1 hm, fun hm' k hk ↦
      iff_of_true (Flag.Iic_subset hm hk) (Flag.Iic_subset hm' hk)⟩⟩
  obtain ⟨h, ha, hc'⟩ := Flag.exists_mem_mem hac
  exact ((H hc').2 hc a hac).1 ha

section Forest

variable [IsForestOrder M]

theorem sim_frame_iff_mem (hm : m ∈ h) : (frame M).sim m h h' ↔ m ∈ h' :=
  forall_sim_frame_iff_isForestOrder.2 ‹_› hm

/-- On a forest the historical alternatives of a history at one of its moments are the histories
through the moment. -/
theorem alternatives_frame (hm : m ∈ h) : (frame M).alternatives ⟨h, m⟩ = histories m :=
  Set.ext fun _ ↦ sim_frame_iff_mem hm

theorem box_historical_frame (hm : m ∈ h) :
    □[(frame M).historical] P ⟨h, m⟩ ↔ ∀ h' ∈ histories m, P ⟨h', m⟩ :=
  Index.box_modal.trans (forall_congr' fun _ ↦ imp_congr_left (sim_frame_iff_mem hm))

theorem diamond_historical_frame (hm : m ∈ h) :
    ◇[(frame M).historical] P ⟨h, m⟩ ↔ ∃ h' ∈ histories m, P ⟨h', m⟩ :=
  Index.diamond_modal.trans (exists_congr fun _ ↦ and_congr_left fun _ ↦ sim_frame_iff_mem hm)

/-- On a forest the past of an index is every earlier moment, since they are all on its
history. -/
theorem diamond_inv_future_frame (hm : m ∈ h) :
    ◇[(frame M).future.inv] P ⟨h, m⟩ ↔ ∃ m' < m, P ⟨h, m'⟩ :=
  diamond_inv_future.trans ⟨fun ⟨_, m', _, hlt, hP⟩ ↦ ⟨m', hlt, hP⟩,
    fun ⟨m', hlt, hP⟩ ↦ ⟨hm, m', Flag.Iic_subset hm hlt.le, hlt, hP⟩⟩

end Forest

/-! ### The Peircean future -/

/-- The Peircean future of a proposition of moments holds at a moment when every history through
it has a later moment at which the proposition holds. -/
def Peircean.future (p : M → Prop) (m : M) : Prop := ∀ h ∈ histories m, ∃ m' ∈ h, m < m' ∧ p m'

/-- The Peircean future is the historically necessary Ockhamist future. -/
theorem box_historical_diamond_future [IsForestOrder M] (hm : m ∈ h) :
    □[(frame M).historical] (◇[(frame M).future] fun i ↦ p i.time) ⟨h, m⟩ ↔
      Peircean.future p m :=
  (box_historical_frame hm).trans (forall₂_congr fun _ hh' ↦
    diamond_future.trans (and_iff_right hh'))

theorem Peircean.future_mono : Monotone (Peircean.future (M := M)) :=
  fun _ _ hpq _ H h hh ↦ let ⟨m', hm', hlt, hp⟩ := H h hh; ⟨m', hm', hlt, hpq _ hp⟩

open TenseLogic in
/-- What will hold on every history will hold on some. -/
theorem Peircean.future_le_F (p : M → Prop) : Peircean.future p ≤ 𝐅 p :=
  fun m H ↦ let ⟨h, hh⟩ := histories_nonempty m; let ⟨m', _, hlt, hp⟩ := H h hh; ⟨m', hlt, hp⟩

open TenseLogic in
/-- On linear time the Peircean future is the future of tense logic. -/
theorem Peircean.future_eq_F {T : Type*} [LinearOrder T] (p : T → Prop) :
    Peircean.future p = 𝐅 p :=
  (Peircean.future_le_F p).antisymm fun _ ⟨t', hlt, hp⟩ h _ ↦
    ⟨t', (Subsingleton.elim h default ▸ Set.mem_univ t' : t' ∈ h), hlt, hp⟩

/-! ### Limits of histories -/

/-- If on every alternative of a history it will always be possible that a proposition of
moments will hold, then on some alternative it will always be going to hold: a chain of moments
at which the proposition holds, as long as can be, lies on a history. -/
theorem box_box_diamond_diamond_le (p : M → Prop) :
    □[(frame M).historical] (□[(frame M).future]
        (◇[(frame M).historical] (◇[(frame M).future] fun i ↦ p i.time))) ≤
      ◇[(frame M).historical] (□[(frame M).future] (◇[(frame M).future] fun i ↦ p i.time)) := by
  rintro ⟨h, m⟩ H
  by_cases hm : m ∈ h
  swap
  · exact ⟨⟨h, m⟩, SetRel.rfl _, box_future.2 fun hm' ↦ (hm hm').elim⟩
  obtain ⟨c, -⟩ :=
    (Set.subsingleton_empty (α := {m' // m < m' ∧ p m'})).isChain.exists_subset_flag
  have hc : IsChain (· ≤ ·)
      ((h : Set M) ∩ Set.Iic m ∪ Subtype.val '' (c : Set {m' // m < m' ∧ p m'})) := by
    rintro a (⟨ha, ham⟩ | ⟨x, hx, rfl⟩) b (⟨hb, hbm⟩ | ⟨y, hy, rfl⟩) hab
    · exact h.chain_le ha hb hab
    · exact .inl (ham.trans y.2.1.le)
    · exact .inr (hbm.trans x.2.1.le)
    · exact c.chain_le hx hy fun e ↦ hab (congrArg _ e)
  obtain ⟨b, hb⟩ := hc.exists_subset_flag
  have hmb : m ∈ b := hb (.inl ⟨hm, le_rfl⟩)
  have hsim : (frame M).sim m h b := fun k hk ↦ ⟨fun hkh ↦ hb (.inl ⟨hkh, hk⟩), fun hkb ↦
    Flag.mem_iff_forall_le_or_ge.2 fun j hj ↦ (h.le_or_le hj hm).elim
      (fun hjm ↦ b.le_or_le hkb (hb (.inl ⟨hj, hjm⟩))) fun hmj ↦ .inl (hk.trans hmj)⟩
  refine ⟨⟨b, m⟩, ⟨rfl, hsim⟩, box_future.2 fun _ m₁ hm₁ hlt ↦ ?_⟩
  by_contra hcon
  have hle : ∀ x ∈ c, x.1 ≤ m₁ := fun x hx ↦
    (b.le_or_le (hb (.inr ⟨x, hx, rfl⟩)) hm₁).elim id fun h₁ ↦
      h₁.eq_or_lt.elim (fun he ↦ he.ge) fun hlt' ↦
        (hcon (diamond_future.2 ⟨hm₁, x.1, hb (.inr ⟨x, hx, rfl⟩), hlt', x.2.2⟩)).elim
  obtain ⟨⟨h₂, _⟩, ⟨rfl, -⟩, hF⟩ := box_future.1 (H ⟨b, m⟩ ⟨rfl, hsim⟩) hmb m₁ hm₁ hlt
  obtain ⟨-, m₂, -, hlt₂, hp⟩ := diamond_future.1 hF
  have hx : (⟨m₂, hlt.trans hlt₂, hp⟩ : {m' // m < m' ∧ p m'}) ∈ c :=
    Flag.mem_iff_forall_le_or_ge.2 fun x hx ↦ .inr ((hle x hx).trans hlt₂.le)
  exact (hle _ hx).not_gt hlt₂

/-! ### Finite frames

On a finite forest every history is the down-set of a maximal moment, so quantifying over the
histories through a moment is quantifying over the maximal moments above it. -/

/-- On a finite forest the Peircean future is a search over the maximal moments. -/
theorem Peircean.future_iff [IsForestOrder M] [Finite M] :
    Peircean.future p m ↔ ∀ x, IsMax x → m ≤ x → ∃ m', m < m' ∧ m' ≤ x ∧ p m' :=
  Flag.forall_mem_iff.trans <| forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    ⟨fun ⟨m', hm', hlt, hp⟩ ↦ ⟨m', hlt, hm', hp⟩, fun ⟨m', hlt, hm', hp⟩ ↦ ⟨m', hm', hlt, hp⟩⟩

instance [IsForestOrder M] [Fintype M] [DecidableEq M] [DecidableLE M] [DecidableLT M]
    (p : M → Prop) [DecidablePred p] (m : M) : Decidable (Peircean.future p m) :=
  decidable_of_iff _ Peircean.future_iff.symm

end BranchingTime
