module

public import Linglib.Core.Data.Fintype.Order
public import Linglib.Core.Order.ForestOrder.Sigma
public import Linglib.Logic.Temporal.Tense.Basic
public import Linglib.Logic.Modal.Definability
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin

/-!
# Branching time

In the branching-time models of Prior and Thomason the possible courses of the world are read
off an order of moments. A *history* is a maximal chain of moments, mathlib's `Flag`, and the
histories through a moment are its possible futures. A sentence is evaluated at a *point*, a
history together with a moment on it. The points of each history are ordered as its moments
are, and two points are historical alternatives when they have the same moment. Truth at a point
with the tenses along that order and necessity along historical alternativeness is the Ockhamist
semantics: the tenses move along the history of evaluation, and what is necessary holds on every
history through the moment.

The order of moments is usually required to be a forest, linear towards the past. That is
exactly the condition under which a step into the future followed by a step to an alternative is
a step to an alternative followed by a step into the future, and exactly the condition under
which the past of a necessity is a necessity of the past.

The Peircean future, which holds at a moment when every history through it has a later witness,
is the historically necessary Ockhamist future. Since every chain of moments lies on a history,
the points of an order have a limit property: if on every history it will always be possible
that a proposition of moments will hold, then on some history it will always be going to hold.

## Main definitions

* `BranchingTime.histories`: the histories through a moment.
* `BranchingTime.Point`: a history together with a moment on it.
* `BranchingTime.future`, `BranchingTime.historical`: the relations between points that the
  tenses and historical necessity quantify along.
* `BranchingTime.Peircean.future`: the Peircean future of a proposition of moments.

## Main results

* `BranchingTime.antitone_histories_iff`: later moments lie on fewer histories exactly when the
  moments form a forest.
* `BranchingTime.future_comp_historical_subset_iff`: a future step followed by a step to an
  alternative is a step to an alternative followed by a future step exactly when the moments form
  a forest.
* `BranchingTime.diamond_inv_future_box_historical_le_iff`: the past of a necessity is a
  necessity of the past exactly when the moments form a forest.
* `BranchingTime.box_historical_diamond_future`: the Peircean future is the historically
  necessary Ockhamist future.
* `BranchingTime.Peircean.future_eq_F`: on linear time the Peircean future is the future of
  tense logic.
* `BranchingTime.box_box_diamond_diamond_le`: the limit property of the points of an order.
* `BranchingTime.Peircean.future_iff_forall_isMax`: on a forest with no infinite ascending
  chain the Peircean future is a search over the maximal moments, hence decidable on a finite
  one.

## Implementation notes

The points and their two relations are defined for any partial order of moments, and the
moments are assumed to form a forest only where a proof uses it. The points carry mathlib's
order on a sigma type, the disjoint sum of the orders of the histories, so each history is a
component on which the order is linear and the points branch neither way. Historical
connectedness, the condition that any two
moments share a common past, figures in no theorem here.

## References

* [prior-1967]
* [thomason-1984]
* [zanardo-1996]
* [rumberg-lauer-2023]
-/

@[expose] public section

namespace BranchingTime

open ModalLogic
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
theorem histories_eq_singleton_of_isMax [IsForestOrder M] {x : M} (hx : IsMax x) :
    histories x = {Flag.ofIsMax hx} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨Set.mem_Iic.2 le_rfl, fun _ ↦ Flag.eq_ofIsMax_of_mem hx⟩

/-! ### Points -/

/-- A point of evaluation is a history together with a moment on it. -/
abbrev Point (M : Type*) [PartialOrder M] : Type _ := Σ h : Flag M, h

namespace Point

/-- The history of a point. -/
def history (i : Point M) : Flag M := i.1

/-- The moment of a point. -/
def moment (i : Point M) : M := i.2

/-- The point of a history at one of its moments. -/
abbrev mk (h : Flag M) (m : M) (hm : m ∈ h) : Point M := ⟨h, m, hm⟩

variable {i j : Point M} {h : Flag M} {m : M} {hm : m ∈ h}

@[simp] theorem history_mk : (mk h m hm).history = h := rfl

@[simp] theorem moment_mk : (mk h m hm).moment = m := rfl

theorem moment_mem (i : Point M) : i.moment ∈ i.history := i.2.2

theorem lt_iff : i < j ↔ i.history = j.history ∧ i.moment < j.moment := by
  obtain ⟨h, a⟩ := i
  obtain ⟨h', b⟩ := j
  refine Sigma.lt_def.trans ⟨?_, ?_⟩ <;>
  · rintro ⟨hh, hlt⟩
    obtain rfl : h = h' := hh
    exact ⟨rfl, hlt⟩

theorem mk_lt_mk {m' : M} {hm' : m' ∈ h} : mk h m hm < mk h m' hm' ↔ m < m' :=
  lt_iff.trans (and_iff_right rfl)

theorem moment_strictMono : StrictMono (moment : Point M → M) := fun _ _ hlt ↦ (lt_iff.1 hlt).2

end Point

/-- `future` relates a point to the later points of its history. -/
def future : SetRel (Point M) (Point M) := {(i, j) : Point M × Point M | i < j}

/-- `historical` relates points with the same moment, the points of the histories through a
moment at that moment. -/
def historical : SetRel (Point M) (Point M) := {(i, j) | i.moment = j.moment}

variable {i j : Point M} {P : Point M → Prop} {p : M → Prop}

@[simp] theorem mem_future : i ~[future] j ↔ i < j := Iff.rfl

@[simp] theorem mem_historical : i ~[historical] j ↔ i.moment = j.moment := Iff.rfl

instance : (historical (M := M)).IsRefl := ⟨fun _ ↦ rfl⟩

instance : (historical (M := M)).IsSymm := ⟨fun _ _ ↦ Eq.symm⟩

instance : (historical (M := M)).IsTrans := ⟨fun _ _ _ ↦ Eq.trans⟩

theorem diamond_future :
    ◇[future] P i ↔ ∃ m, ∃ hm : m ∈ i.history, i.moment < m ∧ P (.mk i.history m hm) := by
  refine ⟨fun ⟨j, hij, hP⟩ ↦ ?_,
    fun ⟨m, hm, hlt, hP⟩ ↦ ⟨.mk i.history m hm, Point.lt_iff.2 ⟨rfl, hlt⟩, hP⟩⟩
  obtain ⟨h, hlt⟩ := Point.lt_iff.1 hij
  obtain ⟨h', m, hm⟩ := j
  obtain rfl : i.history = h' := h
  exact ⟨m, hm, hlt, hP⟩

theorem box_future :
    □[future] P i ↔ ∀ m, ∀ hm : m ∈ i.history, i.moment < m → P (.mk i.history m hm) := by
  refine ⟨fun H m hm hlt ↦ H (.mk i.history m hm) (Point.lt_iff.2 ⟨rfl, hlt⟩),
    fun H j hij ↦ ?_⟩
  obtain ⟨h, hlt⟩ := Point.lt_iff.1 hij
  obtain ⟨h', m, hm⟩ := j
  obtain rfl : i.history = h' := h
  exact H m hm hlt

theorem box_historical :
    □[historical] P i ↔ ∀ h, ∀ hm : i.moment ∈ h, P (.mk h i.moment hm) := by
  refine ⟨fun H h hm ↦ H (.mk h i.moment hm) rfl, fun H j hij ↦ ?_⟩
  obtain ⟨h, m, hm⟩ := j
  obtain rfl : i.moment = m := hij
  exact H h hm

theorem diamond_historical :
    ◇[historical] P i ↔ ∃ h, ∃ hm : i.moment ∈ h, P (.mk h i.moment hm) := by
  refine ⟨fun ⟨j, hij, hP⟩ ↦ ?_, fun ⟨h, hm, hP⟩ ↦ ⟨.mk h i.moment hm, rfl, hP⟩⟩
  obtain ⟨h, m, hm⟩ := j
  obtain rfl : i.moment = m := hij
  exact ⟨h, hm, hP⟩

/-! ### The past is settled -/

/-- A step into the future followed by a step to a historical alternative is a step to a
historical alternative followed by a step into the future exactly when the moments form a forest
([zanardo-1996]). -/
theorem future_comp_historical_subset_iff :
    future ○ historical ⊆ (historical ○ future : SetRel (Point M) (Point M)) ↔
      IsForestOrder M := by
  refine ⟨fun H ↦ ⟨fun a b c ha hb ↦ ?_⟩, fun _ ⟨i, k⟩ ⟨j, hij, hjk⟩ ↦ ?_⟩
  · obtain rfl | hac := ha.eq_or_lt
    · exact .inr hb
    obtain ⟨h, ha', hc⟩ := Flag.exists_mem_mem ha
    obtain ⟨h', hb', hc'⟩ := Flag.exists_mem_mem hb
    obtain ⟨l, hl, hlk⟩ := H (a := (.mk h a ha', .mk h' c hc'))
      ⟨.mk h c hc, Point.mk_lt_mk.2 hac, rfl⟩
    have hl' : a ∈ h' := by
      have := l.moment_mem
      rwa [(Point.lt_iff.1 hlk).1, ← show a = l.moment from hl] at this
    exact h'.le_or_le hl' hb'
  · have hlt : i.moment < k.moment := hjk ▸ Point.moment_strictMono hij
    exact ⟨.mk k.history i.moment (k.history.isLowerSet hlt.le k.moment_mem), rfl,
      Point.lt_iff.2 ⟨rfl, hlt⟩⟩

theorem future_comp_historical_subset [IsForestOrder M] :
    future ○ historical ⊆ (historical ○ future : SetRel (Point M) (Point M)) :=
  future_comp_historical_subset_iff.2 ‹_›

/-- The past of a necessity is a necessity of the past exactly when the moments form a forest. -/
theorem diamond_inv_future_box_historical_le_iff :
    (◇[future.inv] ∘ □[historical] : (Point M → Prop) → Point M → Prop) ≤
        □[historical] ∘ ◇[future.inv] ↔ IsForestOrder M :=
  diamond_comp_box_le_iff.trans <| by
    rw [SetRel.inv_inv]
    exact future_comp_historical_subset_iff

/-! ### The Peircean future -/

/-- The Peircean future of a proposition of moments holds at a moment when every history through
it has a later moment at which the proposition holds. -/
def Peircean.future (p : M → Prop) (m : M) : Prop := ∀ h ∈ histories m, ∃ m' ∈ h, m < m' ∧ p m'

/-- The Peircean future is the historically necessary Ockhamist future. -/
theorem box_historical_diamond_future :
    □[historical] (◇[future] fun j ↦ p j.moment) i ↔ Peircean.future p i.moment :=
  box_historical.trans <| forall₂_congr fun _ _ ↦ diamond_future.trans
    ⟨fun ⟨m, hm, hlt, hp⟩ ↦ ⟨m, hm, hlt, hp⟩, fun ⟨m, hm, hlt, hp⟩ ↦ ⟨m, hm, hlt, hp⟩⟩

theorem Peircean.future_mono : Monotone (Peircean.future (M := M)) :=
  fun _ _ hpq _ H h hh ↦ let ⟨m', hm', hlt, hp⟩ := H h hh; ⟨m', hm', hlt, hpq _ hp⟩

open TenseLogic in
/-- What will hold on every history through a moment holds at some later moment. -/
theorem Peircean.future_le_F (p : M → Prop) : Peircean.future p ≤ 𝐅 p :=
  fun m H ↦ let ⟨h, hh⟩ := histories_nonempty m; let ⟨m', _, hlt, hp⟩ := H h hh; ⟨m', hlt, hp⟩

open TenseLogic in
/-- On linear time the Peircean future is the future of tense logic. -/
theorem Peircean.future_eq_F {T : Type*} [LinearOrder T] (p : T → Prop) :
    Peircean.future p = 𝐅 p :=
  (Peircean.future_le_F p).antisymm fun _ ⟨t', hlt, hp⟩ h _ ↦
    ⟨t', (Subsingleton.elim h default ▸ Set.mem_univ t' : t' ∈ h), hlt, hp⟩

/-! ### Limits of histories -/

/-- If on every history through a moment it will always be possible that a proposition of
moments will hold, then on some history through it the proposition will always be going to hold:
a chain of moments at which the proposition holds, as long as can be, lies on a history. -/
theorem box_box_diamond_diamond_le (p : M → Prop) :
    □[historical] (□[future] (◇[historical] (◇[future] fun j ↦ p j.moment))) ≤
      ◇[historical] (□[future] (◇[future] fun j : Point M ↦ p j.moment)) := by
  intro i H
  obtain ⟨c, -⟩ :=
    (Set.subsingleton_empty (α := {m // i.moment < m ∧ p m})).isChain.exists_subset_flag
  have hc : IsChain (· ≤ ·)
      (insert i.moment (Subtype.val '' (c : Set {m // i.moment < m ∧ p m}))) :=
    (c.chain_le.image_of_map_rel _ _ Subtype.val fun _ _ ↦ id).insert
      (by rintro _ ⟨x, -, rfl⟩ -; exact .inl x.2.1.le)
  obtain ⟨b, hb⟩ := hc.exists_subset_flag
  have hmb : i.moment ∈ b := hb (Set.mem_insert _ _)
  refine diamond_historical.2 ⟨b, hmb, box_future.2 fun m₁ hm₁ hlt ↦ ?_⟩
  by_contra hcon
  have hle : ∀ x ∈ c, x.1 ≤ m₁ := fun x hx ↦
    (b.le_or_le (hb (.inr ⟨x, hx, rfl⟩)) hm₁).elim id fun h₁ ↦
      h₁.eq_or_lt.elim (fun he ↦ he.ge) fun hlt' ↦
        (hcon (diamond_future.2 ⟨x.1, hb (.inr ⟨x, hx, rfl⟩), hlt', x.2.2⟩)).elim
  obtain ⟨_, _, hF⟩ := diamond_historical.1 (box_future.1 (box_historical.1 H b hmb) m₁ hm₁ hlt)
  obtain ⟨m₂, _, hlt₂, hp⟩ := diamond_future.1 hF
  have hx : (⟨m₂, hlt.trans hlt₂, hp⟩ : {m // i.moment < m ∧ p m}) ∈ c :=
    Flag.mem_iff_forall_le_or_ge.2 fun x hx ↦ .inr ((hle x hx).trans hlt₂.le)
  exact (hle _ hx).not_gt hlt₂

/-! ### Finite frames

On a forest with no infinite ascending chain every history is the down-set of a maximal moment,
so quantifying over the histories through a moment is quantifying over the maximal moments above
it. -/

/-- On a forest with no infinite ascending chain the Peircean future is a search over the
maximal moments. -/
theorem Peircean.future_iff_forall_isMax [IsForestOrder M] [WellFoundedGT M] {m : M} :
    Peircean.future p m ↔ ∀ x, IsMax x → m ≤ x → ∃ m', m < m' ∧ m' ≤ x ∧ p m' :=
  Flag.forall_mem_iff_forall_isMax.trans <| forall₃_congr fun _ _ _ ↦
    ⟨fun ⟨m', hm', hlt, hp⟩ ↦ ⟨m', hlt, hm', hp⟩, fun ⟨m', hlt, hm', hp⟩ ↦ ⟨m', hm', hlt, hp⟩⟩

instance [IsForestOrder M] [Fintype M] [DecidableLE M] [DecidableLT M]
    (p : M → Prop) [DecidablePred p] (m : M) : Decidable (Peircean.future p m) :=
  decidable_of_iff _ Peircean.future_iff_forall_isMax.symm

end BranchingTime
