module

public import Linglib.Data.Examples.Toosarvandani2016
public import Linglib.Semantics.Aspect.Viewpoint.Basic
public import Linglib.Data.Examples.Readers

/-!
# Toosarvandani (2016): The Temporal Interpretation of Clause Chaining in Northern Paiute

Northern Paiute chains clauses by asyndetic coordination: a marked clause carries the simultaneous
suffix *-na* or the sequential suffix *-si*, relative tenses placing its reference time around its
evaluation time (38) or before it (46), and the coordinator binds that evaluation time to the
reference time of the unmarked clause (§4). The progressive places a reference time within a
nonfinal subpart of the event time (35) and the perfective around it (36), and *-na* selects the
imperfective, which in a marked clause is the progressive (40). A sequential chain of perfectives
thus holds just in case the marked event precedes the unmarked one (59), and a simultaneous chain
of progressives just in case the two overlap (57); linear order plays no part (§4.2), and two
sequential marked clauses are not ordered at all (§4.3).

## Implementation notes

Each marked clause is evaluated against the unmarked clause rather than the next one. The aspects
are `Aspect.Perfectivity`, the opposition the simultaneous suffix selects on, and the imperfective
has the progressive's meaning, overt (35) or null (41), which the unmarked clause of (39), glossed
IPFV, is taken to share. The contexts are configurations of run times on the natural numbers; the
truth conditions compare endpoints, so they hold there as on any dense copy. Narrative progression
(§5) is not formalized.

## References

* [toosarvandani-2016]
-/

@[expose] public section

namespace Toosarvandani2016

open Examples (Suffix)

open Aspect (Perfectivity)
open scoped SetRel
open scoped Denotes

/-! ### Aspect and relative tense -/

/-- The cell of an aspect says how the event time stands to the reference time: the reference
time is within a nonfinal subpart of the event time for the imperfective, whose meaning is the
progressive's (35), (41), and around the event time for the perfective (36). -/
def cell : Perfectivity → IntervalAlgebra
  | .imperfective => IntervalAlgebra.nonfinalSubinterval⁻¹
  | .perfective => ⟦Aspect.ViewpointType.perfective⟧

/-- The relative tense of a suffix, the reference time of the marked clause first: around its
evaluation time (38) or before it (46). -/
def Examples.Suffix.timing : Suffix → IntervalAlgebra
  | .sim => IntervalAlgebra.le⁻¹
  | .seq => IntervalAlgebra.precedes

/-- The simultaneous suffix selects the imperfective, the sequential suffix either aspect (40). -/
def Examples.Suffix.Selects : Suffix → Perfectivity → Prop
  | .sim, p => p = .imperfective
  | .seq, _ => True

instance : ∀ s p, Decidable (Suffix.Selects s p)
  | .sim, _ => inferInstanceAs (Decidable (_ = _))
  | .seq, _ => instDecidableTrue

section

variable {T : Type*} [LinearOrder T] {t₁ t s : NonemptyInterval T}

@[simp] theorem relation_mem_cell_imperfective :
    Allen.relation s t ∈ cell .imperfective ↔ s.fst ≤ t.fst ∧ t.snd < s.snd := by
  simp [cell, NonemptyInterval.NonfinalSubinterval]

@[simp] theorem relation_mem_cell_perfective :
    Allen.relation s t ∈ cell .perfective ↔ t.fst ≤ s.fst ∧ s.snd ≤ t.snd := by
  rw [show cell .perfective = ⟦Aspect.ViewpointType.perfective⟧ from rfl,
    Aspect.ViewpointType.relation_mem_perfective]
  exact NonemptyInterval.le_def

@[simp] theorem mem_timing_sim :
    (t, t₁) ∈ IntervalAlgebra.toSetRel Suffix.sim.timing ↔ t₁.fst ≤ t.fst ∧ t.snd ≤ t₁.snd := by
  rw [Suffix.timing]
  simp [NonemptyInterval.le_def]

@[simp] theorem mem_timing_seq :
    (t, t₁) ∈ IntervalAlgebra.toSetRel Suffix.seq.timing ↔ t₁.snd < t.fst := by
  rw [Suffix.timing]
  simp [NonemptyInterval.Precedes]

end

/-! ### Clause chains -/

section

variable {T : Type*} [LinearOrder T] {W E : Type*} {τ : E → NonemptyInterval T}

open ModalLogic in
/-- The operator of an aspect: the reference times at which it places an event of the
predicate. -/
def denote (τ : E → NonemptyInterval T) (p : Perfectivity) (P : E → Prop) :
    NonemptyInterval T → Prop :=
  ◇[IntervalAlgebra.toSetRel (cell p)] (Event.runTimes τ P)

/-- A marked clause: its suffix, its aspect and its predicate of events. -/
structure Marked (W E : Type*) where
  /-- The suffix. -/
  suffix : Suffix
  /-- The aspect. -/
  aspect : Perfectivity
  /-- The predicate of events. -/
  pred : W → E → Prop

/-- A chain holds at world `w` and time `t` when its unmarked clause, of aspect `b` and predicate
`Q`, holds at `t`, and each marked clause holds at the reference time the context gives it, which
stands to `t` as the clause's suffix says (56). -/
def Holds (τ : E → NonemptyInterval T) (cs : List (Marked W E × NonemptyInterval T))
    (b : Perfectivity) (Q : W → E → Prop) (w : W) (t : NonemptyInterval T) : Prop :=
  (∀ c ∈ cs, denote τ c.1.aspect (c.1.pred w) c.2 ∧
    (t, c.2) ∈ IntervalAlgebra.toSetRel c.1.suffix.timing) ∧ denote τ b (Q w) t

/-- The truth of a chain does not depend on the order of its marked clauses. -/
theorem holds_perm {cs cs' : List (Marked W E × NonemptyInterval T)} (h : cs.Perm cs')
    {b : Perfectivity} {Q : W → E → Prop} {w : W} {t : NonemptyInterval T} :
    Holds τ cs b Q w t ↔ Holds τ cs' b Q w t := by
  simp only [Holds, h.mem_iff]

end

section

variable {T : Type*} [LinearOrder T]

/-- How the event of a marked clause with suffix `s` and aspect `a` may stand to the event of an
unmarked clause of aspect `b`: through the reference times of the two clauses. -/
def eventRel (s : Suffix) (a b : Perfectivity) :
    SetRel (NonemptyInterval T) (NonemptyInterval T) :=
  (IntervalAlgebra.toSetRel (cell a)).inv ○ (IntervalAlgebra.toSetRel s.timing).inv ○
    IntervalAlgebra.toSetRel (cell b)

/-- The truth condition of a chain with one marked clause on the run times `i` of its marked event
and `j` of its unmarked event. -/
def TruthCondition (i j : NonemptyInterval T) : Suffix → Perfectivity → Perfectivity → Prop
  | .sim, .imperfective, .imperfective =>
    i.fst < j.snd ∧ j.fst < i.snd ∧ i.fst < i.snd ∧ j.fst < j.snd
  | .sim, .imperfective, .perfective => i.fst ≤ j.fst ∧ j.snd < i.snd
  | .sim, .perfective, .imperfective => j.fst < j.snd
  | .sim, .perfective, .perfective => True
  | .seq, .imperfective, .imperfective => i.fst < j.snd ∧ i.fst < i.snd ∧ j.fst < j.snd
  | .seq, .imperfective, .perfective => i.fst < j.fst ∧ i.fst < i.snd
  | .seq, .perfective, .imperfective => i.snd < j.snd ∧ j.fst < j.snd
  | .seq, .perfective, .perfective => i.Precedes j

instance (i j : NonemptyInterval T) :
    ∀ s a b, Decidable (TruthCondition i j s a b)
  | .sim, .imperfective, .imperfective | .sim, .imperfective, .perfective
  | .sim, .perfective, .imperfective | .seq, .imperfective, .imperfective
  | .seq, .imperfective, .perfective | .seq, .perfective, .imperfective
  | .seq, .perfective, .perfective => by unfold TruthCondition; infer_instance
  | .sim, .perfective, .perfective => instDecidableTrue

theorem mem_eventRel_iff [DenselyOrdered T] {i j : NonemptyInterval T} {s : Suffix}
    {a b : Perfectivity} : (i, j) ∈ eventRel s a b ↔ TruthCondition i j s a b := by
  have hi := i.fst_le_snd
  have hj := j.fst_le_snd
  cases s <;> cases a <;> cases b <;>
    simp only [eventRel, SetRel.mem_comp, SetRel.mem_inv, mem_timing_sim, mem_timing_seq] <;>
    simp only [IntervalAlgebra.mem_toSetRel, relation_mem_cell_imperfective,
      relation_mem_cell_perfective, TruthCondition, NonemptyInterval.Precedes]
  · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨j, ⟨i ⊔ j, NonemptyInterval.le_def.1 le_sup_left,
      NonemptyInterval.le_def.1 le_sup_right⟩, le_rfl, le_rfl⟩⟩
  · constructor
    · rintro ⟨t, -, h₅, h₆⟩
      exact h₅.trans_lt (t.fst_le_snd.trans_lt h₆)
    · intro h
      exact ⟨.pure j.fst, ⟨i ⊔ .pure j.fst, NonemptyInterval.le_def.1 le_sup_left,
        NonemptyInterval.le_def.1 le_sup_right⟩, le_rfl, h⟩
  · constructor
    · rintro ⟨t, ⟨t₁, ⟨h₁, h₂⟩, h₃, h₄⟩, h₅, h₆⟩
      exact ⟨(h₁.trans h₃).trans h₅, (h₆.trans h₄).trans_lt h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨j, ⟨j, ⟨h₁, h₂⟩, le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
  · constructor
    · rintro ⟨t, ⟨t₁, ⟨h₁, h₂⟩, h₃, h₄⟩, h₅, h₆⟩
      have ht := t.fst_le_snd
      exact ⟨(h₁.trans h₃).trans_lt (ht.trans_lt h₆), h₅.trans_lt (ht.trans_lt (h₄.trans_lt h₂)),
        h₁.trans_lt (t₁.fst_le_snd.trans_lt h₂), h₅.trans_lt (ht.trans_lt h₆)⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨.pure (max i.fst j.fst), ⟨.pure (max i.fst j.fst),
        ⟨le_max_left _ _, max_lt h₃ h₂⟩, le_rfl, le_rfl⟩, le_max_right _ _, max_lt h₁ h₄⟩
  · constructor
    · rintro ⟨t, ⟨t₁, ⟨h₁, h₂⟩, h₃⟩, h₅, h₆⟩
      exact h₂.trans_lt (h₃.trans_le h₅)
    · intro h
      exact ⟨j, ⟨i, ⟨le_rfl, le_rfl⟩, h⟩, le_rfl, le_rfl⟩

  · constructor
    · rintro ⟨t, ⟨t₁, ⟨h₁, h₂⟩, h₃⟩, h₅, h₆⟩
      exact ⟨h₂.trans_lt (h₃.trans_le (t.fst_le_snd.trans h₆.le)),
        h₅.trans_lt (t.fst_le_snd.trans_lt h₆)⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨b, hb, hjb, hbj⟩ : ∃ b, i.snd < b ∧ j.fst ≤ b ∧ b < j.snd := by
        rcases lt_or_ge i.snd j.fst with h | h
        · exact ⟨j.fst, h, le_rfl, h₂⟩
        · obtain ⟨b, hb₁, hb₂⟩ := exists_between h₁
          exact ⟨b, hb₁, h.trans hb₁.le, hb₂⟩
      exact ⟨.pure b, ⟨i, ⟨le_rfl, le_rfl⟩, hb⟩, hjb, hbj⟩
  · constructor
    · rintro ⟨t, ⟨t₁, ⟨h₁, h₂⟩, h₃⟩, h₅, h₆⟩
      exact ⟨(h₁.trans t₁.fst_le_snd).trans_lt (h₃.trans_le h₅),
        h₁.trans_lt (t₁.fst_le_snd.trans_lt h₂)⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨j, ⟨.pure i.fst, ⟨le_rfl, h₂⟩, h₁⟩, le_rfl, le_rfl⟩
  · constructor
    · rintro ⟨t, ⟨t₁, ⟨h₁, h₂⟩, h₃⟩, h₅, h₆⟩
      have ht := t.fst_le_snd
      exact ⟨(h₁.trans t₁.fst_le_snd).trans_lt (h₃.trans_le (ht.trans h₆.le)),
        h₁.trans_lt (t₁.fst_le_snd.trans_lt h₂), h₅.trans_lt (ht.trans_lt h₆)⟩
    · rintro ⟨h₁, h₂, h₃⟩
      obtain ⟨b, hb, hjb, hbj⟩ : ∃ b, i.fst < b ∧ j.fst ≤ b ∧ b < j.snd := by
        rcases lt_or_ge i.fst j.fst with h | h
        · exact ⟨j.fst, h, le_rfl, h₃⟩
        · obtain ⟨b, hb₁, hb₂⟩ := exists_between h₁
          exact ⟨b, hb₁, h.trans hb₁.le, hb₂⟩
      exact ⟨.pure b, ⟨.pure i.fst, ⟨le_rfl, h₂⟩, hb⟩, hjb, hbj⟩
end

section

variable {T : Type*} [LinearOrder T] {W E : Type*} {τ : E → NonemptyInterval T} {s : Suffix}
  {a b : Perfectivity} {P Q : W → E → Prop} {w : W}

/-- A chain with one marked clause holds for some reference times exactly when its events satisfy
the truth condition of its suffix and aspects. -/
theorem exists_holds_iff :
    (∃ t₁ t : NonemptyInterval T, Holds τ [(⟨s, a, P⟩, t₁)] b Q w t) ↔
      ∃ e e' : E, P w e ∧ Q w e' ∧ (τ e, τ e') ∈ eventRel s a b := by
  simp only [Holds, eventRel, denote, List.mem_singleton, forall_eq, Event.diamond_runTimes_iff,
    SetRel.mem_comp, SetRel.mem_inv]
  constructor
  · rintro ⟨t₁, t, ⟨⟨e, h₁, hP⟩, h₂⟩, e', h₃, hQ⟩
    exact ⟨e, e', hP, hQ, t, ⟨t₁, h₁, h₂⟩, h₃⟩
  · rintro ⟨e, e', hP, hQ, t, ⟨t₁, h₁, h₂⟩, h₃⟩
    exact ⟨t₁, t, ⟨⟨e, h₁, hP⟩, h₂⟩, e', h₃, hQ⟩

variable [DenselyOrdered T]

/-- A sequential chain of perfectives holds just in case the marked event precedes the unmarked
one (59). -/
theorem sequential_iff :
    (∃ t₁ t : NonemptyInterval T, Holds τ [(⟨.seq, .perfective, P⟩, t₁)] .perfective Q w t) ↔
      ∃ e e' : E, P w e ∧ Q w e' ∧ (τ e).Precedes (τ e') := by
  simp only [exists_holds_iff, mem_eventRel_iff, TruthCondition]

/-- A simultaneous chain of progressives holds just in case the two events, neither a point,
overlap in more than a point (57). -/
theorem simultaneous_iff :
    (∃ t₁ t : NonemptyInterval T, Holds τ [(⟨.sim, .imperfective, P⟩, t₁)] .imperfective Q w t) ↔
      ∃ e e' : E, P w e ∧ Q w e' ∧ (τ e).fst < (τ e').snd ∧ (τ e').fst < (τ e).snd ∧
        (τ e).fst < (τ e).snd ∧ (τ e').fst < (τ e').snd := by
  simp only [exists_holds_iff, mem_eventRel_iff, TruthCondition]

end

/-- Any two times precede a common later one. -/
theorem sequential_unordered {T : Type*} [LinearOrder T] [NoMaxOrder T]
    (t₁ t₂ : NonemptyInterval T) :
    ∃ t, (t, t₁) ∈ IntervalAlgebra.toSetRel Suffix.seq.timing ∧
      (t, t₂) ∈ IntervalAlgebra.toSetRel Suffix.seq.timing := by
  obtain ⟨b, hb⟩ := exists_gt (max t₁.snd t₂.snd)
  exact ⟨.pure b, mem_timing_seq.2 ((le_max_left _ _).trans_lt hb),
    mem_timing_seq.2 ((le_max_right _ _).trans_lt hb)⟩

/-! ### The verdicts -/

/-- The events of the contexts of (39), of (47) and (66), and of (71). -/
inductive Ev where
  | bathe
  | watch
  | escape
  | wakeUp
  | miss
  | play
  | dance
  | enter
  deriving DecidableEq, Repr

/-- Run times the contexts fix: the dog watches the boy in the bathtub; the frog escapes while the
boy sleeps, and he notices after waking; the boy and the girl play and dance at the same time and
stop before their mother comes home. -/
def Ev.time : Ev → NonemptyInterval ℕ
  | .bathe => ⟨(0, 4), by decide⟩
  | .watch => ⟨(1, 3), by decide⟩
  | .escape => ⟨(0, 1), by decide⟩
  | .wakeUp => ⟨(2, 3), by decide⟩
  | .miss => ⟨(4, 5), by decide⟩
  | .play => ⟨(0, 3), by decide⟩
  | .dance => ⟨(0, 3), by decide⟩
  | .enter => ⟨(4, 5), by decide⟩

/-- What a row's verdict depends on: the suffix and aspect of its marked clauses and their events,
and the aspect and event of its unmarked clause. -/
structure Config where
  suffix : Suffix
  aspect : Perfectivity
  marked : List Ev
  unmarkedAspect : Perfectivity
  unmarked : Ev

/-- The aspect columns of the rows. -/
def aspects : List (String × Perfectivity) :=
  [("prog", .imperfective), ("ipfv", .imperfective), ("pfv", .perfective)]

/-- The event columns of the rows. -/
def events : List (String × Ev) :=
  [("bathe", .bathe), ("watch", .watch), ("escape", .escape), ("wakeUp", .wakeUp),
    ("miss", .miss), ("play", .play), ("dance", .dance), ("enter", .enter)]

/-- The configuration of a row, read from its stimulus columns. -/
def config (e : Datum) : Option Config := do
  let s ← (Examples.suffix e)
  let a ← e.parse? "aspect" aspects
  let b ← e.parse? "unmarkedAspect" aspects
  let u ← e.parse? "unmarkedEvent" events
  let ms ← e.parseAll? "markedEvent" events
  pure ⟨s, a, ms, b, u⟩

/-- The predicted verdict: each marked event and the unmarked event meet the truth condition. -/
def Config.verdict (c : Config) : Bool :=
  decide (∀ m ∈ c.marked,
    TruthCondition m.time c.unmarked.time c.suffix c.aspect c.unmarkedAspect)

/-- The verdicts of (39), (47), (66) and (71) are those the truth conditions predict. -/
theorem rows_agree : ∀ e ∈ Examples.all, e.FitsVerdict config Config.verdict := by
  decide

-- (40b), (40c)
theorem selection :
    (Examples.ex_40b.judgment = .acceptable ↔ Suffix.sim.Selects .imperfective) ∧
      (Examples.ex_40c.judgment = .ungrammatical ↔ ¬ Suffix.sim.Selects .perfective) := by
  decide

end Toosarvandani2016
