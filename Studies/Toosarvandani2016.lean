module

public import Linglib.Data.Examples.Toosarvandani2016
public import Linglib.Semantics.Aspect.Viewpoint.Basic
public import Linglib.Semantics.Tense.Defs
public import Linglib.Data.Examples.Readers

/-!
# Toosarvandani (2016): The Temporal Interpretation of Clause Chaining in Northern Paiute

Northern Paiute chains clauses by asyndetic coordination: a marked clause carries the simultaneous
suffix *-na* or the sequential suffix *-si*, relative tenses relating its reference time to an
evaluation time, and the coordinator binds that evaluation time to the reference time of the
unmarked clause. The sequential suffix is the past, its reference time before its evaluation time;
the simultaneous suffix is a present whose reference time contains its evaluation time, and so
overlaps it. The progressive places a reference time within a nonfinal subpart of the
event time and the perfective around it, and *-na* selects the imperfective, which in a marked
clause is the progressive.

Aspects and relative tenses are elements of the interval algebra, and a marked clause, its
evaluation time abstracted, is the viewpoint operator along the product of its tense and its
aspect. The event of a marked clause with suffix `s` and aspect `a` stands to the event of an
unmarked clause of aspect `b` in the element `(cell b)⁻¹ * s.timing * cell a`, so each truth
condition is a computation in the algebra: a sequential chain of perfectives holds just in case the
marked event precedes the unmarked one, and a simultaneous chain of progressives just in case the
two events share a nonfinal subinterval. Linear order plays no part. When the unmarked clause is
perfective its run time can serve as the evaluation time, and a chain holds just in case each
marked event stands to the unmarked one as its element says, the marked clauses unrelated to one
another; when it is imperfective, the evaluation time the marked clauses share relates them.
Relative past over the perfective is the perfect, and the simultaneous suffix over the progressive
is the progressive. Each suffix selects just the aspects over which its tense is informative: over
the perfective, the present of the simultaneous suffix leaves the event in no relation to the
evaluation time.

## Implementation notes

Time is dense without endpoints, where the product of the interval algebra is the composite of
relations. The context gives each marked clause its reference time. The past is the past tense of
the point algebra carried to intervals by position. The aspects are the perfective and the
imperfective, the opposition the simultaneous suffix selects on, and the imperfective has the
progressive's meaning, overt or null, which the unmarked clause of (39), glossed IPFV, is taken
to share. The contexts are configurations of run times on the natural numbers, read on dense time
through an order embedding, which preserves the relation of two intervals. Narrative progression
is not formalized.

## References

* [toosarvandani-2016]
-/

@[expose] public section

namespace Toosarvandani2016

open Examples (Suffix)
open Aspect IntervalAlgebra
open NonemptyInterval (relation)
open scoped SetRel Denotes

/-! ### Aspect and relative tense -/

/-- The cell of an aspect says how the event time stands to the reference time: the reference
time is within a nonfinal subpart of the event time for the imperfective, whose meaning is the
progressive's (35), (41), and around the event time for the perfective (36). -/
def cell : Perfectivity → IntervalAlgebra
  | .imperfective => IntervalAlgebra.nonfinalSubinterval⁻¹
  | .perfective => ⟦Aspect.ViewpointType.perfective⟧

/-- The relative tense of a suffix, the reference time of the marked clause first: a present
whose reference time contains its evaluation time (38), or the past (46). -/
def Examples.Suffix.timing : Suffix → IntervalAlgebra
  | .sim => IntervalAlgebra.le⁻¹
  | .seq => .ofPosition ⟦Tense.past⟧

theorem timing_seq : Suffix.seq.timing = IntervalAlgebra.precedes := ofPosition_lt

-- (38): the simultaneous suffix is a present, its reference time overlapping its evaluation time
theorem timing_sim_le_present : Suffix.sim.timing ≤ .ofPosition ⟦Tense.present⟧ := by
  rw [show (⟦Tense.present⟧ : PointAlgebra) = 1 from rfl, ofPosition_one]
  exact le_inv_le_overlaps

/-- The simultaneous suffix selects the imperfective, the sequential suffix either aspect (40). -/
def Examples.Suffix.Selects : Suffix → Perfectivity → Prop
  | .sim, p => p = .imperfective
  | .seq, _ => True

instance : ∀ s p, Decidable (Suffix.Selects s p)
  | .sim, _ => inferInstanceAs (Decidable (_ = _))
  | .seq, _ => instDecidableTrue

/-- The element of a chain: how the event of a marked clause with suffix `s` and aspect `a` may
stand to the event of an unmarked clause of aspect `b`, through the reference time of the marked
clause and its evaluation time, the reference time of the unmarked clause. -/
def Examples.Suffix.chain (s : Suffix) (a b : Perfectivity) : IntervalAlgebra :=
  (cell b)⁻¹ * s.timing * cell a

section

variable {T : Type*} [LinearOrder T] {t₁ t s : NonemptyInterval T}

@[simp] theorem relation_mem_cell_imperfective :
    relation s t ∈ cell .imperfective ↔ s.fst ≤ t.fst ∧ t.snd < s.snd := by
  simp [cell, NonemptyInterval.NonfinalSubinterval]

@[simp] theorem relation_mem_cell_perfective :
    relation s t ∈ cell .perfective ↔ t.fst ≤ s.fst ∧ s.snd ≤ t.snd := by
  rw [show cell .perfective = ⟦Aspect.ViewpointType.perfective⟧ from rfl,
    Aspect.ViewpointType.relation_mem_perfective]
  exact NonemptyInterval.le_def

@[simp] theorem mem_timing_sim :
    t ~[toSetRel Suffix.sim.timing] t₁ ↔ t₁.fst ≤ t.fst ∧ t.snd ≤ t₁.snd := by
  rw [Suffix.timing]
  simp [NonemptyInterval.le_def]

@[simp] theorem mem_timing_seq : t ~[toSetRel Suffix.seq.timing] t₁ ↔ t₁.snd < t.fst := by
  rw [timing_seq]
  simp [NonemptyInterval.Precedes]

end

theorem le_inv_mul_timing : ∀ s : Suffix, IntervalAlgebra.le⁻¹ * s.timing = s.timing
  | .sim => by rw [Suffix.timing, ← mul_inv_rev, le_mul_le]
  | .seq => by rw [timing_seq, le_inv_mul_precedes]

theorem Examples.Suffix.chain_perfective (s : Suffix) (a : Perfectivity) :
    s.chain a .perfective = s.timing * cell a := by
  change IntervalAlgebra.le⁻¹ * s.timing * cell a = _
  rw [le_inv_mul_timing]

-- (51): relative past over the perfective places the event before the evaluation time as the
-- perfect does; an adverbial fixing the reference time tells them apart
theorem timing_seq_mul_cell_perfective :
    Suffix.seq.timing * cell .perfective = ⟦Aspect.ViewpointType.perfect⟧ := by
  rw [timing_seq]
  exact precedes_mul_le

-- the simultaneous suffix over the progressive is the progressive
theorem timing_sim_mul_cell_imperfective :
    Suffix.sim.timing * cell .imperfective = cell .imperfective := by
  change IntervalAlgebra.le⁻¹ * IntervalAlgebra.nonfinalSubinterval⁻¹ = _
  rw [← mul_inv_rev, nonfinalSubinterval_mul_le]
  rfl

theorem chain_seq_perfective_perfective :
    Suffix.seq.chain .perfective .perfective = IntervalAlgebra.precedes := by
  rw [Suffix.chain_perfective, timing_seq]
  exact precedes_mul_le

theorem chain_sim_imperfective_perfective :
    Suffix.sim.chain .imperfective .perfective = IntervalAlgebra.nonfinalSubinterval⁻¹ := by
  rw [Suffix.chain_perfective, timing_sim_mul_cell_imperfective]
  rfl

theorem chain_seq_perfective_imperfective : Suffix.seq.chain .perfective .imperfective =
    IntervalAlgebra.nonfinalSubinterval * IntervalAlgebra.precedes := by
  rw [Suffix.chain, timing_seq]
  change IntervalAlgebra.nonfinalSubinterval⁻¹⁻¹ * IntervalAlgebra.precedes *
    IntervalAlgebra.le = _
  rw [inv_inv, mul_assoc, precedes_mul_le]

theorem chain_sim_imperfective_imperfective : Suffix.sim.chain .imperfective .imperfective =
    IntervalAlgebra.nonfinalSubinterval * IntervalAlgebra.nonfinalSubinterval⁻¹ := by
  change IntervalAlgebra.nonfinalSubinterval⁻¹⁻¹ * IntervalAlgebra.le⁻¹ *
    IntervalAlgebra.nonfinalSubinterval⁻¹ = _
  rw [inv_inv, mul_assoc, ← mul_inv_rev, nonfinalSubinterval_mul_le]

private theorem ne_top_of_notMem {C : IntervalAlgebra} {i j : NonemptyInterval ℚ}
    (h : relation i j ∉ C) : C ≠ ⊤ := fun hC ↦ h (by rw [hC]; exact Finset.mem_univ _)

/-- Each suffix selects just the aspects over which its tense is informative, the product of the
tense with the aspect's cell not being the whole algebra (40). -/
theorem selects_iff_ne_top : ∀ s a, Suffix.Selects s a ↔ s.timing * cell a ≠ ⊤
  | .sim, .perfective => iff_of_false (by decide) (not_not.2 le_inv_mul_le)
  | .sim, .imperfective => iff_of_true (by decide) <| by
    rw [timing_sim_mul_cell_imperfective]
    exact ne_top_of_notMem (i := .pure 0) (j := .pure 0) (by simp)
  | .seq, .perfective => iff_of_true (by decide) <| by
    rw [timing_seq]
    change IntervalAlgebra.precedes * IntervalAlgebra.le ≠ ⊤
    rw [precedes_mul_le]
    exact ne_top_of_notMem (i := .pure 0) (j := .pure 0) (by simp [NonemptyInterval.Precedes])
  | .seq, .imperfective => iff_of_true (by decide) fun h ↦ by
    have hm : relation (NonemptyInterval.pure (1 : ℚ)) (.pure 0) ∈
        Suffix.seq.timing * cell .imperfective := by
      rw [h]
      exact Finset.mem_univ _
    rw [timing_seq, relation_mem_mul_iff] at hm
    obtain ⟨j, h₁, h₂⟩ := hm
    simp [NonemptyInterval.Precedes] at h₁ h₂
    exact absurd ((h₁.1.trans j.fst_le_snd).trans_lt h₂) (not_lt.2 zero_le_one)

/-! ### Clause chains -/

/-- A marked clause: its suffix, its aspect and its predicate of events. -/
structure Marked (W E : Type*) where
  /-- The suffix. -/
  suffix : Suffix
  /-- The aspect. -/
  aspect : Perfectivity
  /-- The predicate of events. -/
  pred : W → E → Prop

section

variable {T : Type*} [LinearOrder T] {W E : Type*} {τ : E → NonemptyInterval T}
  {cs : List (Marked W E)} {ref : Marked W E → NonemptyInterval T} {b : Perfectivity}
  {P Q : W → E → Prop} {w : W} {t : NonemptyInterval T}

/-- A chain holds at world `w` and time `t` when its unmarked clause, of aspect `b` and predicate
`Q`, holds at `t`, and each marked clause holds at the reference time `ref` gives it, which stands
to `t` as the clause's suffix says (56). -/
def Holds (τ : E → NonemptyInterval T) (cs : List (Marked W E))
    (ref : Marked W E → NonemptyInterval T) (b : Perfectivity) (Q : W → E → Prop) (w : W)
    (t : NonemptyInterval T) : Prop :=
  (∀ m ∈ cs, viewpoint (cell m.aspect) τ (m.pred w) (ref m) ∧
    t ~[toSetRel m.suffix.timing] ref m) ∧ viewpoint (cell b) τ (Q w) t

theorem holds_perm {cs' : List (Marked W E)} (h : cs.Perm cs') :
    Holds τ cs ref b Q w t ↔ Holds τ cs' ref b Q w t := by
  simp only [Holds, h.mem_iff]

theorem exists_holds_singleton_iff [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T]
    {m : Marked W E} : (∃ ref t, Holds τ [m] ref b Q w t) ↔
      ∃ e e', m.pred w e ∧ Q w e' ∧ relation (τ e) (τ e') ∈ m.suffix.chain m.aspect b := by
  simp only [Holds, Suffix.chain, List.mem_singleton, forall_eq, viewpoint_iff,
    relation_mem_mul_iff, IntervalAlgebra.mem_inv, NonemptyInterval.inv_relation,
    IntervalAlgebra.mem_toSetRel]
  constructor
  · rintro ⟨ref, t, ⟨⟨e, h₁, hP⟩, h₂⟩, e', h₃, hQ⟩
    exact ⟨e, e', hP, hQ, ref m, h₁, t, h₂, h₃⟩
  · rintro ⟨e, e', hP, hQ, t₁, h₁, t, h₂, h₃⟩
    exact ⟨fun _ ↦ t₁, t, ⟨⟨e, h₁, hP⟩, h₂⟩, e', h₃, hQ⟩

theorem exists_holds_iff [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T] :
    (∃ ref, Holds τ cs ref b Q w t) ↔
      (∀ m ∈ cs, viewpoint (m.suffix.timing * cell m.aspect) τ (m.pred w) t) ∧
        viewpoint (cell b) τ (Q w) t := by
  simp only [Holds, ← Aspect.diamond_toSetRel_viewpoint, ModalLogic.diamond_iff]
  refine ⟨fun ⟨ref, h, hb⟩ ↦ ⟨fun m hm ↦ ⟨ref m, (h m hm).2, (h m hm).1⟩, hb⟩,
    fun ⟨h, hb⟩ ↦ ?_⟩
  classical
  refine ⟨fun m ↦ if hm : m ∈ cs then (h m hm).choose else t, fun m hm ↦ ?_, hb⟩
  simp only [hm, dite_true]
  exact ⟨(h m hm).choose_spec.2, (h m hm).choose_spec.1⟩

/-- A chain whose unmarked clause is perfective holds for some reference and evaluation times
exactly when there is an event of the unmarked clause to which an event of each marked clause
stands in the chain's element; the marked clauses are not related to one another. -/
theorem exists_holds_perfective_iff [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T] :
    (∃ ref t, Holds τ cs ref .perfective Q w t) ↔
      ∃ e', Q w e' ∧ ∀ m ∈ cs, ∃ e, m.pred w e ∧
        relation (τ e) (τ e') ∈ m.suffix.chain m.aspect .perfective := by
  rw [exists_comm]
  simp only [exists_holds_iff, Suffix.chain_perfective, viewpoint_iff,
    relation_mem_cell_perfective]
  constructor
  · rintro ⟨t, h, e', ⟨h₁, h₂⟩, hQ⟩
    refine ⟨e', hQ, fun m hm ↦ ?_⟩
    obtain ⟨e, he, hP⟩ := h m hm
    refine ⟨e, hP, ?_⟩
    rw [← le_inv_mul_timing, mul_assoc]
    exact relation_mem_mul he (by simpa [NonemptyInterval.le_def] using And.intro h₁ h₂)
  · rintro ⟨e', hQ, h⟩
    exact ⟨τ e', fun m hm ↦ (h m hm).imp fun _ ⟨hP, he⟩ ↦ ⟨he, hP⟩, e', ⟨le_rfl, le_rfl⟩, hQ⟩

/-- A sequential chain of perfectives holds just in case the marked event precedes the unmarked
one (59). -/
theorem sequential_iff [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T] :
    (∃ ref t, Holds τ [⟨.seq, .perfective, P⟩] ref .perfective Q w t) ↔
      ∃ e e', P w e ∧ Q w e' ∧ (τ e).Precedes (τ e') := by
  rw [exists_holds_singleton_iff, chain_seq_perfective_perfective]
  simp only [IntervalAlgebra.relation_mem_precedes]

/-- A simultaneous chain of progressives holds just in case the two events share a nonfinal
subinterval (57). -/
theorem simultaneous_iff [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T] :
    (∃ ref t, Holds τ [⟨.sim, .imperfective, P⟩] ref .imperfective Q w t) ↔
      ∃ e e', P w e ∧ Q w e' ∧ ∃ t : NonemptyInterval T,
        t.NonfinalSubinterval (τ e) ∧ t.NonfinalSubinterval (τ e') := by
  rw [exists_holds_singleton_iff, chain_sim_imperfective_imperfective]
  simp only [relation_mem_mul_iff, IntervalAlgebra.mem_inv, NonemptyInterval.inv_relation,
    IntervalAlgebra.relation_mem_nonfinalSubinterval]

end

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

/-- A marked clause of a row: its suffix, its aspect and its event. -/
structure Clause where
  /-- The suffix. -/
  suffix : Suffix
  /-- The aspect. -/
  aspect : Perfectivity
  /-- The event. -/
  event : Ev

/-- The marked clause whose predicate holds of its event alone. -/
def Clause.toMarked (c : Clause) : Marked Unit Ev := ⟨c.suffix, c.aspect, fun _ ↦ (· = c.event)⟩

/-- What a row's verdict depends on: its marked clauses, and the aspect and event of its unmarked
clause. -/
structure Config where
  /-- The marked clauses. -/
  marked : List Clause
  /-- The aspect of the unmarked clause. -/
  unmarkedAspect : Perfectivity
  /-- The event of the unmarked clause. -/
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
  pure ⟨ms.map (⟨s, a, ·⟩), b, u⟩

/-- The chain of a configuration holds on the time `T`, read through `f`, for some reference and
evaluation times. -/
def Config.Holds {T : Type*} [LinearOrder T] (c : Config) (f : ℕ ↪o T) : Prop :=
  ∃ ref t, Toosarvandani2016.Holds (fun x ↦ x.time.map f.toOrderHom)
    (c.marked.map Clause.toMarked) ref c.unmarkedAspect (fun _ ↦ (· = c.unmarked)) () t

/-- The predicted verdict: each marked event stands to the unmarked event in the chain's
element. -/
def Config.verdict (c : Config) : Bool :=
  decide (∀ m ∈ c.marked,
    relation m.event.time c.unmarked.time ∈ m.suffix.chain m.aspect c.unmarkedAspect)

theorem Config.holds_iff {T : Type*} [LinearOrder T] [DenselyOrdered T] [NoMinOrder T]
    [NoMaxOrder T] (c : Config) (f : ℕ ↪o T)
    (hc : c.unmarkedAspect = .perfective ∨ c.marked.length = 1) :
    c.Holds f ↔ c.verdict = true := by
  simp only [Config.verdict, decide_eq_true_iff]
  rcases hc with hc | hc
  · rw [Config.Holds, hc, exists_holds_perfective_iff]
    simp [Clause.toMarked, NonemptyInterval.relation_map]
  · obtain ⟨m, hm⟩ := List.length_eq_one_iff.1 hc
    rw [Config.Holds, hm, List.map_singleton, exists_holds_singleton_iff]
    simp [Clause.toMarked, NonemptyInterval.relation_map]

private theorem chain_eq : Suffix.chain = fun s a b ↦ match s, a, b with
    | .seq, .perfective, .perfective => IntervalAlgebra.precedes
    | .sim, .imperfective, .perfective => IntervalAlgebra.nonfinalSubinterval⁻¹
    | .seq, .perfective, .imperfective =>
      IntervalAlgebra.nonfinalSubinterval * IntervalAlgebra.precedes
    | .sim, .imperfective, .imperfective =>
      IntervalAlgebra.nonfinalSubinterval * IntervalAlgebra.nonfinalSubinterval⁻¹
    | s, a, b => s.chain a b := by
  funext s a b
  cases s <;> cases a <;> cases b
  all_goals first
    | rfl | exact chain_seq_perfective_perfective | exact chain_sim_imperfective_perfective
    | exact chain_seq_perfective_imperfective | exact chain_sim_imperfective_imperfective

-- (39), (47), (66), (71)
theorem rows_agree : Datum.ChecksVerdict config Config.verdict Examples.all 10 := by
  unfold Config.verdict
  rw [chain_eq]
  decide +kernel

/-- When the unmarked clause is imperfective, the evaluation time the marked clauses share relates
them: a sequential perfective and a simultaneous progressive each stand to an unmarked progressive
in their chain's element, and the chain holds at no times. -/
theorem holds_imperfective_not_pairwise :
    let c : Config := ⟨[⟨.seq, .perfective, .play⟩, ⟨.sim, .imperfective, .escape⟩],
      .imperfective, .bathe⟩
    c.verdict = true ∧ ∀ (T : Type) [LinearOrder T] (f : ℕ ↪o T), ¬ c.Holds f := by
  refine ⟨by rw [Config.verdict, chain_eq]; decide +kernel, fun T _ f ⟨ref, t, h, _⟩ ↦ ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Clause.toMarked, viewpoint_iff, relation_mem_cell_perfective,
    relation_mem_cell_imperfective, mem_timing_seq, mem_timing_sim] at h
  obtain ⟨⟨⟨_, ⟨-, h₁⟩, rfl⟩, h₂⟩, ⟨_, ⟨-, h₃⟩, rfl⟩, -, h₄⟩ := h
  have h₁ : f 3 ≤ _ := h₁
  have h₃ : _ < f 1 := h₃
  exact lt_irrefl _ <| (((h₁.trans_lt h₂).trans_le t.fst_le_snd).trans_le h₄).trans <|
    h₃.trans (f.lt_iff_lt.2 (by decide))

-- (71): the marked events stand in no sequential chain's element to each other, so a semantics
-- relating each marked clause to the next would make (71a) false
theorem play_not_chain_dance : Examples.ex_71a.verdict = some true ∧
    relation Ev.play.time Ev.dance.time ∉ Suffix.seq.chain .perfective .perfective := by
  rw [chain_seq_perfective_perfective, IntervalAlgebra.relation_mem_precedes]
  decide

/-- The suffix and the aspect of the marked clause of a row. -/
def marking (e : Datum) : Option (Suffix × Perfectivity) := do
  pure (← Examples.suffix e, ← e.parse? "aspect" aspects)

-- (40b), (40c)
theorem selection :
    Datum.Checks marking (fun p ↦ .ofProp (p.1.Selects p.2)) Examples.all 12 := by
  decide +kernel

end Toosarvandani2016
